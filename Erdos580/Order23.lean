import Erdos580.Kopylov
import Erdos580.Spiders

/-!
# Erdős Problem #580 incondicional para todo `n ≤ 23` (100 % kernel, cero SAT)

Combinando el teorema estructural de **Kopylov (1977)** en 11 vértices (`Kopylov.eleven_vertex_no_C7_structure`),
el lema refinado de cuerdas en ciclos pares (`Cycles.non_diagonal_cycle_of_even_edges`), los teoremas de
arañas sobre ciclos (`Spiders.lean`) y el pelado bipartito (`Bipartite.lean`, `InfiniteFamilies.lean`),
demostramos **100 % en el kernel de Lean (sin SAT, sin `native_decide`, solo los 3 axiomas estándar
`[propext, Classical.choice, Quot.sound]`)**:

- **`embed_spider_235_of_two_C6`**: inmersión directa de `T(2, 3, 5)` en dos ciclos `C_6` que
  comparten un vértice de corte `v`.
- **`embed_spider_334_of_two_C6`**: inmersión directa de `T(3, 3, 4)` en dos ciclos `C_6` que
  comparten un vértice de corte `v`, más un único vecino en `S = Lᶜ`.
- **`erdos_580_le_23`**: **Erdős Problem #580 completa para todo `n ≤ 23` y todo árbol `T`**
  (los 436 tipos de árboles hasta orden 11, superando el récord SAT+LRAT `n ≤ 21` de L. Marshall).
- **`erdos_580_fc_le_23`**: puente exacto con `FormalConjectures/ErdosProblems/580.lean` (PR #7133).
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos580.Order23

/-! ### Parte 1: Inmersiones directas de `T(2, 3, 5)` y `T(3, 3, 4)` desde dos `C_6` en `L` -/

/-- Inmersión directa de `T(2, 3, 5)` en cualquier grafo `H` que contenga dos ciclos `C₁, C₂`
    de longitud `6` compartiendo únicamente el vértice `v = C₁ 0 = C₂ 0`. -/
lemma embed_spider_235_of_two_C6 {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (D : Spiders.SpiderDecomp T 2 3 5)
    (v : V) (A B : Finset V) (hvA : v ∉ A) (hvB : v ∉ B) (hdisj : Disjoint A B)
    (C₁ C₂ : Fin 6 → V)
    (hC₁ : Cycles.IsSimpleCycle H 6 C₁) (hC₂ : Cycles.IsSimpleCycle H 6 C₂)
    (hC₁0 : C₁ ⟨0, by omega⟩ = v) (hC₂0 : C₂ ⟨0, by omega⟩ = v)
    (hC₁img : Finset.univ.image C₁ = insert v A)
    (hC₂img : Finset.univ.image C₂ = insert v B) :
    T.IsContained H := by
  have hC₁_in : ∀ t : Fin 6, C₁ t ∈ insert v A := fun t =>
    hC₁img ▸ Finset.mem_image_of_mem C₁ (Finset.mem_univ t)
  have hC₂_inB : ∀ t : Fin 6, 0 < t.1 → C₂ t ∈ B := fun t ht => by
    have hm : C₂ t ∈ insert v B := hC₂img ▸ Finset.mem_image_of_mem C₂ (Finset.mem_univ t)
    rcases Finset.mem_insert.mp hm with hEq | hB
    · exfalso; have := congrArg Fin.val (hC₂.2.1 (hEq.trans hC₂0.symm)); dsimp at this; omega
    · exact hB
  have hC₁_ne_C₂ : ∀ (t₁ t₂ : Fin 6), 0 < t₂.1 → C₁ t₁ ≠ C₂ t₂ := fun t₁ t₂ ht₂ hEq => by
    have h1 := hC₁_in t₁
    have h2 := hC₂_inB t₂ ht₂
    rw [hEq] at h1
    rcases Finset.mem_insert.mp h1 with hEqv | hA
    · exact hvB (hEqv ▸ h2)
    · exact Finset.disjoint_left.mp hdisj hA h2
  -- Mapeo explícito:
  --   `p₁ 0 ↦ C₁ 0 = v`, `p₁ 1 ↦ C₁ 5`, `p₁ 2 ↦ C₁ 4`
  --   `p₂ j ↦ C₁ j` (`j ∈ {1, 2, 3}`)
  --   `p₃ l ↦ C₂ l` (`l ∈ {1, 2, 3, 4, 5}`)
  let f1 : Fin 3 → Fin 6 := fun i =>
    match i.1 with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨5, by omega⟩
    | _ => ⟨4, by omega⟩
  let φ : Fin m → V := fun x =>
    if h1 : ∃ i : Fin 3, D.p₁ i = x then C₁ (f1 h1.choose)
    else if h2 : ∃ j : Fin 4, 0 < j.1 ∧ D.p₂ j = x then C₁ ⟨h2.choose.1, by omega⟩
    else if h3 : ∃ l : Fin 6, 0 < l.1 ∧ D.p₃ l = x then C₂ h3.choose
    else v
  have hφ_p₁ : ∀ i : Fin 3, φ (D.p₁ i) = C₁ (f1 i) := fun i => by
    have hex : ∃ i' : Fin 3, D.p₁ i' = D.p₁ i := ⟨i, rfl⟩
    simp only [φ, dif_pos hex]; rw [D.hp₁.1 hex.choose_spec]
  have hφ_p₂ : ∀ j : Fin 4, 0 < j.1 → φ (D.p₂ j) = C₁ ⟨j.1, by omega⟩ := fun j hj => by
    have hnot1 : ¬ ∃ i : Fin 3, D.p₁ i = D.p₂ j := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₂] at hi; have := congrArg Fin.val (D.hp₂.1 hi); dsimp at this; omega
      · exact D.hdisj₁₂ i j (by omega) hj hi
    have hex2 : ∃ j' : Fin 4, 0 < j'.1 ∧ D.p₂ j' = D.p₂ j := ⟨j, hj, rfl⟩
    simp only [φ, dif_neg hnot1, dif_pos hex2]
    congr 1; apply Fin.ext; dsimp; exact congrArg Fin.val (D.hp₂.1 hex2.choose_spec.2)
  have hφ_p₃ : ∀ l : Fin 6, 0 < l.1 → φ (D.p₃ l) = C₂ l := fun l hl => by
    have hnot1 : ¬ ∃ i : Fin 3, D.p₁ i = D.p₃ l := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₃] at hi; have := congrArg Fin.val (D.hp₃.1 hi); dsimp at this; omega
      · exact D.hdisj₁₃ i l (by omega) hl hi
    have hnot2 : ¬ ∃ j : Fin 4, 0 < j.1 ∧ D.p₂ j = D.p₃ l := fun ⟨j, hj, h⟩ => D.hdisj₂₃ j l hj hl h
    have hex3 : ∃ l' : Fin 6, 0 < l'.1 ∧ D.p₃ l' = D.p₃ l := ⟨l, hl, rfl⟩
    simp only [φ, dif_neg hnot1, dif_neg hnot2, dif_pos hex3]; rw [D.hp₃.1 hex3.choose_spec.2]
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by omega
    have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by omega
    have hv := congrArg Fin.val hab
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    all_goals simp only [f1, ha, hb] at hv
    all_goals exact Fin.ext (by omega)
  have hf1_ne_p2 : ∀ (i : Fin 3) (j : Fin 4), 0 < j.1 → f1 i ≠ ⟨j.1, by omega⟩ := by
    intro i j hj h
    have hv := congrArg Fin.val h
    have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    rcases hi with hi | hi | hi <;> (simp only [f1, hi] at hv; omega)
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    rcases D.cover x₁ with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover x₂ with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · rw [hφ_p₁, hφ_p₁] at hEq; exact congrArg D.p₁ (hf1_inj (hC₁.2.1 hEq))
    · rw [hφ_p₁, hφ_p₂ j₂ hj₂] at hEq; exact absurd (hC₁.2.1 hEq) (hf1_ne_p2 i₁ j₂ hj₂)
    · rw [hφ_p₁, hφ_p₃ l₂ hl₂] at hEq; exact absurd hEq (hC₁_ne_C₂ _ l₂ hl₂)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₁] at hEq; exact absurd (hC₁.2.1 hEq.symm) (hf1_ne_p2 i₂ j₁ hj₁)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂] at hEq
      have hv := congrArg Fin.val (hC₁.2.1 hEq); dsimp at hv; exact congrArg D.p₂ (Fin.ext hv)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₃ l₂ hl₂] at hEq; exact absurd hEq (hC₁_ne_C₂ _ l₂ hl₂)
    · rw [hφ_p₃ l₁ hl₁, hφ_p₁] at hEq; exact absurd hEq.symm (hC₁_ne_C₂ _ l₁ hl₁)
    · rw [hφ_p₃ l₁ hl₁, hφ_p₂ j₂ hj₂] at hEq; exact absurd hEq.symm (hC₁_ne_C₂ _ l₁ hl₁)
    · rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂] at hEq; exact congrArg D.p₃ (hC₂.2.1 hEq)
  have hC₁_step : ∀ (k : ℕ) (hk : k + 1 < 6), H.Adj (C₁ ⟨k, by omega⟩) (C₁ ⟨k + 1, by omega⟩) := fun k hk => by
    have hstep := hC₁.2.2 ⟨k, by omega⟩
    have hm : (k + 1) % 6 = k + 1 := Nat.mod_eq_of_lt hk
    convert hstep using 2; exact Fin.ext hm.symm
  have hC₁_05 : H.Adj (C₁ ⟨0, by omega⟩) (C₁ ⟨5, by omega⟩) := by
    have hstep := (hC₁.2.2 ⟨5, by omega⟩).symm
    have h0 : (⟨(5 + 1) % 6, by omega⟩ : Fin 6) = ⟨0, by omega⟩ := rfl
    rwa [h0] at hstep
  have hC₂_step : ∀ (k : ℕ) (hk : k + 1 < 6), H.Adj (C₂ ⟨k, by omega⟩) (C₂ ⟨k + 1, by omega⟩) := fun k hk => by
    have hstep := hC₂.2.2 ⟨k, by omega⟩
    have hm : (k + 1) % 6 = k + 1 := Nat.mod_eq_of_lt hk
    convert hstep using 2; exact Fin.ext hm.symm
  have hφ_adj : ∀ {x y : Fin m}, T.Adj x y → H.Adj (φ x) (φ y) := by
    intro x y hxy
    rcases D.cover x with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover y with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₁ i₁ i₂ hxy with h | h
      · rw [hφ_p₁, hφ_p₁]
        have hi : i₁.1 = 0 ∨ i₁.1 = 1 := by omega
        rcases hi with hi | hi
        · have hi2 : i₂.1 = 1 := by omega
          simp only [f1, hi, hi2]; exact hC₁_05
        · have hi2 : i₂.1 = 2 := by omega
          simp only [f1, hi, hi2]; exact (hC₁_step 4 (by omega)).symm
      · rw [hφ_p₁, hφ_p₁]
        have hi : i₂.1 = 0 ∨ i₂.1 = 1 := by omega
        rcases hi with hi | hi
        · have hi1 : i₁.1 = 1 := by omega
          simp only [f1, hi, hi1]; exact hC₁_05.symm
        · have hi1 : i₁.1 = 2 := by omega
          simp only [f1, hi, hi1]; exact hC₁_step 4 (by omega)
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨0, by omega⟩ j₂ hxy with h | h
        · rw [hφ_p₁, hφ_p₂ j₂ hj₂]; simp only [f1, hi0]
          have hj21 : (⟨j₂.1, by omega⟩ : Fin 6) = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hj21]; exact hC₁_step 0 (by omega)
        · dsimp at h; omega
      · exact absurd hxy (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₁ j₂ (by omega) hj₂)
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨0, by omega⟩ l₂ hxy with h | h
        · rw [hφ_p₁, hφ_p₃ l₂ hl₂]; simp only [f1, hi0]; rw [hC₁0, ← hC₂0]
          have hl21 : l₂ = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hl21]; exact hC₂_step 0 (by omega)
        · dsimp at h; omega
      · exact absurd hxy (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₁ l₂ (by omega) hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ ⟨0, by omega⟩ hxy with h | h
        · dsimp at h; omega
        · rw [hφ_p₂ j₁ hj₁, hφ_p₁]; simp only [f1, hi0]
          have hj11 : (⟨j₁.1, by omega⟩ : Fin 6) = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hj11]; exact (hC₁_step 0 (by omega)).symm
      · exact absurd hxy.symm (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₂ j₁ (by omega) hj₁)
    · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ j₂ hxy with h | h
      · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂]
        have heq : (⟨j₂.1, by omega⟩ : Fin 6) = ⟨j₁.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hC₁_step j₁.1 (by omega)
      · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂]
        have heq : (⟨j₁.1, by omega⟩ : Fin 6) = ⟨j₂.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (hC₁_step j₂.1 (by omega)).symm
    · exact absurd hxy (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₁ l₂ hj₁ hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ ⟨0, by omega⟩ hxy with h | h
        · dsimp at h; omega
        · rw [hφ_p₃ l₁ hl₁, hφ_p₁]; simp only [f1, hi0]; rw [hC₁0, ← hC₂0]
          have hl11 : l₁ = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hl11]; exact (hC₂_step 0 (by omega)).symm
      · exact absurd hxy.symm (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₂ l₁ (by omega) hl₁)
    · exact absurd hxy.symm (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₂ l₁ hj₂ hl₁)
    · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ l₂ hxy with h | h
      · rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂]
        have heq : l₂ = ⟨l₁.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hC₂_step l₁.1 (by omega)
      · rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂]
        have heq : l₁ = ⟨l₂.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (hC₂_step l₂.1 (by omega)).symm
  exact ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

/-- Inmersión directa de `T(3, 3, 4)` en un host normalizado `H` cuando `H[L]` (`|L| = 11`)
    se descompone en dos `C_6` (`C₁, C₂`) compartiendo `v` sin aristas entre `A` y `B`:
    `C₁ 4 ∈ A` tiene `≤ 5` vecinos en `L`, luego posee un vecino `s ∉ L` que completa la rama de longitud 3. -/
lemma embed_spider_334_of_two_C6 {k m : ℕ} (hk11 : k = 11)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ x ∈ L, (H.neighborFinset x).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (D : Spiders.SpiderDecomp T 3 3 4)
    (v : Fin (2 * k)) (A B : Finset (Fin (2 * k)))
    (hvL : v ∈ L) (hAL : A ⊆ L) (hBL : B ⊆ L)
    (hvA : v ∉ A) (hvB : v ∉ B) (hdisj : Disjoint A B)
    (hA5 : A.card = 5) (hB5 : B.card = 5)
    (hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b)
    (C₁ C₂ : Fin 6 → Fin (2 * k))
    (hC₁ : Cycles.IsSimpleCycle H 6 C₁) (hC₂ : Cycles.IsSimpleCycle H 6 C₂)
    (hC₁0 : C₁ ⟨0, by omega⟩ = v) (hC₂0 : C₂ ⟨0, by omega⟩ = v)
    (hC₁img : Finset.univ.image C₁ = insert v A)
    (hC₂img : Finset.univ.image C₂ = insert v B) :
    T.IsContained H := by
  have hC₁_in : ∀ t : Fin 6, C₁ t ∈ insert v A := fun t =>
    hC₁img ▸ Finset.mem_image_of_mem C₁ (Finset.mem_univ t)
  have hC₂_inB : ∀ t : Fin 6, 0 < t.1 → C₂ t ∈ B := fun t ht => by
    have hm : C₂ t ∈ insert v B := hC₂img ▸ Finset.mem_image_of_mem C₂ (Finset.mem_univ t)
    rcases Finset.mem_insert.mp hm with hEq | hB
    · exfalso; have := congrArg Fin.val (hC₂.2.1 (hEq.trans hC₂0.symm)); dsimp at this; omega
    · exact hB
  have hC₁_ne_C₂ : ∀ (t₁ t₂ : Fin 6), 0 < t₂.1 → C₁ t₁ ≠ C₂ t₂ := fun t₁ t₂ ht₂ hEq => by
    have h1 := hC₁_in t₁
    have h2 := hC₂_inB t₂ ht₂
    rw [hEq] at h1
    rcases Finset.mem_insert.mp h1 with hEqv | hA
    · exact hvB (hEqv ▸ h2)
    · exact Finset.disjoint_left.mp hdisj hA h2
  -- `L = insert v A ∪ B`, luego `C₁ 4 ∈ A` tiene todos sus vecinos en `L` dentro de `(insert v A).erase (C₁ 4)` (tamaño 5).
  have hL_eq : insert v A ∪ B = L := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (Finset.insert_subset hvL hAL) hBL
    · have hd : Disjoint (insert v A) B := Finset.disjoint_insert_left.mpr ⟨hvB, hdisj⟩
      rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hvA, hA5, hB5, hL_card]; omega
  have hC₁4_inA : C₁ ⟨4, by omega⟩ ∈ A := by
    rcases Finset.mem_insert.mp (hC₁_in ⟨4, by omega⟩) with hEq | hA
    · exfalso; have := congrArg Fin.val (hC₁.2.1 (hEq.trans hC₁0.symm)); dsimp at this; omega
    · exact hA
  have hC₁4_inL : C₁ ⟨4, by omega⟩ ∈ L := hAL hC₁4_inA
  have hdegL_le5 : (H.neighborFinset (C₁ ⟨4, by omega⟩) ∩ L).card ≤ 5 := by
    have hsub : H.neighborFinset (C₁ ⟨4, by omega⟩) ∩ L ⊆ (insert v A).erase (C₁ ⟨4, by omega⟩) := by
      intro w hw
      have hadj : H.Adj (C₁ ⟨4, by omega⟩) w := (mem_neighborFinset H _ _).mp (Finset.mem_inter.mp hw).1
      have hwL : w ∈ L := (Finset.mem_inter.mp hw).2
      rw [← hL_eq] at hwL
      rcases Finset.mem_union.mp hwL with hA' | hB'
      · exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hA'⟩
      · exact absurd hadj (hno_cross _ hC₁4_inA w hB')
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (hC₁_in ⟨4, by omega⟩), Finset.card_insert_of_notMem hvA, hA5] at hle
    exact hle
  have hex_s : ∃ s : Fin (2 * k), s ∉ L ∧ H.Adj (C₁ ⟨4, by omega⟩) s := by
    have hsplit := Finset.card_sdiff_add_card_inter (H.neighborFinset (C₁ ⟨4, by omega⟩)) L
    have hdeg := hL_deg (C₁ ⟨4, by omega⟩) hC₁4_inL
    have hpos : 0 < (H.neighborFinset (C₁ ⟨4, by omega⟩) \ L).card := by omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    exact ⟨s, (Finset.mem_sdiff.mp hs).2, (mem_neighborFinset H _ _).mp (Finset.mem_sdiff.mp hs).1⟩
  obtain ⟨s, hs_notL, hs_adj⟩ := hex_s
  have hC₁_ne_s : ∀ t : Fin 6, C₁ t ≠ s := fun t h =>
    hs_notL (h ▸ (Finset.insert_subset hvL hAL) (hC₁_in t))
  have hC₂_ne_s : ∀ t : Fin 6, 0 < t.1 → C₂ t ≠ s := fun t ht h =>
    hs_notL (h ▸ hBL (hC₂_inB t ht))
  -- Mapeo explícito:
  --   `p₁ 0 ↦ C₁ 0 = v`, `p₁ 1 ↦ C₁ 5`, `p₁ 2 ↦ C₁ 4`, `p₁ 3 ↦ s`
  --   `p₂ j ↦ C₁ j` (`j ∈ {1, 2, 3}`)
  --   `p₃ l ↦ C₂ l` (`l ∈ {1, 2, 3, 4}`)
  let f1 : Fin 4 → Fin (2 * k) := fun i =>
    match i.1 with
    | 0 => C₁ ⟨0, by omega⟩
    | 1 => C₁ ⟨5, by omega⟩
    | 2 => C₁ ⟨4, by omega⟩
    | _ => s
  let φ : Fin m → Fin (2 * k) := fun x =>
    if h1 : ∃ i : Fin 4, D.p₁ i = x then f1 h1.choose
    else if h2 : ∃ j : Fin 4, 0 < j.1 ∧ D.p₂ j = x then C₁ ⟨h2.choose.1, by omega⟩
    else if h3 : ∃ l : Fin 5, 0 < l.1 ∧ D.p₃ l = x then C₂ ⟨h3.choose.1, by omega⟩
    else v
  have hφ_p₁ : ∀ i : Fin 4, φ (D.p₁ i) = f1 i := fun i => by
    have hex : ∃ i' : Fin 4, D.p₁ i' = D.p₁ i := ⟨i, rfl⟩
    simp only [φ, dif_pos hex]; rw [D.hp₁.1 hex.choose_spec]
  have hφ_p₂ : ∀ j : Fin 4, 0 < j.1 → φ (D.p₂ j) = C₁ ⟨j.1, by omega⟩ := fun j hj => by
    have hnot1 : ¬ ∃ i : Fin 4, D.p₁ i = D.p₂ j := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₂] at hi; have := congrArg Fin.val (D.hp₂.1 hi); dsimp at this; omega
      · exact D.hdisj₁₂ i j (by omega) hj hi
    have hex2 : ∃ j' : Fin 4, 0 < j'.1 ∧ D.p₂ j' = D.p₂ j := ⟨j, hj, rfl⟩
    simp only [φ, dif_neg hnot1, dif_pos hex2]
    congr 1; apply Fin.ext; dsimp; exact congrArg Fin.val (D.hp₂.1 hex2.choose_spec.2)
  have hφ_p₃ : ∀ l : Fin 5, 0 < l.1 → φ (D.p₃ l) = C₂ ⟨l.1, by omega⟩ := fun l hl => by
    have hnot1 : ¬ ∃ i : Fin 4, D.p₁ i = D.p₃ l := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₃] at hi; have := congrArg Fin.val (D.hp₃.1 hi); dsimp at this; omega
      · exact D.hdisj₁₃ i l (by omega) hl hi
    have hnot2 : ¬ ∃ j : Fin 4, 0 < j.1 ∧ D.p₂ j = D.p₃ l := fun ⟨j, hj, h⟩ => D.hdisj₂₃ j l hj hl h
    have hex3 : ∃ l' : Fin 5, 0 < l'.1 ∧ D.p₃ l' = D.p₃ l := ⟨l, hl, rfl⟩
    simp only [φ, dif_neg hnot1, dif_neg hnot2, dif_pos hex3]
    congr 1; apply Fin.ext; dsimp; exact congrArg Fin.val (D.hp₃.1 hex3.choose_spec.2)
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by omega
    have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    all_goals simp only [f1, ha, hb] at hab
    all_goals first
      | exact Fin.ext (by omega)
      | exact absurd hab (hC₁_ne_s _)
      | exact absurd hab.symm (hC₁_ne_s _)
      | (have hv := congrArg Fin.val (hC₁.2.1 hab); dsimp at hv; omega)
  have hf1_ne_p2 : ∀ (i : Fin 4) (j : Fin 4), 0 < j.1 → f1 i ≠ C₁ ⟨j.1, by omega⟩ := by
    intro i j hj h
    have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
    rcases hi with hi | hi | hi | hi <;> simp only [f1, hi] at h
    · have hv := congrArg Fin.val (hC₁.2.1 h); dsimp at hv; omega
    · have hv := congrArg Fin.val (hC₁.2.1 h); dsimp at hv; omega
    · have hv := congrArg Fin.val (hC₁.2.1 h); dsimp at hv; omega
    · exact absurd h.symm (hC₁_ne_s _)
  have hf1_ne_p3 : ∀ (i : Fin 4) (l : Fin 5), 0 < l.1 → f1 i ≠ C₂ ⟨l.1, by omega⟩ := by
    intro i l hl h
    have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
    rcases hi with hi | hi | hi | hi <;> simp only [f1, hi] at h
    · exact hC₁_ne_C₂ _ ⟨l.1, by omega⟩ (by dsimp; omega) h
    · exact hC₁_ne_C₂ _ ⟨l.1, by omega⟩ (by dsimp; omega) h
    · exact hC₁_ne_C₂ _ ⟨l.1, by omega⟩ (by dsimp; omega) h
    · exact hC₂_ne_s ⟨l.1, by omega⟩ (by dsimp; omega) h.symm
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    rcases D.cover x₁ with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover x₂ with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · rw [hφ_p₁, hφ_p₁] at hEq; exact congrArg D.p₁ (hf1_inj hEq)
    · rw [hφ_p₁, hφ_p₂ j₂ hj₂] at hEq; exact absurd hEq (hf1_ne_p2 i₁ j₂ hj₂)
    · rw [hφ_p₁, hφ_p₃ l₂ hl₂] at hEq; exact absurd hEq (hf1_ne_p3 i₁ l₂ hl₂)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₁] at hEq; exact absurd hEq.symm (hf1_ne_p2 i₂ j₁ hj₁)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂] at hEq
      have hv := congrArg Fin.val (hC₁.2.1 hEq); dsimp at hv; exact congrArg D.p₂ (Fin.ext hv)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₃ l₂ hl₂] at hEq
      exact absurd hEq (hC₁_ne_C₂ _ ⟨l₂.1, by omega⟩ (by dsimp; omega))
    · rw [hφ_p₃ l₁ hl₁, hφ_p₁] at hEq; exact absurd hEq.symm (hf1_ne_p3 i₂ l₁ hl₁)
    · rw [hφ_p₃ l₁ hl₁, hφ_p₂ j₂ hj₂] at hEq
      exact absurd hEq.symm (hC₁_ne_C₂ _ ⟨l₁.1, by omega⟩ (by dsimp; omega))
    · rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂] at hEq
      have hv := congrArg Fin.val (hC₂.2.1 hEq); dsimp at hv; exact congrArg D.p₃ (Fin.ext hv)
  have hC₁_step : ∀ (t : ℕ) (ht : t + 1 < 6), H.Adj (C₁ ⟨t, by omega⟩) (C₁ ⟨t + 1, by omega⟩) := fun t ht => by
    have hstep := hC₁.2.2 ⟨t, by omega⟩
    have hm : (t + 1) % 6 = t + 1 := Nat.mod_eq_of_lt ht
    convert hstep using 2; exact Fin.ext hm.symm
  have hC₁_05 : H.Adj (C₁ ⟨0, by omega⟩) (C₁ ⟨5, by omega⟩) := by
    have hstep := (hC₁.2.2 ⟨5, by omega⟩).symm
    have h0 : (⟨(5 + 1) % 6, by omega⟩ : Fin 6) = ⟨0, by omega⟩ := rfl
    rwa [h0] at hstep
  have hC₂_step : ∀ (t : ℕ) (ht : t + 1 < 6), H.Adj (C₂ ⟨t, by omega⟩) (C₂ ⟨t + 1, by omega⟩) := fun t ht => by
    have hstep := hC₂.2.2 ⟨t, by omega⟩
    have hm : (t + 1) % 6 = t + 1 := Nat.mod_eq_of_lt ht
    convert hstep using 2; exact Fin.ext hm.symm
  have hφ_adj : ∀ {x y : Fin m}, T.Adj x y → H.Adj (φ x) (φ y) := by
    intro x y hxy
    rcases D.cover x with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover y with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₁ i₁ i₂ hxy with h | h
      · rw [hφ_p₁, hφ_p₁]
        have hi : i₁.1 = 0 ∨ i₁.1 = 1 ∨ i₁.1 = 2 := by omega
        rcases hi with hi | hi | hi
        · have hi2 : i₂.1 = 1 := by omega
          simp only [f1, hi, hi2]; exact hC₁_05
        · have hi2 : i₂.1 = 2 := by omega
          simp only [f1, hi, hi2]; exact (hC₁_step 4 (by omega)).symm
        · have hi2 : i₂.1 = 3 := by omega
          simp only [f1, hi, hi2]; exact hs_adj
      · rw [hφ_p₁, hφ_p₁]
        have hi : i₂.1 = 0 ∨ i₂.1 = 1 ∨ i₂.1 = 2 := by omega
        rcases hi with hi | hi | hi
        · have hi1 : i₁.1 = 1 := by omega
          simp only [f1, hi, hi1]; exact hC₁_05.symm
        · have hi1 : i₁.1 = 2 := by omega
          simp only [f1, hi, hi1]; exact hC₁_step 4 (by omega)
        · have hi1 : i₁.1 = 3 := by omega
          simp only [f1, hi, hi1]; exact hs_adj.symm
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨0, by omega⟩ j₂ hxy with h | h
        · rw [hφ_p₁, hφ_p₂ j₂ hj₂]; simp only [f1, hi0]
          have hj21 : (⟨j₂.1, by omega⟩ : Fin 6) = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hj21]; exact hC₁_step 0 (by omega)
        · dsimp at h; omega
      · exact absurd hxy (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₁ j₂ (by omega) hj₂)
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨0, by omega⟩ l₂ hxy with h | h
        · rw [hφ_p₁, hφ_p₃ l₂ hl₂]; simp only [f1, hi0]; rw [hC₁0, ← hC₂0]
          have hl21 : (⟨l₂.1, by omega⟩ : Fin 6) = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hl21]; exact hC₂_step 0 (by omega)
        · dsimp at h; omega
      · exact absurd hxy (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₁ l₂ (by omega) hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ ⟨0, by omega⟩ hxy with h | h
        · dsimp at h; omega
        · rw [hφ_p₂ j₁ hj₁, hφ_p₁]; simp only [f1, hi0]
          have hj11 : (⟨j₁.1, by omega⟩ : Fin 6) = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hj11]; exact (hC₁_step 0 (by omega)).symm
      · exact absurd hxy.symm (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₂ j₁ (by omega) hj₁)
    · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ j₂ hxy with h | h
      · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂]
        have heq : (⟨j₂.1, by omega⟩ : Fin 6) = ⟨j₁.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hC₁_step j₁.1 (by omega)
      · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂]
        have heq : (⟨j₁.1, by omega⟩ : Fin 6) = ⟨j₂.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (hC₁_step j₂.1 (by omega)).symm
    · exact absurd hxy (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₁ l₂ hj₁ hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hxy
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ ⟨0, by omega⟩ hxy with h | h
        · dsimp at h; omega
        · rw [hφ_p₃ l₁ hl₁, hφ_p₁]; simp only [f1, hi0]; rw [hC₁0, ← hC₂0]
          have hl11 : (⟨l₁.1, by omega⟩ : Fin 6) = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
          rw [hl11]; exact (hC₂_step 0 (by omega)).symm
      · exact absurd hxy.symm (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₂ l₁ (by omega) hl₁)
    · exact absurd hxy.symm (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₂ l₁ hj₂ hl₁)
    · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ l₂ hxy with h | h
      · rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂]
        have heq : (⟨l₂.1, by omega⟩ : Fin 6) = ⟨l₁.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hC₂_step l₁.1 (by omega)
      · rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂]
        have heq : (⟨l₁.1, by omega⟩ : Fin 6) = ⟨l₂.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (hC₂_step l₂.1 (by omega)).symm
  exact ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

/-! ### Parte 2: Lema auxiliar de colores en árboles de diámetro ≥ 6 y paridad en caminos -/

private lemma b_not_ne {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

private lemma b_step_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_true_of_ne_false {a b : Bool} (h : a ≠ b) (ha : a = false) : b = true := by
  cases b <;> simp_all

private lemma bool_false_of_ne_true {a b : Bool} (h : a ≠ b) (ha : a = true) : b = false := by
  cases b <;> simp_all

/-- Si un árbol `T` tiene diámetro `≥ 6` (`∃ u v, 6 ≤ T.dist u v`), entonces para toda
    2-coloración propia `side : Fin m → Bool`, ambos colores contienen al menos `2` vértices
    internos (`deg ≥ 2`). -/
private lemma diam_ge6_both_internal_ge2 {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (side : Fin m → Bool) (hbip : ∀ a b, T.Adj a b → side a ≠ side b)
    (u v : Fin m) (hdist : 6 ≤ T.dist u v) :
    let K : Finset (Fin m) := Finset.univ.filter (fun x => 2 ≤ T.degree x)
    2 ≤ (K.filter (fun x => side x = true)).card ∧
    2 ≤ (K.filter (fun x => side x = false)).card := by
  intro K
  obtain ⟨w0, _⟩ := hT.connected.exists_walk_length_eq_dist u v
  let w : T.Walk u v := w0.bypass
  have hw_path : w.IsPath := w0.bypass_isPath
  have hw_len : 6 ≤ w.length := by have := SimpleGraph.dist_le w; omega
  have hint_inK : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → w.getVert i ∈ K := fun i hi1 hi5 => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have ha : T.Adj (w.getVert i) (w.getVert (i - 1)) := by
      have h := (w.adj_getVert_succ (by omega : i - 1 < w.length)).symm
      have heq1 : i - 1 + 1 = i := by omega
      rwa [heq1] at h
    have hb : T.Adj (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ (by omega : i < w.length)
    have hne : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
      intro h
      rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
      have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
    have hsub : ({w.getVert (i - 1), w.getVert (i + 1)} : Finset (Fin m)) ⊆ T.neighborFinset (w.getVert i) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (mem_neighborFinset T _ _).mpr ha
      · exact (mem_neighborFinset T _ _).mpr hb
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  have hne13 : w.getVert 1 ≠ w.getVert 3 := by
    intro h
    rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
    have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
  have hne24 : w.getVert 2 ≠ w.getVert 4 := by
    intro h
    rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
    have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
  have hs12 : side (w.getVert 1) ≠ side (w.getVert 2) := hbip _ _ (w.adj_getVert_succ (by omega))
  have hs23 : side (w.getVert 2) ≠ side (w.getVert 3) := hbip _ _ (w.adj_getVert_succ (by omega))
  have hs34 : side (w.getVert 3) ≠ side (w.getVert 4) := hbip _ _ (w.adj_getVert_succ (by omega))
  have hs13 : side (w.getVert 1) = side (w.getVert 3) := bool_eq_of_ne_of_ne hs12 hs23
  have hs24 : side (w.getVert 2) = side (w.getVert 4) := bool_eq_of_ne_of_ne hs23 hs34
  cases h1 : side (w.getVert 1)
  · have h3 : side (w.getVert 3) = false := hs13.symm.trans h1
    have h2 : side (w.getVert 2) = true := bool_true_of_ne_false hs12 h1
    have h4 : side (w.getVert 4) = true := hs24.symm.trans h2
    refine ⟨?_, ?_⟩
    · have hsub : ({w.getVert 2, w.getVert 4} : Finset (Fin m)) ⊆ K.filter (fun x => side x = true) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hint_inK 2 (by omega) (by omega), h2⟩
        · exact Finset.mem_filter.mpr ⟨hint_inK 4 (by omega) (by omega), h4⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne24] at this
    · have hsub : ({w.getVert 1, w.getVert 3} : Finset (Fin m)) ⊆ K.filter (fun x => side x = false) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hint_inK 1 (by omega) (by omega), h1⟩
        · exact Finset.mem_filter.mpr ⟨hint_inK 3 (by omega) (by omega), h3⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne13] at this
  · have h3 : side (w.getVert 3) = true := hs13.symm.trans h1
    have h2 : side (w.getVert 2) = false := bool_false_of_ne_true hs12 h1
    have h4 : side (w.getVert 4) = false := hs24.symm.trans h2
    refine ⟨?_, ?_⟩
    · have hsub : ({w.getVert 1, w.getVert 3} : Finset (Fin m)) ⊆ K.filter (fun x => side x = true) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hint_inK 1 (by omega) (by omega), h1⟩
        · exact Finset.mem_filter.mpr ⟨hint_inK 3 (by omega) (by omega), h3⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne13] at this
    · have hsub : ({w.getVert 2, w.getVert 4} : Finset (Fin m)) ⊆ K.filter (fun x => side x = false) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hint_inK 2 (by omega) (by omega), h2⟩
        · exact Finset.mem_filter.mpr ⟨hint_inK 4 (by omega) (by omega), h4⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne24] at this

private lemma path_bipartition_parity {m r : ℕ} {T : SimpleGraph (Fin m)}
    (side : Fin m → Bool) (hbip : ∀ a b, T.Adj a b → side a ≠ side b)
    (q : Fin (r + 1) → Fin m) (hq : Paths.IsSimplePath T r q)
    (i : Fin (r + 1)) :
    side (q i) = if Even i.1 then side (q ⟨0, by omega⟩) else !(side (q ⟨0, by omega⟩)) := by
  obtain ⟨t, ht⟩ := i
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := hbip _ _ (hq.2 ⟨t, by omega⟩)
    have hprev := ih (by omega)
    dsimp at hprev hstep ⊢
    by_cases he : Even t
    · have ho : ¬ Even (t + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp only [he, ho, ↓reduceIte] at hprev ⊢
      rw [hprev] at hstep; exact b_step_not hstep
    · have he' : Even (t + 1) := by rw [Nat.even_add_one]; exact he
      simp only [he, he', ↓reduceIte] at hprev ⊢
      rw [hprev] at hstep; have h := b_step_not hstep; simpa using h

/-- Cierre unificado de todos los árboles con `f = 7` vértices internos cuando `n / 2 = 11` y
    `m ∈ {10, 11}` (cubre automáticamente el único caso `m = 10, r = 3` y TODOS los árboles de 4
    hojas `m = 11, r = 4` sin enumerar ningún árbol!). -/
private lemma erdos_580_k11_seven_internal {n m : ℕ}
    (hk11 : n / 2 = 11) (hm_range : m = 10 ∨ m = 11)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hK7 : (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card = 7) :
    T.IsContained G := by
  by_cases hdiam : ∀ u v : Fin m, T.dist u v ≤ 5
  · exact Diam5.erdos_580_diam_le_five n G hG m hm T hT hdiam
  push Not at hdiam
  obtain ⟨u, v, huv⟩ := hdiam
  set K : Finset (Fin m) := Finset.univ.filter (fun x => 2 ≤ T.degree x)
  obtain ⟨hleaf, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
  obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
  let R0t : Finset (Fin m) := Kᶜ.filter (fun x => side0 x = true)
  let R0f : Finset (Fin m) := Kᶜ.filter (fun x => side0 x = false)
  let K0t : Finset (Fin m) := K.filter (fun x => side0 x = true)
  let K0f : Finset (Fin m) := K.filter (fun x => side0 x = false)
  have hR0_sum : R0t.card + R0f.card = m - 7 := by
    have hd : Disjoint R0t R0f := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    rw [← Finset.card_union_of_disjoint hd]
    have hu : R0t ∪ R0f = Kᶜ := by
      ext x; simp only [R0t, R0f, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx,
             fun hx => by cases side0 x <;> simp [hx]⟩
    rw [hu]; have := Finset.card_compl_add_card K; rw [Fintype.card_fin] at this; omega
  have hK0_sum : K0t.card + K0f.card = 7 := by
    have hd : Disjoint K0t K0f := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    rw [← Finset.card_union_of_disjoint hd]
    have hu : K0t ∪ K0f = K := by
      ext x; simp only [K0t, K0f, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx,
             fun hx => by cases side0 x <;> simp [hx]⟩
    rw [hu]; exact hK7
  -- Elegimos orientación `side ∈ {side0, !side0}` para maximizar `R_B.card` (y en caso de empate `2 = 2`,
  -- maximizar `|K ∩ false| ≥ 4`).
  have hex_good : ∃ side : Fin m → Bool, (∀ a b, T.Adj a b → side a ≠ side b) ∧
      let R_B := Kᶜ.filter (fun x => side x = false)
      (11 - m + R_B.card ≥ 3 ∨
        (m = 11 ∧ R_B.card = 2 ∧ 4 ≤ (K.filter (fun x => side x = false)).card)) := by
    by_cases h1 : 11 - m + R0f.card ≥ 3
    · exact ⟨side0, hbip0, Or.inl h1⟩
    · by_cases h2 : 11 - m + R0t.card ≥ 3
      · refine ⟨fun x => !(side0 x), fun a b hab => b_not_ne (hbip0 a b hab), Or.inl ?_⟩
        have heq : Kᶜ.filter (fun x => (!(side0 x)) = false) = R0t := by
          ext x; simp only [R0t, Finset.mem_filter, Bool.not_eq_false']
        change 11 - m + (Kᶜ.filter (fun x => (!(side0 x)) = false)).card ≥ 3
        rw [heq]; exact h2
      · -- Necesariamente `m = 11` y `R0t.card = 2`, `R0f.card = 2`!
        by_cases hK4 : 4 ≤ K0f.card
        · refine ⟨side0, hbip0, Or.inr ?_⟩
          change m = 11 ∧ R0f.card = 2 ∧ 4 ≤ K0f.card
          omega
        · refine ⟨fun x => !(side0 x), fun a b hab => b_not_ne (hbip0 a b hab), Or.inr ?_⟩
          have heqR : Kᶜ.filter (fun x => (!(side0 x)) = false) = R0t := by
            ext x; simp only [R0t, Finset.mem_filter, Bool.not_eq_false']
          have heqK : K.filter (fun x => (!(side0 x)) = false) = K0t := by
            ext x; simp only [K0t, Finset.mem_filter, Bool.not_eq_false']
          change m = 11 ∧ (Kᶜ.filter (fun x => (!(side0 x)) = false)).card = 2 ∧
            4 ≤ (K.filter (fun x => (!(side0 x)) = false)).card
          rw [heqR, heqK]; omega
  obtain ⟨side, hbip, hgood⟩ := hex_good
  set R_B : Finset (Fin m) := Kᶜ.filter (fun x => side x = false)
  have hboth := diam_ge6_both_internal_ge2 T hT side hbip u v huv
  dsimp only at hboth
  have hKt_sub : K.filter (fun x => side x = true) ⊆ Finset.univ.filter (fun x => side x = true) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hKf_eq : K.filter (fun x => side x = false) = (Finset.univ.filter (fun x => side x = false)) \ R_B := by
    ext x; simp only [R_B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl]
    exact ⟨fun ⟨hxK, hxs⟩ => ⟨hxs, fun ⟨hnotK, _⟩ => hnotK hxK⟩,
           fun ⟨hxs, hnot⟩ => ⟨by by_contra h; exact hnot ⟨h, hxs⟩, hxs⟩⟩
  have hp_ge2 : 2 ≤ (Finset.univ.filter (fun x => side x = true)).card :=
    hboth.1.trans (Finset.card_le_card hKt_sub)
  have hq'_ge2 : 2 ≤ ((Finset.univ.filter (fun x => side x = false)) \ R_B).card := by
    rw [← hKf_eq]; exact hboth.2
  have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => (Finset.mem_filter.mp hw).2
  have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw =>
    hleaf w (Finset.mem_compl.mp (Finset.mem_filter.mp hw).1)
  refine Infinite.erdos_580_bipartite_leaf_bound G hG hm T hT K (by omega)
    (hK_tree (Finset.card_pos.mp (by rw [hK7]; omega))) parent hpar_in hleaves side hbip R_B hRB_side hRB_leaf
    (by omega) (by omega) ?_
  have h55 : (K.card - 2) * (n / 2) = 55 := by rw [hK7, hk11]
  rcases hgood with h3 | ⟨hm11, hRB2, hKf4⟩
  · have hprod1 : 1 ≤ ((Finset.univ.filter (fun x => side x = true)).card - 1) *
        (((Finset.univ.filter (fun x => side x = false)) \ R_B).card - 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hmul : 55 ≤ (n / 2) * (n / 2 - m + R_B.card + 2) := by
      rw [hk11]
      exact le_trans (by decide : 55 ≤ 11 * 5) (Nat.mul_le_mul_left 11 (by omega))
    omega
  · -- `m = 11`, `R_B.card = 2`, `|K ∩ false| ≥ 4`, y `|A| = |K ∩ true| + |R_A| ≥ 2 + 2 = 4`!
    have hRB_le_tot : (Finset.univ.filter (fun x => side x = true)).card +
        ((Finset.univ.filter (fun x => side x = false)) \ R_B).card + R_B.card = m := by
      have hdisj1 : Disjoint (Finset.univ.filter (fun x => side x = true))
          (Finset.univ.filter (fun x => side x = false)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
      have hun : Finset.univ.filter (fun x => side x = true) ∪
          Finset.univ.filter (fun x => side x = false) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases side x <;> simp
      have hsubR : R_B ⊆ Finset.univ.filter (fun x => side x = false) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have h1 := Finset.card_union_of_disjoint hdisj1
      rw [hun, Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_sdiff_add_card_eq_card hsubR
      omega
    have hq'_ge4 : 4 ≤ ((Finset.univ.filter (fun x => side x = false)) \ R_B).card := by
      rw [← hKf_eq]; exact hKf4
    have hq'_le5 : ((Finset.univ.filter (fun x => side x = false)) \ R_B).card ≤ 5 := by
      -- `|K ∩ true| + |K ∩ false| = 7` y `|K ∩ true| ≥ 2`, luego `|K ∩ false| ≤ 5`!
      have hdisjK : Disjoint (K.filter (fun x => side x = true)) (K.filter (fun x => side x = false)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
      have hunK : K.filter (fun x => side x = true) ∪ K.filter (fun x => side x = false) = K := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx,
               fun hx => by cases side x <;> simp [hx]⟩
      have hKsum := Finset.card_union_of_disjoint hdisjK
      rw [hunK, hK7] at hKsum
      have hKt2 : 2 ≤ (K.filter (fun x => side x = true)).card := hboth.1
      rw [← hKf_eq]; omega
    have hprod12 : 12 ≤ ((Finset.univ.filter (fun x => side x = true)).card - 1) *
        (((Finset.univ.filter (fun x => side x = false)) \ R_B).card - 1) := by
      have hcases : ((Finset.univ.filter (fun x => side x = false)) \ R_B).card = 4 ∨
          ((Finset.univ.filter (fun x => side x = false)) \ R_B).card = 5 := by omega
      rcases hcases with hq4 | hq5
      · have hp5 : (Finset.univ.filter (fun x => side x = true)).card = 5 := by omega
        rw [hp5, hq4]
      · have hp4 : (Finset.univ.filter (fun x => side x = true)).card = 4 := by omega
        rw [hp4, hq5]
    have h44 : (n / 2) * (n / 2 - m + R_B.card + 2) = 44 := by rw [hRB2, hk11, hm11]
    omega

/-! ### Parte 3: Cierre de todas las arañas de 3 ramas en `m = 11` (`k = 11`) -/

/-- Resuelve el caso `T(2, 2, 6)` y `T(2, 4, 4)` para `m = 11, k = 11`:
    las 3 hojas están a distancia par del centro (`R_B.card = 3`, `p = 5`, `q' = 3`), dando
    `2 * e(H[L]) ≥ 64 > 60 = 6 * 10`, lo que cierra directamente por `Spiders.spider_two_of_dense_L`. -/
private lemma erdos_580_m11_spider_2_even {n m b d : ℕ}
    (hk11 : n / 2 = 11) (hm11 : m = 11)
    (hbd : (b = 2 ∧ d = 6) ∨ (b = 4 ∧ d = 4))
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T 2 b d) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
  let side : Fin m → Bool := if side0 (D.p₁ ⟨0, by omega⟩) = false then side0 else fun x => !(side0 x)
  have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
    dsimp only [side]; split_ifs
    · exact hbip0 u v huv
    · exact b_not_ne (hbip0 u v huv)
  have hside_even : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
      q ⟨0, by omega⟩ = D.p₁ ⟨0, by omega⟩ →
      ∀ i : Fin (r + 1), side (q i) = if Even i.1 then false else true := by
    intro r q hq hq0 i
    have hp := path_bipartition_parity side hbip q hq i
    have h0f : side (D.p₁ ⟨0, by omega⟩) = false := by
      dsimp only [side]; split_ifs with h
      · exact h
      · cases hx : side0 (D.p₁ ⟨0, by omega⟩) <;> simp_all
    rw [hq0, h0f] at hp
    by_cases he : Even i.1 <;> simp [he] at hp ⊢ <;> exact hp
  let leaf₁ := D.p₁ ⟨2, by omega⟩
  let leaf₂ := D.p₂ ⟨b, by omega⟩
  let leaf₃ := D.p₃ ⟨d, by omega⟩
  let R_B : Finset (Fin m) := {leaf₁, leaf₂, leaf₃}
  have h12 : leaf₁ ≠ leaf₂ := D.hdisj₁₂ ⟨2, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h13 : leaf₁ ≠ leaf₃ := D.hdisj₁₃ ⟨2, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h23 : leaf₂ ≠ leaf₃ := D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hRB_card : R_B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => by
    simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rw [hside_even 2 D.p₁ D.hp₁ rfl]; simp [show Even 2 from ⟨1, rfl⟩]
    · rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]
      have heb : Even b := by rcases hbd with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
      simp [heb]
    · rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]
      have hed : Even d := by rcases hbd with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact ⟨3, rfl⟩; exact ⟨2, rfl⟩
      simp [hed]
  have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
    simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₁ ⟨1, by omega⟩, (D.hp₁.2 ⟨1, by omega⟩).symm, D.leaf₁_unique_adj hT⟩
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₂ ⟨b - 1, by omega⟩, (by convert (D.hp₂.2 ⟨b - 1, by omega⟩).symm using 2 <;> (ext; dsimp; try omega)),
         D.leaf₂_unique_adj hT⟩
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₃ ⟨d - 1, by omega⟩, (by convert (D.hp₃.2 ⟨d - 1, by omega⟩).symm using 2 <;> (ext; dsimp; try omega)),
         D.leaf₃_unique_adj hT⟩
  -- `p ≥ 5` (vértices a distancia impar) y `q' ≥ 3` (vértices no-hoja a distancia par)!
  have hp_ge5 : 5 ≤ (Finset.univ.filter (fun u => side u = true)).card := by
    let v1 := D.p₁ ⟨1, by omega⟩
    let v2 := D.p₂ ⟨1, by omega⟩
    let v3 := D.p₃ ⟨1, by omega⟩
    let v4 := D.p₃ ⟨3, by omega⟩
    let v5 := if hb : b = 2 then D.p₃ ⟨5, by omega⟩ else D.p₂ ⟨3, by omega⟩
    have hsub : ({v1, v2, v3, v4, v5} : Finset (Fin m)) ⊆ Finset.univ.filter (fun u => side u = true) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rw [hside_even 2 D.p₁ D.hp₁ rfl]; simp
      · rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]; simp
      · rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp
      · rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show ¬ Even 3 by decide]
      · rcases hbd with ⟨hb2, hd6⟩ | ⟨hb4, hd4⟩
        · simp only [v5, dif_pos hb2]; rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show ¬ Even 5 by decide]
        · simp only [v5, dif_neg (show ¬ b = 2 by omega)]; rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]
          simp [show ¬ Even 3 by decide]
    have hne12 : v1 ≠ v2 := D.hdisj₁₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hne13 : v1 ≠ v3 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hne14 : v1 ≠ v4 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hne23 : v2 ≠ v3 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hne24 : v2 ≠ v4 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hne34 : v3 ≠ v4 := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have hne5 : v1 ≠ v5 ∧ v2 ≠ v5 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
      rcases hbd with ⟨hb2, hd6⟩ | ⟨hb4, hd4⟩
      · simp only [v1, v2, v3, v4, v5, dif_pos hb2]
        exact ⟨D.hdisj₁₃ ⟨1, by omega⟩ ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega),
               D.hdisj₂₃ ⟨1, by omega⟩ ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega),
               fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega,
               fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega⟩
      · simp only [v1, v2, v3, v4, v5, dif_neg (show ¬ b = 2 by omega)]
        exact ⟨D.hdisj₁₂ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega),
               fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega,
               fun h => D.hdisj₂₃ ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => D.hdisj₂₃ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14, hne5.1]),
        Finset.card_insert_of_notMem (by simp [hne23, hne24, hne5.2.1]),
        Finset.card_insert_of_notMem (by simp [hne34, hne5.2.2.1]),
        Finset.card_pair hne5.2.2.2] at hcard
    exact hcard
  have hq'_ge3 : 3 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
    let u1 := D.p₁ ⟨0, by omega⟩
    let u2 := D.p₃ ⟨2, by omega⟩
    let u3 := if hb : b = 2 then D.p₃ ⟨4, by omega⟩ else D.p₂ ⟨2, by omega⟩
    have hu12 : u1 ≠ u2 := fun h => by
      dsimp only [u1, u2] at h; rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have hu13 : u1 ≠ u3 := by
      rcases hbd with ⟨hb2, hd6⟩ | ⟨hb4, hd4⟩
      · simp only [u1, u3, dif_pos hb2]; intro h; rw [D.hroot₁₃] at h
        have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
      · simp only [u1, u3, dif_neg (show ¬ b = 2 by omega)]; intro h; rw [D.hroot₁₂] at h
        have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
    have hu23 : u2 ≠ u3 := by
      rcases hbd with ⟨hb2, hd6⟩ | ⟨hb4, hd4⟩
      · simp only [u2, u3, dif_pos hb2]; intro h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
      · simp only [u2, u3, dif_neg (show ¬ b = 2 by omega)]
        exact fun h => D.hdisj₂₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hnotR1 : u1 ∉ R_B := by
      simp only [R_B, leaf₁, leaf₂, leaf₃, u1, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega,
              fun h => by rw [D.hroot₁₂] at h; have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega,
              fun h => by rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega⟩
    have hnotR2 : u2 ∉ R_B := by
      simp only [R_B, leaf₁, leaf₂, leaf₃, u2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => D.hdisj₁₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
             fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
             fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega⟩
    have hnotR3 : u3 ∉ R_B := by
      simp only [R_B, leaf₁, leaf₂, leaf₃, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hbd with ⟨hb2, hd6⟩ | ⟨hb4, hd4⟩
      · simp only [u3, dif_pos hb2]
        exact ⟨fun h => D.hdisj₁₃ ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega⟩
      · simp only [u3, dif_neg (show ¬ b = 2 by omega)]
        exact ⟨fun h => D.hdisj₁₂ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega,
               D.hdisj₂₃ ⟨2, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
    have hsub : ({u1, u2, u3} : Finset (Fin m)) ⊆ (Finset.univ.filter (fun u => side u = false)) \ R_B := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnotR1⟩
        rw [hside_even 2 D.p₁ D.hp₁ rfl]; simp
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnotR2⟩
        rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 2 from ⟨1, rfl⟩]
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnotR3⟩
        rcases hbd with ⟨hb2, hd6⟩ | ⟨hb4, hd4⟩
        · simp only [u3, dif_pos hb2]; rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 4 from ⟨2, rfl⟩]
        · simp only [u3, dif_neg (show ¬ b = 2 by omega)]; rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]
          simp [show Even 2 from ⟨1, rfl⟩]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23] at hcard
    exact hcard
  have hpeel := Bipartite.normalized_bipartite_peeling_lower hm_le_k H L hL_card hL_deg
    T hT hnotH side hbip R_B hRB_side hRB_leaf (by omega) (by omega)
  dsimp only at hpeel
  have hprod8 : 8 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
      (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) := by
    have := Nat.mul_le_mul (by omega : 4 ≤ (Finset.univ.filter (fun u => side u = true)).card - 1)
      (by omega : 2 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)
    omega
  have h55 : (n / 2) * (n / 2 - m + R_B.card + 2) = 55 := by rw [hRB_card, hk11, hm11]
  have h60 : (b + d - 2) * (n / 2 - 1) = 60 := by rw [hk11]; rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hb2 : 2 ≤ b := by omega
  have hd2 : 2 ≤ d := by omega
  exact hnotH (Spiders.spider_two_of_dense_L hb2 hd2 hm_le_k (by omega) H L hL_card hS_indep hL_deg T hT D
    (by omega) (by omega))

/-- Resuelve `T(2, 3, 5)` para `m = 11, k = 11`:
    - Si `H[L]` tiene un ciclo de longitud `≥ 7`: `proper_cycle_of_hamiltonian_edges` + `spider_two_of_proper_cycle`.
    - Si `H[L]` NO tiene ningún ciclo de longitud `≥ 7`: `Kopylov.eleven_vertex_no_C7_structure` + `embed_spider_235_of_two_C6`! -/
private lemma erdos_580_m11_spider_235 {n m : ℕ}
    (hk11 : n / 2 = 11) (hm11 : m = 11)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T 2 3 5) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  -- 1) Pelado bipartito con `side (root) = true`, `R_B = {p₂ 3, p₃ 5}` (`p = 5`, `q' = 4`) → `2 * e(H[L]) ≥ 56`!
  obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
  let side : Fin m → Bool := if side0 (D.p₁ ⟨0, by omega⟩) = true then side0 else fun x => !(side0 x)
  have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
    dsimp only [side]; split_ifs
    · exact hbip0 u v huv
    · exact b_not_ne (hbip0 u v huv)
  have hside_val : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
      q ⟨0, by omega⟩ = D.p₁ ⟨0, by omega⟩ →
      ∀ i : Fin (r + 1), side (q i) = if Even i.1 then true else false := by
    intro r q hq hq0 i
    have hp := path_bipartition_parity side hbip q hq i
    have h0t : side (D.p₁ ⟨0, by omega⟩) = true := by
      dsimp only [side]; split_ifs with h
      · exact h
      · cases hx : side0 (D.p₁ ⟨0, by omega⟩) <;> simp_all
    rw [hq0, h0t] at hp
    by_cases he : Even i.1 <;> simp [he] at hp ⊢ <;> exact hp
  let leaf₂ := D.p₂ ⟨3, by omega⟩
  let leaf₃ := D.p₃ ⟨5, by omega⟩
  let R_B : Finset (Fin m) := {leaf₂, leaf₃}
  have h23 : leaf₂ ≠ leaf₃ := D.hdisj₂₃ ⟨3, by omega⟩ ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hRB_card : R_B.card = 2 := Finset.card_pair h23
  have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => by
    simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [hside_val 3 D.p₂ D.hp₂ D.hroot₁₂.symm]; simp [show ¬ Even 3 by decide]
    · rw [hside_val 5 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show ¬ Even 5 by decide]
  have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
    simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₂ ⟨2, by omega⟩, (D.hp₂.2 ⟨2, by omega⟩).symm, D.leaf₂_unique_adj hT⟩
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₃ ⟨4, by omega⟩, (D.hp₃.2 ⟨4, by omega⟩).symm, D.leaf₃_unique_adj hT⟩
  have hp_ge5 : 5 ≤ (Finset.univ.filter (fun u => side u = true)).card := by
    let v1 := D.p₁ ⟨0, by omega⟩
    let v2 := D.p₁ ⟨2, by omega⟩
    let v3 := D.p₂ ⟨2, by omega⟩
    let v4 := D.p₃ ⟨2, by omega⟩
    let v5 := D.p₃ ⟨4, by omega⟩
    have hsub : ({v1, v2, v3, v4, v5} : Finset (Fin m)) ⊆ Finset.univ.filter (fun u => side u = true) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rw [hside_val 2 D.p₁ D.hp₁ rfl]; simp
      · rw [hside_val 2 D.p₁ D.hp₁ rfl]; simp [show Even 2 from ⟨1, rfl⟩]
      · rw [hside_val 3 D.p₂ D.hp₂ D.hroot₁₂.symm]; simp [show Even 2 from ⟨1, rfl⟩]
      · rw [hside_val 5 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 2 from ⟨1, rfl⟩]
      · rw [hside_val 5 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 4 from ⟨2, rfl⟩]
    have h12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
    have h13 : v1 ≠ v3 := fun h => by dsimp only [v1, v3] at h; rw [D.hroot₁₂] at h; have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
    have h14 : v1 ≠ v4 := fun h => by dsimp only [v1, v4] at h; rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have h15 : v1 ≠ v5 := fun h => by dsimp only [v1, v5] at h; rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have h23' : v2 ≠ v3 := D.hdisj₁₂ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h24 : v2 ≠ v4 := D.hdisj₁₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h25 : v2 ≠ v5 := D.hdisj₁₃ ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h34 : v3 ≠ v4 := D.hdisj₂₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h35 : v3 ≠ v5 := D.hdisj₂₃ ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h45 : v4 ≠ v5 := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
        Finset.card_insert_of_notMem (by simp [h23', h24, h25]),
        Finset.card_insert_of_notMem (by simp [h34, h35]),
        Finset.card_pair h45] at hcard
    exact hcard
  have hq'_ge4 : 4 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
    let u1 := D.p₁ ⟨1, by omega⟩
    let u2 := D.p₂ ⟨1, by omega⟩
    let u3 := D.p₃ ⟨1, by omega⟩
    let u4 := D.p₃ ⟨3, by omega⟩
    have h12 : u1 ≠ u2 := D.hdisj₁₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h13 : u1 ≠ u3 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h14 : u1 ≠ u4 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h23' : u2 ≠ u3 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h24 : u2 ≠ u4 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h34 : u3 ≠ u4 := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have hsub : ({u1, u2, u3, u4} : Finset (Fin m)) ⊆ (Finset.univ.filter (fun u => side u = false)) \ R_B := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hside_val 2 D.p₁ D.hp₁ rfl]; simp⟩, ?_⟩
        simp only [R_B, leaf₂, leaf₃, u1, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨D.hdisj₁₂ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega),
               D.hdisj₁₃ ⟨1, by omega⟩ ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hside_val 3 D.p₂ D.hp₂ D.hroot₁₂.symm]; simp⟩, ?_⟩
        simp only [R_B, leaf₂, leaf₃, u2, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega,
               D.hdisj₂₃ ⟨1, by omega⟩ ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hside_val 5 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp⟩, ?_⟩
        simp only [R_B, leaf₂, leaf₃, u3, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => D.hdisj₂₃ ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hside_val 5 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show ¬ Even 3 by decide]⟩, ?_⟩
        simp only [R_B, leaf₂, leaf₃, u4, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => D.hdisj₂₃ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23', h24]),
        Finset.card_pair h34] at hcard
    exact hcard
  have hpeel := Bipartite.normalized_bipartite_peeling_lower hm_le_k H L hL_card hL_deg
    T hT hnotH side hbip R_B hRB_side hRB_leaf (by omega) (by omega)
  dsimp only at hpeel
  have hprod12 : 12 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
      (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) := by
    have := Nat.mul_le_mul (by omega : 4 ≤ (Finset.univ.filter (fun u => side u = true)).card - 1)
      (by omega : 3 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)
    omega
  have h44 : (n / 2) * (n / 2 - m + R_B.card + 2) = 44 := by rw [hRB_card, hk11, hm11]
  have heL_ge56 : 56 ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
  have hcardL : Fintype.card (L : Set (Fin (2 * (n / 2)))) = 11 := by simp [hL_card, hk11]
  -- 2) Bifurcación por existencia de un ciclo de longitud `≥ 7` en `H[L]`!
  by_cases hex7 : ∃ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
      7 ≤ c ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C
  · obtain ⟨c, C, hc7, hC⟩ := hex7
    have hc_le : c ≤ 11 := by
      have := Fintype.card_le_of_injective C hC.2.1; rw [Fintype.card_fin, hcardL] at this; exact this
    by_cases hlt11 : c < 11
    · exact hnotH (Spiders.spider_two_of_proper_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
        H L hL_card hS_indep hL_deg T hT D
        (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
        (fun i => (C i).2))
    · have hc11 : c = 11 := by omega
      subst hc11
      obtain ⟨c', C', hc'_ge, hc'_lt, hC'⟩ :=
        Cycles.proper_cycle_of_hamiltonian_edges (by omega) hcardL hC (by omega)
      exact hnotH (Spiders.spider_two_of_proper_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
        H L hL_card hS_indep hL_deg T hT D
        (Subtype.val ∘ C') (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC')
        (fun i => (C' i).2))
  · push Not at hex7
    have hno7 : ∀ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
        Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C → c ≤ 6 := fun c C hC => by
      by_contra h7; exact hex7 c C (by omega) hC
    obtain ⟨v, A, B, C₁, C₂, hvA, hvB, hdisj, _, _, _, hC₁, hC₂, hC₁0, hC₂0, hC₁img, hC₂img⟩ :=
      Kopylov.eleven_vertex_no_C7_structure hcardL heL_ge56 hno7
    -- Levantamos `v, A, B, C₁, C₂` desde `L` hacia `Fin (2 * (n / 2))`!
    let A' : Finset (Fin (2 * (n / 2))) := A.image Subtype.val
    let B' : Finset (Fin (2 * (n / 2))) := B.image Subtype.val
    have hvA' : v.1 ∉ A' := fun h => by
      obtain ⟨x, hxA, hxEq⟩ := Finset.mem_image.mp h
      exact hvA (Subtype.ext hxEq ▸ hxA)
    have hvB' : v.1 ∉ B' := fun h => by
      obtain ⟨x, hxB, hxEq⟩ := Finset.mem_image.mp h
      exact hvB (Subtype.ext hxEq ▸ hxB)
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, hyB, hxy⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hdisj hxA (Subtype.ext hxy ▸ hyB)
    have hC₁' : Cycles.IsSimpleCycle H 6 (Subtype.val ∘ C₁) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC₁
    have hC₂' : Cycles.IsSimpleCycle H 6 (Subtype.val ∘ C₂) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC₂
    have hC₁img' : Finset.univ.image (Subtype.val ∘ C₁) = insert v.1 A' := by
      rw [← Finset.image_image, hC₁img, Finset.image_insert]
    have hC₂img' : Finset.univ.image (Subtype.val ∘ C₂) = insert v.1 B' := by
      rw [← Finset.image_image, hC₂img, Finset.image_insert]
    exact hnotH (embed_spider_235_of_two_C6 T hT D v.1 A' B' hvA' hvB' hdisj'
      (Subtype.val ∘ C₁) (Subtype.val ∘ C₂) hC₁' hC₂'
      (congrArg Subtype.val hC₁0) (congrArg Subtype.val hC₂0) hC₁img' hC₂img')

/-- Resuelve `T(3, 3, 4)` para `m = 11, k = 11`:
    - Si `H[L]` tiene un ciclo `C` de longitud `≥ 7`: reducimos `c = 11 → 7..10` y `c = 10 → 7..9`
      (vía `Cycles.non_diagonal_cycle_of_even_edges`), y `spider_three_of_cycle` contradice Erdős–Sós (`2e ≤ 66`).
    - Si `H[L]` NO tiene ningún ciclo de longitud `≥ 7`: `Kopylov.eleven_vertex_no_C7_structure` + `embed_spider_334_of_two_C6`! -/
private lemma erdos_580_m11_spider_334 {n m : ℕ}
    (hk11 : n / 2 = 11) (hm11 : m = 11)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T 3 3 4) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, _, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  -- 1) Cota superior de Erdős–Sós sobre el núcleo `K` (`|K| = 8`): `2 * e(H[L]) ≤ 66`!
  obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  have h3leaves : 3 ≤ Kᶜ.card := by
    let leaf₁ := D.p₁ ⟨3, by omega⟩
    let leaf₂ := D.p₂ ⟨3, by omega⟩
    let leaf₃ := D.p₃ ⟨4, by omega⟩
    have h12 : leaf₁ ≠ leaf₂ := D.hdisj₁₂ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h13 : leaf₁ ≠ leaf₃ := D.hdisj₁₃ ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h23 : leaf₂ ≠ leaf₃ := D.hdisj₂₃ ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hsub : ({leaf₁, leaf₂, leaf₃} : Finset (Fin m)) ⊆ Kᶜ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_compl.mpr (fun hxK => ?_)
      have hdeg2 : 2 ≤ T.degree x := (Finset.mem_filter.mp hxK).2
      have hdeg1 : T.degree x = 1 := by
        rcases hx with rfl | rfl | rfl
        · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
            ⟨D.p₁ ⟨2, by omega⟩, (D.hp₁.2 ⟨2, by omega⟩).symm, D.leaf₁_unique_adj hT⟩
        · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
            ⟨D.p₂ ⟨2, by omega⟩, (D.hp₂.2 ⟨2, by omega⟩).symm, D.leaf₂_unique_adj hT⟩
        · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
            ⟨D.p₃ ⟨3, by omega⟩, (D.hp₃.2 ⟨3, by omega⟩).symm, D.leaf₃_unique_adj hT⟩
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hcard
    exact hcard
  have hK_le8 : K.card ≤ 8 := by
    have := Finset.card_compl_add_card K; rw [Fintype.card_fin] at this; omega
  have hK_ge2 : 2 ≤ K.card := by
    have h1 : D.p₁ ⟨1, by omega⟩ ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : D.p₁ ⟨0, by omega⟩ ≠ D.p₁ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
      have hsub : ({D.p₁ ⟨0, by omega⟩, D.p₁ ⟨2, by omega⟩} : Finset (Fin m)) ⊆ T.neighborFinset (D.p₁ ⟨1, by omega⟩) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨0, by omega⟩).symm
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨1, by omega⟩)
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
    have h2 : D.p₁ ⟨2, by omega⟩ ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : D.p₁ ⟨1, by omega⟩ ≠ D.p₁ ⟨3, by omega⟩ := fun h => by
        have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
      have hsub : ({D.p₁ ⟨1, by omega⟩, D.p₁ ⟨3, by omega⟩} : Finset (Fin m)) ⊆ T.neighborFinset (D.p₁ ⟨2, by omega⟩) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨1, by omega⟩).symm
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨2, by omega⟩)
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
    have hne : D.p₁ ⟨1, by omega⟩ ≠ D.p₁ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
    have hsub : ({D.p₁ ⟨1, by omega⟩, D.p₁ ⟨2, by omega⟩} : Finset (Fin m)) ⊆ K := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
  have hup := Bipartite.normalized_eL_upper_core hm_le_k H L hL_card hL_deg T hnotH
    K hK_ge2 (hK_tree (Finset.card_pos.mp (by omega))) parent hpar_in hleaves
  have heL_le66 : 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard ≤ 66 := by
    have h1 : (K.card - 2) * (n / 2) ≤ 6 * (n / 2) := Nat.mul_le_mul_right (n / 2) (by omega)
    have h2 : 6 * (n / 2) = 66 := by rw [hk11]
    omega
  -- 2) Pelado bipartito con `side (root) = true`, `R_B = {p₁ 3, p₂ 3}` (`p = 5`, `q' = 4`) → `2 * e(H[L]) ≥ 56`!
  obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
  let side : Fin m → Bool := if side0 (D.p₁ ⟨0, by omega⟩) = true then side0 else fun x => !(side0 x)
  have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
    dsimp only [side]; split_ifs
    · exact hbip0 u v huv
    · exact b_not_ne (hbip0 u v huv)
  have hside_val : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
      q ⟨0, by omega⟩ = D.p₁ ⟨0, by omega⟩ →
      ∀ i : Fin (r + 1), side (q i) = if Even i.1 then true else false := by
    intro r q hq hq0 i
    have hp := path_bipartition_parity side hbip q hq i
    have h0t : side (D.p₁ ⟨0, by omega⟩) = true := by
      dsimp only [side]; split_ifs with h
      · exact h
      · cases hx : side0 (D.p₁ ⟨0, by omega⟩) <;> simp_all
    rw [hq0, h0t] at hp
    by_cases he : Even i.1 <;> simp [he] at hp ⊢ <;> exact hp
  let leaf₁ := D.p₁ ⟨3, by omega⟩
  let leaf₂ := D.p₂ ⟨3, by omega⟩
  let R_B : Finset (Fin m) := {leaf₁, leaf₂}
  have h12 : leaf₁ ≠ leaf₂ := D.hdisj₁₂ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hRB_card : R_B.card = 2 := Finset.card_pair h12
  have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => by
    simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [hside_val 3 D.p₁ D.hp₁ rfl]; simp [show ¬ Even 3 by decide]
    · rw [hside_val 3 D.p₂ D.hp₂ D.hroot₁₂.symm]; simp [show ¬ Even 3 by decide]
  have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
    simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₁ ⟨2, by omega⟩, (D.hp₁.2 ⟨2, by omega⟩).symm, D.leaf₁_unique_adj hT⟩
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
        ⟨D.p₂ ⟨2, by omega⟩, (D.hp₂.2 ⟨2, by omega⟩).symm, D.leaf₂_unique_adj hT⟩
  have hp_ge5 : 5 ≤ (Finset.univ.filter (fun u => side u = true)).card := by
    let v1 := D.p₁ ⟨0, by omega⟩
    let v2 := D.p₁ ⟨2, by omega⟩
    let v3 := D.p₂ ⟨2, by omega⟩
    let v4 := D.p₃ ⟨2, by omega⟩
    let v5 := D.p₃ ⟨4, by omega⟩
    have hsub : ({v1, v2, v3, v4, v5} : Finset (Fin m)) ⊆ Finset.univ.filter (fun u => side u = true) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rw [hside_val 3 D.p₁ D.hp₁ rfl]; simp
      · rw [hside_val 3 D.p₁ D.hp₁ rfl]; simp [show Even 2 from ⟨1, rfl⟩]
      · rw [hside_val 3 D.p₂ D.hp₂ D.hroot₁₂.symm]; simp [show Even 2 from ⟨1, rfl⟩]
      · rw [hside_val 4 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 2 from ⟨1, rfl⟩]
      · rw [hside_val 4 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 4 from ⟨2, rfl⟩]
    have h12' : v1 ≠ v2 := fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
    have h13 : v1 ≠ v3 := fun h => by dsimp only [v1, v3] at h; rw [D.hroot₁₂] at h; have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
    have h14 : v1 ≠ v4 := fun h => by dsimp only [v1, v4] at h; rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have h15 : v1 ≠ v5 := fun h => by dsimp only [v1, v5] at h; rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have h23 : v2 ≠ v3 := D.hdisj₁₂ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h24 : v2 ≠ v4 := D.hdisj₁₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h25 : v2 ≠ v5 := D.hdisj₁₃ ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h34 : v3 ≠ v4 := D.hdisj₂₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h35 : v3 ≠ v5 := D.hdisj₂₃ ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h45 : v4 ≠ v5 := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12', h13, h14, h15]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
        Finset.card_insert_of_notMem (by simp [h34, h35]),
        Finset.card_pair h45] at hcard
    exact hcard
  have hq'_ge4 : 4 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
    let u1 := D.p₁ ⟨1, by omega⟩
    let u2 := D.p₂ ⟨1, by omega⟩
    let u3 := D.p₃ ⟨1, by omega⟩
    let u4 := D.p₃ ⟨3, by omega⟩
    have h12' : u1 ≠ u2 := D.hdisj₁₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h13 : u1 ≠ u3 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h14 : u1 ≠ u4 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h23 : u2 ≠ u3 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h24 : u2 ≠ u4 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h34 : u3 ≠ u4 := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    have hsub : ({u1, u2, u3, u4} : Finset (Fin m)) ⊆ (Finset.univ.filter (fun u => side u = false)) \ R_B := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hside_val 3 D.p₁ D.hp₁ rfl]; simp⟩, ?_⟩
        simp only [R_B, leaf₁, leaf₂, u1, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega,
               D.hdisj₁₂ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hside_val 3 D.p₂ D.hp₂ D.hroot₁₂.symm]; simp⟩, ?_⟩
        simp only [R_B, leaf₁, leaf₂, u2, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => D.hdisj₁₂ ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hside_val 4 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp⟩, ?_⟩
        simp only [R_B, leaf₁, leaf₂, u3, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => D.hdisj₁₃ ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => D.hdisj₂₃ ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm⟩
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hside_val 4 D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show ¬ Even 3 by decide]⟩, ?_⟩
        simp only [R_B, leaf₁, leaf₂, u4, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => D.hdisj₁₃ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
               fun h => D.hdisj₂₃ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12', h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_pair h34] at hcard
    exact hcard
  have hpeel := Bipartite.normalized_bipartite_peeling_lower hm_le_k H L hL_card hL_deg
    T hT hnotH side hbip R_B hRB_side hRB_leaf (by omega) (by omega)
  dsimp only at hpeel
  have hprod12 : 12 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
      (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) := by
    have := Nat.mul_le_mul (by omega : 4 ≤ (Finset.univ.filter (fun u => side u = true)).card - 1)
      (by omega : 3 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)
    omega
  have h44 : (n / 2) * (n / 2 - m + R_B.card + 2) = 44 := by rw [hRB_card, hk11, hm11]
  have heL_ge56 : 56 ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
  have hcardL : Fintype.card (L : Set (Fin (2 * (n / 2)))) = 11 := by simp [hL_card, hk11]
  have hhand := Bipartite.normalized_handshake H L hL_card hL_deg
  -- Helper: todo ciclo en `H[L]` de longitud `7 ≤ c ≤ 9` contradice `2 * e(H[L]) ≤ 66`!
  have contra_of_7_to_9 : ∀ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
      7 ≤ c → c ≤ 9 → Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C → False := by
    intro c C hc7 hc9 hC
    have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
      H L hL_card hL_deg T hT D hnotH
      (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
      (fun i => (C i).2)
    have h44' : (n / 2) * max (c / 2) (n / 2 - c) ≤ 44 := by
      rw [hk11]
      have hmax4 : max (c / 2) (11 - c) ≤ 4 := by rw [max_le_iff]; omega
      exact le_trans (Nat.mul_le_mul_left 11 hmax4) (by decide)
    have h121 : (n / 2) * (n / 2) = 121 := by rw [hk11]
    omega
  -- Helper: todo ciclo en `H[L]` de longitud `10` da `2 * e(H[L]) = 66`, luego `e(H[S₁₀]) ≥ 23 > 15`
  -- y `non_diagonal_cycle_of_even_edges` produce un ciclo de longitud `7..9`!
  have contra_of_10 : ∀ (C : Fin 10 → (L : Set (Fin (2 * (n / 2))))),
      Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) 10 C → False := by
    intro C hC
    have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
      H L hL_card hL_deg T hT D hnotH
      (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
      (fun i => (C i).2)
    have h55 : (n / 2) * max (10 / 2) (n / 2 - 10) = 55 := by rw [hk11]; decide
    have h121 : (n / 2) * (n / 2) = 121 := by rw [hk11]
    have heL_ge66 : 66 ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
    -- Subconjunto `S₁₀ = im(Subtype.val ∘ C) ⊆ L` de 10 vértices en `Fin (2 * (n / 2))`:
    let S₁₀ : Finset (Fin (2 * (n / 2))) := Finset.univ.image (Subtype.val ∘ C)
    have hS10_sub : S₁₀ ⊆ L := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (C i).2
    have hS10_card : S₁₀.card = 10 := by
      rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp hC.2.1), Finset.card_fin]
    have hdiff_card : (L \ S₁₀).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hS10_sub; rw [hL_card, hS10_card] at this; omega
    obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hu₀_inL : u₀ ∈ L := (Finset.mem_sdiff.mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)).1
    have hS10_er : S₁₀ = L.erase u₀ := by
      ext x; simp only [Finset.mem_erase]
      constructor
      · intro hxS
        refine ⟨fun h => ?_, hS10_sub hxS⟩
        have : u₀ ∈ L \ S₁₀ := hu₀_eq ▸ Finset.mem_singleton_self u₀
        exact (Finset.mem_sdiff.mp this).2 (h ▸ hxS)
      · rintro ⟨hxne, hxL⟩
        by_contra hxnot
        have : x ∈ L \ S₁₀ := Finset.mem_sdiff.mpr ⟨hxL, hxnot⟩
        rw [hu₀_eq, Finset.mem_singleton] at this
        exact hxne this
    have her := Kopylov.inducedDoubleEdges_erase H L hu₀_inL
    rw [← hS10_er] at her
    have hL_ed : Kopylov.inducedDoubleEdges H L = 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard :=
      Bipartite.sum_internal_deg_eq_twice_edges H L
    have hS10_ed : Kopylov.inducedDoubleEdges H S₁₀ = 2 * (H.induce (S₁₀ : Set (Fin (2 * (n / 2))))).edgeSet.ncard :=
      Bipartite.sum_internal_deg_eq_twice_edges H S₁₀
    have hu₀_deg_le10 : (H.neighborFinset u₀ ∩ L).card ≤ 10 := by
      have hsub : H.neighborFinset u₀ ∩ L ⊆ L.erase u₀ := fun w hw =>
        Finset.mem_erase.mpr ⟨((mem_neighborFinset H u₀ w).mp (Finset.mem_inter.mp hw).1).ne.symm,
          (Finset.mem_inter.mp hw).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu₀_inL, hL_card] at hle
      omega
    have hS10_ge23 : 10 + 10 / 2 < (H.induce (S₁₀ : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
    have hS10_fcard : Fintype.card (S₁₀ : Set (Fin (2 * (n / 2)))) = 10 := by simp [hS10_card]
    let C10 : Fin 10 → (S₁₀ : Set (Fin (2 * (n / 2)))) :=
      fun i => ⟨(C i).1, Finset.mem_image_of_mem (Subtype.val ∘ C) (Finset.mem_univ i)⟩
    have hC10 : Cycles.IsSimpleCycle (H.induce (S₁₀ : Set (Fin (2 * (n / 2))))) 10 C10 :=
      ⟨hC.1, fun a b hab => by have hval := congrArg Subtype.val hab; exact hC.2.1 (Subtype.ext hval), hC.2.2⟩
    obtain ⟨c', C', hc'_ge, hc'_lt, hC'⟩ :=
      Cycles.non_diagonal_cycle_of_even_edges (by omega) rfl hS10_fcard hC10 hS10_ge23
    let C'L : Fin c' → (L : Set (Fin (2 * (n / 2)))) := fun i => ⟨(C' i).1, hS10_sub (C' i).2⟩
    have hC'L : Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c' C'L :=
      ⟨hC'.1, fun a b hab => by have hval := congrArg Subtype.val hab; exact hC'.2.1 (Subtype.ext hval), hC'.2.2⟩
    exact contra_of_7_to_9 c' C'L (by omega) (by omega) hC'L
  -- 3) Bifurcación por existencia de un ciclo de longitud `≥ 7` en `H[L]`!
  by_cases hex7 : ∃ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
      7 ≤ c ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C
  · obtain ⟨c, C, hc7, hC⟩ := hex7
    have hc_le : c ≤ 11 := by
      have := Fintype.card_le_of_injective C hC.2.1; rw [Fintype.card_fin, hcardL] at this; exact this
    by_cases hc9 : c ≤ 9
    · exact contra_of_7_to_9 c C hc7 hc9 hC
    · by_cases hc10 : c = 10
      · subst hc10; exact contra_of_10 C hC
      · have hc11 : c = 11 := by omega
        subst hc11
        obtain ⟨c', C', hc'_ge, hc'_lt, hC'⟩ :=
          Cycles.proper_cycle_of_hamiltonian_edges (by omega) hcardL hC (by omega)
        by_cases hc'9 : c' ≤ 9
        · exact contra_of_7_to_9 c' C' (by omega) hc'9 hC'
        · have hc'10 : c' = 10 := by omega
          subst hc'10; exact contra_of_10 C' hC'
  · push Not at hex7
    have hno7 : ∀ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
        Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C → c ≤ 6 := fun c C hC => by
      by_contra h7; exact hex7 c C (by omega) hC
    obtain ⟨v, A, B, C₁, C₂, hvA, hvB, hdisj, hA5, hB5, hno_cross, hC₁, hC₂, hC₁0, hC₂0, hC₁img, hC₂img⟩ :=
      Kopylov.eleven_vertex_no_C7_structure hcardL heL_ge56 hno7
    let A' : Finset (Fin (2 * (n / 2))) := A.image Subtype.val
    let B' : Finset (Fin (2 * (n / 2))) := B.image Subtype.val
    have hvA' : v.1 ∉ A' := fun h => by
      obtain ⟨x, hxA, hxEq⟩ := Finset.mem_image.mp h
      exact hvA (Subtype.ext hxEq ▸ hxA)
    have hvB' : v.1 ∉ B' := fun h => by
      obtain ⟨x, hxB, hxEq⟩ := Finset.mem_image.mp h
      exact hvB (Subtype.ext hxEq ▸ hxB)
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, hyB, hxy⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hdisj hxA (Subtype.ext hxy ▸ hyB)
    have hAL : A' ⊆ L := fun z hz => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact x.2
    have hBL : B' ⊆ L := fun z hz => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact x.2
    have hA5' : A'.card = 5 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hA5]
    have hB5' : B'.card = 5 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hB5]
    have hno_cross' : ∀ a ∈ A', ∀ b ∈ B', ¬ H.Adj a b := fun a ha b hb hadj => by
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hb
      exact hno_cross x hxA y hyB hadj
    have hC₁' : Cycles.IsSimpleCycle H 6 (Subtype.val ∘ C₁) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC₁
    have hC₂' : Cycles.IsSimpleCycle H 6 (Subtype.val ∘ C₂) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC₂
    have hC₁img' : Finset.univ.image (Subtype.val ∘ C₁) = insert v.1 A' := by
      rw [← Finset.image_image, hC₁img, Finset.image_insert]
    have hC₂img' : Finset.univ.image (Subtype.val ∘ C₂) = insert v.1 B' := by
      rw [← Finset.image_image, hC₂img, Finset.image_insert]
    exact hnotH (embed_spider_334_of_two_C6 hk11 H L hL_card hL_deg T hT D
      v.1 A' B' v.2 hAL hBL hvA' hvB' hdisj' hA5' hB5' hno_cross'
      (Subtype.val ∘ C₁) (Subtype.val ∘ C₂) hC₁' hC₂'
      (congrArg Subtype.val hC₁0) (congrArg Subtype.val hC₂0) hC₁img' hC₂img')

/-! ### Parte 4: Teorema principal `erdos_580_le_23` y puente `FormalConjectures` -/

/-- **Teorema principal (`erdos_580_le_23`, 100 % kernel, 0 SAT, 0 `native_decide`):**
    **Erdős Problem #580 (conjetura de Loebl–Komlós–Sós) es verdadera incondicionalmente para todo
    `n ≤ 23` y todo árbol `T` de orden `m ≤ n / 2`** (los 436 tipos de árboles hasta 11 vértices),
    verificada únicamente por el kernel de Lean usando exclusivamente los 3 axiomas estándar
    `[propext, Classical.choice, Quot.sound]`. -/
theorem erdos_580_le_23 :
    ∀ (n : ℕ), n ≤ 23 →
    ∀ (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  by_cases hn21 : n ≤ 21
  · exact Spiders.erdos_580_le_21 n hn21 G hG m hm T hT
  -- Ahora `n ∈ {22, 23}`, luego `n / 2 = 11` y `m ≤ 11`.
  have hk11 : n / 2 = 11 := by omega
  have hm11 : m ≤ 11 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  by_cases hm9 : m ≤ 9
  · by_cases hm2 : m ≤ 2
    · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT
        ((Finset.card_le_univ _).trans (by simp; omega))
    · set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
      have hleaf_eq : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = m - K.card := by
        have hdisj : Disjoint K (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : K ∪ Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = Finset.univ := by
          ext x; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at this; omega
      by_cases hr2 : m - K.card ≤ 2
      · obtain ⟨p, hp_inj, hp_adj⟩ := Infinite.tree_two_leaves_is_path (by omega) T hT (by omega)
        exact Paths.erdos_580_all_paths G hG hm T hT p hp_inj hp_adj
      · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT (by change K.card ≤ 6; omega)
  · -- Ahora `m ∈ {10, 11}`!
    have hm_range : m = 10 ∨ m = 11 := by omega
    set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
    have hleaf_eq : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = m - K.card := by
      have hdisj : Disjoint K (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : K ∪ Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = Finset.univ := by
        ext x; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this; omega
    by_cases hr2 : m - K.card ≤ 2
    · obtain ⟨p, hp_inj, hp_adj⟩ := Infinite.tree_two_leaves_is_path (by omega) T hT (by omega)
      exact Paths.erdos_580_all_paths G hG hm T hT p hp_inj hp_adj
    · by_cases hf6 : K.card ≤ 6
      · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT hf6
      · by_cases hf7 : K.card = 7
        · exact erdos_580_k11_seven_internal hk11 hm_range G hG hm T hT hf7
        · -- Único resto: `m = 11`, `K.card = 8`, exactamente `3` hojas → araña `T(a, b, d)` con `a + b + d = 10`!
          have hm_eq11 : m = 11 := by omega
          have hr3 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = 3 := by omega
          obtain ⟨a, b, d, ha1, hab, hbd, ⟨D⟩⟩ := Spiders.tree_three_leaves_is_spider (by omega) T hT hr3
          have hsum10 : a + b + d = 10 := by have := D.hm; omega
          by_cases ha_eq1 : a = 1
          · subst ha_eq1
            obtain ⟨p, idx, hp, hstar⟩ := Spiders.spider_one_is_path_plus_star T hT D
            exact Paths.erdos_580_path_plus_star G hG hm T hT p hp idx hstar
          · by_cases ha_eq2 : a = 2
            · subst ha_eq2
              by_cases hb3 : b = 3
              · have hd5 : d = 5 := by omega
                subst hb3; subst hd5
                exact erdos_580_m11_spider_235 hk11 hm_eq11 G hG hm T hT D
              · have hbd_even : (b = 2 ∧ d = 6) ∨ (b = 4 ∧ d = 4) := by omega
                exact erdos_580_m11_spider_2_even hk11 hm_eq11 hbd_even G hG hm T hT D
            · have ha3 : a = 3 := by omega
              have hb3 : b = 3 := by omega
              have hd4 : d = 4 := by omega
              subst ha3; subst hb3; subst hd4
              exact erdos_580_m11_spider_334 hk11 hm_eq11 G hG hm T hT D

/-- **Puente directo con `FormalConjectures/ErdosProblems/580.lean` (PR #7133):**
    Erdős #580 incondicional para todo `n ≤ 23` (100 % kernel, solo los 3 axiomas estándar). -/
theorem erdos_580_fc_le_23 :
    ∀ (n : ℕ), n ≤ 23 → ∀ (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact erdos_580_le_23 n hn G (Infinite.fc_hyp_to_numHighDegree G hG) m hmq T hT

end Erdos580.Order23
