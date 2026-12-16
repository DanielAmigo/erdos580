import Erdos580.ErdosGallaiCycles

/-!
# Teorema de Kopylov (1977) para `c = 6` y estructura exacta en 11 vértices sin `C_{≥ 7}`

En este módulo formalizamos:

1. **`IsTwoConnected`**: grafos 2-conexos (`|V| ≥ 3` y `G - v` conexo para todo `v`).
2. **`path_cycle_of_overlap`**: en cualquier grafo, si los vecindarios de los extremos de un camino
   simple `P` se solapan (`j_min < i_max`), `G[V(P)]` contiene un ciclo de longitud
   `≥ min(m + 1, |A| + |B|)`.
3. **`kopylov_path_cycle_7`**: lema de Kopylov para `k = 7` en grafos 2-conexos: si `P` tiene
   longitud `≥ 6` y sus extremos tienen `≥ 4` y `≥ 3` vecinos sobre `P`, entonces `G` tiene un
   ciclo simple de longitud `≥ 7`.
4. **`alpha_disintegration`**: `α`-desintegración general en cualquier grafo finito.
5. **`kopylov_2connected_no_C7`**: **Teorema de Kopylov (1977) para circunferencia `≤ 6` (todo `N ≥ 7`)**:
   todo grafo 2-conexo en `N ≥ 7` vértices sin ciclos de longitud `≥ 7` tiene a lo sumo `3 * N - 6`
   aristas (en particular `≤ 27` para `N = 11`, `≤ 24` para `N = 10`, `≤ 15` para `N = 7`).
6. **`dirac_6_hamiltonian`**: todo grafo en `6` vértices con `≥ 13` aristas (`K_6` menos `≤ 2`
   aristas) contiene un ciclo hamiltoniano `C_6`.
7. **`eleven_vertex_no_C7_structure`**: teorema estructural exacto: todo grafo en `11` vértices con
   `≥ 28` aristas y sin ciclos de longitud `≥ 7` posee un vértice de corte `v` y dos conjuntos
   disjuntos `A, B` de tamaño `5` sin aristas entre sí tales que `G[A ∪ {v}]` y `G[B ∪ {v}]`
   contienen sendos ciclos `C_6` empezando en `v`.
-/

open SimpleGraph
open scoped Classical

namespace Erdos580.Kopylov

/-! ### Parte 1: Definiciones base y utilidades de listas / ciclos -/

/-- Un grafo en un tipo finito `V` es 2-conexo si `|V| ≥ 3` y al borrar cualquier vértice `v`
    el subgrafo inducido sigue siendo conexo. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {x : V | x ≠ v}).Connected

/-- Un camino simple de longitud `m` (`m + 1` vértices) en cualquier tipo `V`. -/
def IsSPath {V : Type*} (G : SimpleGraph V) (m : ℕ) (P : Fin (m + 1) → V) : Prop :=
  Function.Injective P ∧ ∀ i : Fin m, G.Adj (P i.castSucc) (P i.succ)

/-- Invierte un camino simple. -/
lemma isSPath_reverse {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (hP : IsSPath G m P) : IsSPath G m (fun i => P ⟨m - i.1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy; have := congrArg Fin.val (hP.1 hxy); dsimp at this; exact Fin.ext (by omega)
  · intro i
    have := (hP.2 ⟨m - 1 - i.1, by omega⟩).symm
    convert this using 2 <;> (ext; simp; try omega)

lemma walk_support_getElem_zero {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by simp [Walk.length_support]) = u := by
  cases w <;> rfl

lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (hne : u ≠ v) :
    1 ≤ w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

/-- Convierte una lista sin duplicados de longitud `≥ 3` con aristas consecutivas y arista de cierre
    en un ciclo simple `Cycles.IsSimpleCycle`. -/
lemma isSimpleCycle_of_list {V : Type*} {G : SimpleGraph V} (L : List V)
    (h3 : 3 ≤ L.length) (hnd : L.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hclose : G.Adj L[L.length - 1] L[0]) :
    Cycles.IsSimpleCycle G L.length (fun i => L[i.1]) := by
  refine ⟨h3, ?_, ?_⟩
  · intro x y hxy
    have := (List.Nodup.getElem_inj_iff hnd).mp hxy
    exact Fin.ext this
  · intro i
    by_cases hi : i.1 + 1 < L.length
    · have hm : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt hi
      have := hadj i.1 hi
      convert this using 2
    · have hieq : i.1 = L.length - 1 := by omega
      have hm : (i.1 + 1) % L.length = 0 := by
        have : i.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self]
      have h1 : L[i.1] = L[L.length - 1] := by congr 1
      have h2 : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0] := by congr 1
      dsimp only
      rw [h1, h2]; exact hclose

/-- Una lista simple de adyacencia (`L.Nodup` y aristas consecutivas). -/
def IsSimpleList {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

/-- Concatenación de dos listas simples disjuntas con arista entre el último de `L₁` y el primero de `L₂`. -/
lemma isSimpleList_append {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List V)
    (h1 : IsSimpleList G L₁) (h2 : IsSimpleList G L₂)
    (hdisj : ∀ x ∈ L₁, x ∉ L₂)
    (hlink : ∀ (h1ne : 0 < L₁.length) (h2ne : 0 < L₂.length), G.Adj L₁[L₁.length - 1] L₂[0]) :
    IsSimpleList G (L₁ ++ L₂) := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩, ?_⟩
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1.2 i hlt
  · by_cases heq : i + 1 = L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h1ne : 0 < L₁.length := by omega
      have h2ne : 0 < L₂.length := by omega
      have := hlink h1ne h2ne
      convert this using 2 <;> omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have := h2.2 (i - L₁.length) (by omega)
      convert this using 2; omega

/-- Subcamino creciente `[P a, P (a + 1), ..., P b]` (para `a ≤ b ≤ m`). -/
def subPathFwd {V : Type*} {m : ℕ} (P : Fin (m + 1) → V) (a b : ℕ) (_hb : b ≤ m) : List V :=
  (List.range (b + 1 - a)).map (fun t => P ⟨min (a + t) m, by omega⟩)

/-- Subcamino decreciente `[P b, P (b - 1), ..., P a]` (para `a ≤ b ≤ m`). -/
def subPathBwd {V : Type*} {m : ℕ} (P : Fin (m + 1) → V) (a b : ℕ) (hb : b ≤ m) : List V :=
  (List.range (b + 1 - a)).map (fun t => P ⟨b - t, by omega⟩)

lemma subPathFwd_length {V : Type*} {m : ℕ} (P : Fin (m + 1) → V) (a b : ℕ) (hb : b ≤ m) :
    (subPathFwd P a b hb).length = b + 1 - a := by simp [subPathFwd]

lemma subPathBwd_length {V : Type*} {m : ℕ} (P : Fin (m + 1) → V) (a b : ℕ) (hb : b ≤ m) :
    (subPathBwd P a b hb).length = b + 1 - a := by simp [subPathBwd]

lemma subPathFwd_getElem {V : Type*} {m : ℕ} (P : Fin (m + 1) → V) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m)
    (i : ℕ) (hi : i < (subPathFwd P a b hb).length) :
    (subPathFwd P a b hb)[i] = P ⟨a + i, by rw [subPathFwd_length] at hi; omega⟩ := by
  rw [subPathFwd_length] at hi
  simp only [subPathFwd, List.getElem_map, List.getElem_range]
  congr 1; exact Fin.ext (by dsimp; omega)

lemma subPathBwd_getElem {V : Type*} {m : ℕ} (P : Fin (m + 1) → V) (a b : ℕ) (hb : b ≤ m)
    (i : ℕ) (hi : i < (subPathBwd P a b hb).length) :
    (subPathBwd P a b hb)[i] = P ⟨b - i, by omega⟩ := by
  simp only [subPathBwd, List.getElem_map, List.getElem_range]

lemma mem_subPathFwd_iff {V : Type*} {m : ℕ} {P : Fin (m + 1) → V} (_hP : Function.Injective P)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) (x : V) :
    x ∈ subPathFwd P a b hb ↔ ∃ k : Fin (m + 1), a ≤ k.1 ∧ k.1 ≤ b ∧ P k = x := by
  simp only [subPathFwd, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨a + t, by omega⟩, by dsimp; omega, by dsimp; omega, congrArg P (Fin.ext (by dsimp; omega))⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k.1 - a, by omega, congrArg P (Fin.ext (by dsimp; omega))⟩

lemma mem_subPathBwd_iff {V : Type*} {m : ℕ} {P : Fin (m + 1) → V} (_hP : Function.Injective P)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) (x : V) :
    x ∈ subPathBwd P a b hb ↔ ∃ k : Fin (m + 1), a ≤ k.1 ∧ k.1 ≤ b ∧ P k = x := by
  simp only [subPathBwd, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨b - t, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨b - k.1, by omega, congrArg P (Fin.ext (by dsimp; omega))⟩

lemma isSimpleList_subPathFwd {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (hP : IsSPath G m P) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    IsSimpleList G (subPathFwd P a b hb) := by
  refine ⟨?_, ?_⟩
  · rw [subPathFwd, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_range] at ht₁ ht₂
    have hv := congrArg Fin.val (hP.1 heq); dsimp at hv; omega
  · intro i hi
    rw [subPathFwd_getElem P a b hab hb i (by omega), subPathFwd_getElem P a b hab hb (i + 1) hi]
    rw [subPathFwd_length] at hi
    have := hP.2 ⟨a + i, by omega⟩
    convert this using 2 <;> (ext; simp; try omega)

lemma isSimpleList_subPathBwd {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (hP : IsSPath G m P) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    IsSimpleList G (subPathBwd P a b hb) := by
  refine ⟨?_, ?_⟩
  · rw [subPathBwd, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_range] at ht₁ ht₂
    have hv := congrArg Fin.val (hP.1 heq); dsimp at hv; omega
  · intro i hi
    rw [subPathBwd_getElem P a b hb i (by omega), subPathBwd_getElem P a b hb (i + 1) hi]
    rw [subPathBwd_length] at hi
    have := (hP.2 ⟨b - i - 1, by omega⟩).symm
    convert this using 2 <;> (ext; simp; try omega)

/-! ### Parte 2: Lema de solapamiento (sin 2-conexidad) y puente evitando un vértice de corte -/

/-- **Lema de solapamiento (`path_cycle_of_overlap`, válido en cualquier grafo):**
    Si `P : Fin (m + 1) → V` es un camino simple (`m ≥ 2`), `A = {i ∈ {1..m} | P 0 ~ P i}`,
    `B = {j ∈ {0..m-1} | P m ~ P j}`, y existe un par cruzado `(j, i)` con `j ∈ B, i ∈ A, j < i`,
    entonces `G` contiene un ciclo simple de longitud `≥ min (m + 1) (|A| + |B|)`. -/
lemma path_cycle_of_overlap {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    (A B : Finset ℕ)
    (hA_sub : ∀ i ∈ A, 1 ≤ i ∧ ∃ hi : i ≤ m, G.Adj (P ⟨0, by omega⟩) (P ⟨i, by omega⟩))
    (hB_sub : ∀ j ∈ B, ∃ hj : j < m, G.Adj (P ⟨m, by omega⟩) (P ⟨j, by omega⟩))
    (hcross : ∃ j ∈ B, ∃ i ∈ A, j < i) :
    ∃ (c : ℕ) (C : Fin c → V), min (m + 1) (A.card + B.card) ≤ c ∧ Cycles.IsSimpleCycle G c C := by
  -- Minimizar la brecha `g = i - j > 0` sobre todos los pares cruzados `(j, i) ∈ B × A`.
  let gaps : Finset ℕ := (Finset.range (m + 1)).filter (fun g =>
    1 ≤ g ∧ ∃ j ∈ B, ∃ i ∈ A, j < i ∧ i - j = g)
  have hgaps_ne : gaps.Nonempty := by
    obtain ⟨j, hj, i, hi, hji⟩ := hcross
    obtain ⟨_, hi_le, _⟩ := hA_sub i hi
    exact ⟨i - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, j, hj, i, hi, hji, rfl⟩⟩⟩
  obtain ⟨g, hg_mem, hg_min⟩ := Finset.exists_min_image gaps id hgaps_ne
  obtain ⟨hg1, j₀, hj₀B, i₀, hi₀A, hj₀i₀, hgap_eq⟩ := (Finset.mem_filter.mp hg_mem).2
  obtain ⟨hi₀_1, hi₀_le, hi₀_adj⟩ := hA_sub i₀ hi₀A
  obtain ⟨hj₀_lt, hj₀_adj⟩ := hB_sub j₀ hj₀B
  -- Construimos el ciclo `C_{j₀, i₀} = [P 0, ..., P j₀] ++ [P m, ..., P i₀]` de longitud `m + 2 - g`!
  let L₁ : List V := subPathFwd P 0 j₀ (by omega)
  let L₂ : List V := subPathBwd P i₀ m (le_refl m)
  let L : List V := L₁ ++ L₂
  have hL_len : L.length = m + 2 - g := by
    simp only [L, List.length_append, L₁, L₂, subPathFwd_length, subPathBwd_length]; omega
  have hL_disj : ∀ x ∈ L₁, x ∉ L₂ := by
    intro x hx1 hx2
    obtain ⟨k₁, _, hk₁, rfl⟩ := (mem_subPathFwd_iff hP.1 0 j₀ (by omega) (by omega) x).mp hx1
    obtain ⟨k₂, hk₂, _, heq⟩ := (mem_subPathBwd_iff hP.1 i₀ m (by omega) (le_refl m) (P k₁)).mp hx2
    have := congrArg Fin.val (hP.1 heq); omega
  have hL_simple : IsSimpleList G L := by
    refine isSimpleList_append L₁ L₂
      (isSimpleList_subPathFwd hP 0 j₀ (by omega) (by omega))
      (isSimpleList_subPathBwd hP i₀ m (by omega) (le_refl m)) hL_disj ?_
    intro _ _
    have h1 : L₁[L₁.length - 1]'(by simp [L₁, subPathFwd_length]) = P ⟨j₀, by omega⟩ := by
      rw [subPathFwd_getElem P 0 j₀ (by omega) (by omega)]
      congr 1; exact Fin.ext (by simp [L₁, subPathFwd_length])
    have h2 : L₂[0]'(by simp [L₂, subPathBwd_length]; omega) = P ⟨m, by omega⟩ := by
      rw [subPathBwd_getElem P i₀ m (le_refl m)]; simp only [Nat.sub_zero]
    rw [h1, h2]; exact hj₀_adj.symm
  have hL_close : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
    have h1 : L[L.length - 1]'(by omega) = P ⟨i₀, by omega⟩ := by
      dsimp only [L]
      rw [List.getElem_append_right (by simp [L₁, L₂, subPathFwd_length, subPathBwd_length]; omega)]
      rw [subPathBwd_getElem P i₀ m (le_refl m)]
      congr 1; exact Fin.ext (by simp [L₁, L₂, subPathFwd_length, subPathBwd_length]; omega)
    have h2 : L[0]'(by omega) = P ⟨0, by omega⟩ := by
      dsimp only [L]
      rw [List.getElem_append_left (by simp [L₁, subPathFwd_length])]
      rw [subPathFwd_getElem P 0 j₀ (by omega) (by omega)]
    rw [h1, h2]; exact hi₀_adj.symm
  -- Tratamos primero el caso `P 0 ~ P m` (`[P 0, ..., P m]` es un ciclo `C_{m+1}`):
  by_cases h0m : G.Adj (P ⟨0, by omega⟩) (P ⟨m, by omega⟩)
  · let Lfull : List V := subPathFwd P 0 m (by omega)
    have hfull_len : Lfull.length = m + 1 := by simp [Lfull, subPathFwd_length]
    have hfull_s := isSimpleList_subPathFwd hP 0 m (by omega) (le_refl m)
    have hfull_c : G.Adj (Lfull[Lfull.length - 1]'(by omega)) (Lfull[0]'(by omega)) := by
      dsimp only [Lfull]
      rw [subPathFwd_getElem P 0 m (by omega) (le_refl m) _ (by rw [subPathFwd_length]; omega),
          subPathFwd_getElem P 0 m (by omega) (le_refl m) 0 (by rw [subPathFwd_length]; omega)]
      have h1 : (⟨0 + ((subPathFwd P 0 m (le_refl m)).length - 1), by rw [subPathFwd_length]; omega⟩ : Fin (m + 1)) =
          ⟨m, by omega⟩ := Fin.ext (by simp [subPathFwd_length])
      have h2 : (⟨0 + 0, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [h1, h2]; exact h0m.symm
    exact ⟨Lfull.length, _, by omega, isSimpleCycle_of_list Lfull (by omega) hfull_s.1 hfull_s.2 hfull_c⟩
  · have hg_lt_m : g < m := by
      by_contra hge
      have hgm : g = m := by omega
      have hj0 : j₀ = 0 := by omega
      have him : i₀ = m := by omega
      have : G.Adj (P ⟨0, by omega⟩) (P ⟨m, by omega⟩) := by
        convert hi₀_adj using 2; ext; dsimp; omega
      exact h0m this
    have hL_ge3' : 3 ≤ L.length := by omega
    have hcyc := isSimpleCycle_of_list L hL_ge3' hL_simple.1 hL_simple.2 hL_close
    -- Probamos `min (m + 1) (A.card + B.card) ≤ m + 2 - g`:
    -- Si `g = 1`, `m + 2 - 1 = m + 1`.
    -- Si `g ≥ 2`, `A`, `B' = B + 1` y `M = Ico (j₀ + 2) i₀` son disjuntos dentro de `Ico 1 (m + 1)`!
    refine ⟨L.length, _, ?_, hcyc⟩
    rw [hL_len]
    by_cases hg1' : g = 1
    · omega
    · let B' : Finset ℕ := B.image (fun j => j + 1)
      let M : Finset ℕ := Finset.Ico (j₀ + 2) i₀
      have hB'_card : B'.card = B.card := Finset.card_image_of_injective _ (fun a b h => by omega)
      have hM_card : M.card = g - 2 := by simp only [M, Nat.card_Ico]; omega
      have hAB' : Disjoint A B' := by
        rw [Finset.disjoint_left]; intro x hxA hxB'
        obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hxB'
        have h1mem : 1 ∈ gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨le_refl 1, j, hjB, j + 1, hxA, by omega, by omega⟩⟩
        have := hg_min 1 h1mem; simp at this; omega
      have hAM : Disjoint A M := by
        rw [Finset.disjoint_left]; intro x hxA hxM
        have ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hxM
        have hmem : x - j₀ ∈ gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨by omega, j₀, hj₀B, x, hxA, by omega, rfl⟩⟩
        have := hg_min (x - j₀) hmem; simp at this; omega
      have hB'M : Disjoint B' M := by
        rw [Finset.disjoint_left]; intro x hxB' hxM
        obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hxB'
        have ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hxM
        have hmem : i₀ - j ∈ gaps := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨by omega, j, hjB, i₀, hi₀A, by omega, rfl⟩⟩
        have := hg_min (i₀ - j) hmem; simp at this; omega
      have hsub : A ∪ (B' ∪ M) ⊆ Finset.Ico 1 (m + 1) := by
        intro x hx; rw [Finset.mem_Ico]
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨_, _, _⟩ := hA_sub x h; omega
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp h
            obtain ⟨_, _⟩ := hB_sub j hjB; omega
          · have := Finset.mem_Ico.mp h; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB', hAM⟩),
          Finset.card_union_of_disjoint hB'M, hB'_card, hM_card, Nat.card_Ico] at hcard
      omega

/-- **Lema de desvío en el prefijo (`prefix_detour_path`):**
    Dado `P : Fin (m + 1) → V` camino simple, `A ⊆ {1..m}` de vecinos de `P 0` con máximo `i_max ∈ A`,
    y cualquier `a < i_max`, existe una lista simple `R` dentro de `{P 0, ..., P i_max}` que empieza
    en `P i_max`, termina en `P a` y tiene longitud `≥ |A| + 1`. -/
lemma prefix_detour_path {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (hP : IsSPath G m P) (A : Finset ℕ)
    (hA_sub : ∀ i ∈ A, 1 ≤ i ∧ ∃ hi : i ≤ m, G.Adj (P ⟨0, by omega⟩) (P ⟨i, by omega⟩))
    (i_max : ℕ) (him_mem : i_max ∈ A) (him_max : ∀ i ∈ A, i ≤ i_max)
    (a : ℕ) (ha : a < i_max) :
    ∃ R : List V, IsSimpleList G R ∧
      (∀ x ∈ R, ∃ k : Fin (m + 1), k.1 ≤ i_max ∧ P k = x) ∧
      A.card + 1 ≤ R.length ∧
      (∀ hne : 0 < R.length, R[0] = P ⟨i_max, by obtain ⟨_, h, _⟩ := hA_sub i_max him_mem; omega⟩ ∧
        R[R.length - 1] = P ⟨a, by obtain ⟨_, h, _⟩ := hA_sub i_max him_mem; omega⟩) := by
  obtain ⟨_, him_le, _⟩ := hA_sub i_max him_mem
  by_cases ha0 : a = 0
  · subst ha0
    let R : List V := subPathBwd P 0 i_max him_le
    refine ⟨R, isSimpleList_subPathBwd hP 0 i_max (by omega) him_le, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, _, hk, rfl⟩ := (mem_subPathBwd_iff hP.1 0 i_max (by omega) him_le x).mp hx
      exact ⟨k, hk, rfl⟩
    · have hA_le : A.card ≤ i_max := by
        have hsub : A ⊆ Finset.Ico 1 (i_max + 1) := fun i hi =>
          Finset.mem_Ico.mpr ⟨(hA_sub i hi).1, by have := him_max i hi; omega⟩
        have := Finset.card_le_card hsub; rw [Nat.card_Ico] at this; omega
      simp only [R, subPathBwd_length]; omega
    · intro _
      refine ⟨?_, ?_⟩
      · rw [subPathBwd_getElem P 0 i_max him_le 0 (by simp [subPathBwd_length])]; simp only [Nat.sub_zero]
      · rw [subPathBwd_getElem P 0 i_max him_le (R.length - 1) (by simp [R, subPathBwd_length])]
        congr 1; exact Fin.ext (by simp [R, subPathBwd_length])
  · -- `1 ≤ a < i_max`: sea `a' = min {i ∈ A | a < i}` y `R = [P i_max..P a'] ++ [P 0..P a]`.
    let Above : Finset ℕ := A.filter (fun i => a < i)
    have hAbove_ne : Above.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨him_mem, ha⟩⟩
    obtain ⟨a', ha'_mem, ha'_min⟩ := Finset.exists_min_image Above id hAbove_ne
    have ha'_inA : a' ∈ A := (Finset.mem_filter.mp ha'_mem).1
    have ha'_gt : a < a' := (Finset.mem_filter.mp ha'_mem).2
    have ha'_le : a' ≤ i_max := him_max a' ha'_inA
    let R₁ : List V := subPathBwd P a' i_max him_le
    let R₂ : List V := subPathFwd P 0 a (by omega)
    let R : List V := R₁ ++ R₂
    have hdisj : ∀ x ∈ R₁, x ∉ R₂ := by
      intro x hx1 hx2
      obtain ⟨k₁, hk₁, _, rfl⟩ := (mem_subPathBwd_iff hP.1 a' i_max ha'_le him_le x).mp hx1
      obtain ⟨k₂, _, hk₂, heq⟩ := (mem_subPathFwd_iff hP.1 0 a (by omega) (by omega) (P k₁)).mp hx2
      have := congrArg Fin.val (hP.1 heq); omega
    have hsimple : IsSimpleList G R := by
      refine isSimpleList_append R₁ R₂
        (isSimpleList_subPathBwd hP a' i_max ha'_le him_le)
        (isSimpleList_subPathFwd hP 0 a (by omega) (by omega)) hdisj ?_
      intro _ _
      have h1 : R₁[R₁.length - 1]'(by simp [R₁, subPathBwd_length]; omega) = P ⟨a', by omega⟩ := by
        rw [subPathBwd_getElem P a' i_max him_le]
        congr 1; exact Fin.ext (by simp [R₁, subPathBwd_length]; omega)
      have h2 : R₂[0]'(by simp [R₂, subPathFwd_length]) = P ⟨0, by omega⟩ := by
        rw [subPathFwd_getElem P 0 a (by omega) (by omega)]
      rw [h1, h2]
      obtain ⟨_, _, ha'_adj⟩ := hA_sub a' ha'_inA
      exact ha'_adj.symm
    refine ⟨R, hsimple, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨k, _, hk, rfl⟩ := (mem_subPathBwd_iff hP.1 a' i_max ha'_le him_le x).mp h1
        exact ⟨k, hk, rfl⟩
      · obtain ⟨k, _, hk, rfl⟩ := (mem_subPathFwd_iff hP.1 0 a (by omega) (by omega) x).mp h2
        exact ⟨k, by omega, rfl⟩
    · -- Todo `i ∈ A` satisface `i ≤ a` o `a' ≤ i ≤ i_max`, luego `A ⊆ Ico 1 (a + 1) ∪ Ico a' (i_max + 1)`.
      have hsub : A ⊆ Finset.Ico 1 (a + 1) ∪ Finset.Ico a' (i_max + 1) := by
        intro i hi
        by_cases hia : i ≤ a
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨(hA_sub i hi).1, by omega⟩)
        · have himem : i ∈ Above := Finset.mem_filter.mpr ⟨hi, by omega⟩
          have hge := ha'_min i himem; simp at hge
          exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hge, by have := him_max i hi; omega⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Nat.card_Ico] at hcard
      have hRlen : R.length = (i_max + 1 - a') + (a + 1) := by
        simp only [R, List.length_append, R₁, R₂, subPathBwd_length, subPathFwd_length]; omega
      omega
    · intro _
      refine ⟨?_, ?_⟩
      · dsimp only [R]
        rw [List.getElem_append_left (by simp [R₁, subPathBwd_length]; omega)]
        rw [subPathBwd_getElem P a' i_max him_le]; simp only [Nat.sub_zero]
      · dsimp only [R]
        rw [List.getElem_append_right (by simp only [R₁, R₂, List.length_append, subPathBwd_length, subPathFwd_length]; omega)]
        rw [subPathFwd_getElem P 0 a (by omega) (by omega)]
        congr 1; exact Fin.ext (by simp only [R₁, R₂, List.length_append, subPathBwd_length, subPathFwd_length]; omega)

/-- **Lema del puente evitando un vértice de corte (`shortest_bridge_avoiding`):**
    Si `G` es 2-conexo, `P : Fin (m + 1) → V` es un camino simple y `1 ≤ s < m`, entonces existe
    una lista simple `Q` (`2 ≤ Q.length`) con `Q[0] = P a` (`a < s`), `Q.last = P b` (`s < b ≤ m`),
    y todos los vértices internos de `Q` fuera de `im(P)`. -/
lemma shortest_bridge_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) {m : ℕ}
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s < m) :
    ∃ (a b : ℕ) (ha : a < s) (_hb1 : s < b) (hb2 : b ≤ m) (Q : List V) (hQlen : 2 ≤ Q.length),
      IsSimpleList G Q ∧
      Q[0]'(by omega) = P ⟨a, by omega⟩ ∧
      Q[Q.length - 1]'(by omega) = P ⟨b, by omega⟩ ∧
      ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < Q.length), ∀ k : Fin (m + 1), Q[i]'(by omega) ≠ P k := by
  let vcut : V := P ⟨s, by omega⟩
  have h0_ne : P ⟨0, by omega⟩ ≠ vcut := fun h => by
    have := congrArg Fin.val (hP.1 h); dsimp at this; omega
  have hm_ne : P ⟨m, by omega⟩ ≠ vcut := fun h => by
    have := congrArg Fin.val (hP.1 h); dsimp at this; omega
  have hreach := (h2c.2 vcut) ⟨P ⟨0, by omega⟩, h0_ne⟩ ⟨P ⟨m, by omega⟩, hm_ne⟩
  obtain ⟨w⟩ := hreach
  let wp := w.toPath
  let L : List V := wp.1.support.map Subtype.val
  have hL_nd : L.Nodup := wp.2.support_nodup.map Subtype.val_injective
  have hL_len_ge2 : 2 ≤ L.length := by
    have hne : (⟨P ⟨0, by omega⟩, h0_ne⟩ : {x : V | x ≠ vcut}) ≠ ⟨P ⟨m, by omega⟩, hm_ne⟩ := by
      intro h; have := congrArg (fun z => z.1) h
      have := congrArg Fin.val (hP.1 this); dsimp at this; omega
    have hlen : 1 ≤ wp.1.length := walk_length_pos_of_ne wp.1 hne
    simp only [L, List.length_map, Walk.length_support]; omega
  have hL_adj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1] := by
    intro i hi
    simp only [L, List.length_map] at hi
    simp only [L, List.getElem_map]
    have hchain := Walk.isChain_adj_support wp.1
    exact List.isChain_iff_getElem.mp hchain i hi
  have hL_0 : L[0]'(by omega) = P ⟨0, by omega⟩ := by
    simp only [L, List.getElem_map, walk_support_getElem_zero wp.1]
  have hL_last : L[L.length - 1]'(by omega) = P ⟨m, by omega⟩ := by
    simp only [L, List.getElem_map, List.length_map]
    have hlast : wp.1.support.getLast (Walk.support_ne_nil _) = ⟨P ⟨m, by omega⟩, hm_ne⟩ :=
      Walk.getLast_support wp.1
    rw [List.getLast_eq_getElem] at hlast
    exact congrArg Subtype.val hlast
  have hL_no_cut : ∀ (i : ℕ) (hi : i < L.length), L[i] ≠ vcut := by
    intro i hi
    simp only [L, List.getElem_map]
    exact (wp.1.support[i]'(by simpa [L] using hi)).2
  -- Primer índice `r` en `L` donde `L[r] = P k` con `s < k`.
  let Rset : Finset ℕ := (Finset.range L.length).filter (fun i =>
    ∃ (hi : i < L.length) (k : Fin (m + 1)), s < k.1 ∧ L[i] = P k)
  have hR_ne : Rset.Nonempty :=
    ⟨L.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by omega, ⟨m, by omega⟩, hs2, hL_last⟩⟩⟩
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image Rset id hR_ne
  obtain ⟨hr_lt, kb, hkb_gt, hLr_eq⟩ := (Finset.mem_filter.mp hr_mem).2
  have hr_pos : 1 ≤ r := by
    by_contra hr0; have hr0' : r = 0 := by omega
    subst hr0'; rw [hL_0] at hLr_eq
    have := congrArg Fin.val (hP.1 hLr_eq); dsimp at this; omega
  -- Último índice `l < r` en `L` donde `L[l] = P k` con `k < s`.
  let Lset : Finset ℕ := (Finset.range r).filter (fun i =>
    ∃ (hi : i < L.length) (k : Fin (m + 1)), k.1 < s ∧ L[i] = P k)
  have hLset_ne : Lset.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_pos, ⟨by omega, ⟨0, by omega⟩, hs1, hL_0⟩⟩⟩
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image Lset id hLset_ne
  have hl_lt_r : l < r := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
  obtain ⟨hl_lt, ka, hka_lt, hLl_eq⟩ := (Finset.mem_filter.mp hl_mem).2
  let Q : List V := (L.drop l).take (r - l + 1)
  have hQ_len : Q.length = r - l + 1 := by
    simp only [Q, List.length_take, List.length_drop]; omega
  have hQ_get : ∀ (i : ℕ) (hi : i < Q.length), Q[i] = L[l + i]'(by omega) := by
    intro i hi
    simp only [Q, List.getElem_take, List.getElem_drop]
  refine ⟨ka.1, kb.1, hka_lt, hkb_gt, by omega, Q, by omega, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hL_nd.drop.take
  · intro i hi
    rw [hQ_get i (by omega), hQ_get (i + 1) hi]
    have := hL_adj (l + i) (by omega)
    convert this using 2; omega
  · rw [hQ_get 0 (by omega)]
    simpa using hLl_eq
  · rw [hQ_get (Q.length - 1) (by omega)]
    have heq : l + (Q.length - 1) = r := by omega
    simpa [heq] using hLr_eq
  · intro i hi1 hi2 k heq
    rw [hQ_get i (by omega)] at heq
    by_cases hks : k.1 < s
    · have hmem : l + i ∈ Lset := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨by omega, k, hks, heq⟩⟩
      have := hl_max (l + i) hmem; simp at this; omega
    · by_cases hkeq : k.1 = s
      · have hPk : P k = vcut := congrArg P (Fin.ext hkeq)
        exact hL_no_cut (l + i) (by omega) (heq.trans hPk)
      · have hmem : l + i ∈ Rset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨by omega, k, by omega, heq⟩⟩
        have := hr_min (l + i) hmem; simp at this; omega

/-! ### Parte 3: Lema de Kopylov para caminos en grafos 2-conexos (`k = 7`) -/

/-- **Lema de Kopylov (`kopylov_path_cycle_7`):**
    Sea `G` un grafo 2-conexo y `P : Fin (m + 1) → V` un camino simple con `m ≥ 6` tal que
    `P 0` tiene `≥ 4` vecinos en `P` y `P m` tiene `≥ 3` vecinos en `P`. Entonces `G` contiene un
    ciclo simple de longitud `≥ 7`. -/
lemma kopylov_path_cycle_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) {m : ℕ} (hm6 : 6 ≤ m)
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    (A B : Finset ℕ)
    (hA_sub : ∀ i ∈ A, 1 ≤ i ∧ ∃ hi : i ≤ m, G.Adj (P ⟨0, by omega⟩) (P ⟨i, by omega⟩))
    (hB_sub : ∀ j ∈ B, ∃ hj : j < m, G.Adj (P ⟨m, by omega⟩) (P ⟨j, by omega⟩))
    (hA4 : 4 ≤ A.card) (hB3 : 3 ≤ B.card) :
    ∃ (c : ℕ) (C : Fin c → V), 7 ≤ c ∧ Cycles.IsSimpleCycle G c C := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i_max, him_mem, him_max⟩ := Finset.exists_max_image A id hA_ne
  obtain ⟨j_min, hjm_mem, hjm_min⟩ := Finset.exists_min_image B id hB_ne
  obtain ⟨_, him_le, him_adj⟩ := hA_sub i_max him_mem
  have him_ge : A.card ≤ i_max := by
    have hsub : A ⊆ Finset.Ico 1 (i_max + 1) := fun i hi =>
      Finset.mem_Ico.mpr ⟨(hA_sub i hi).1, by have := him_max i hi; simp at this; omega⟩
    have := Finset.card_le_card hsub; rw [Nat.card_Ico] at this; omega
  obtain ⟨hjm_lt, hjm_adj⟩ := hB_sub j_min hjm_mem
  have hjm_le : j_min + B.card ≤ m := by
    have hsub : B ⊆ Finset.Ico j_min m := fun j hj =>
      Finset.mem_Ico.mpr ⟨by have := hjm_min j hj; simp at this; exact this, (hB_sub j hj).1⟩
    have := Finset.card_le_card hsub; rw [Nat.card_Ico] at this; omega
  -- 1) Si `i_max ≥ 6`, `[P 0, ..., P i_max]` cierra un ciclo de longitud `i_max + 1 ≥ 7`.
  by_cases him6 : 6 ≤ i_max
  · let L := subPathFwd P 0 i_max him_le
    have hLs := isSimpleList_subPathFwd hP 0 i_max (by omega) him_le
    have hLlen : L.length = i_max + 1 := by simp [L, subPathFwd_length]
    have hLc : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      dsimp only [L]
      rw [subPathFwd_getElem P 0 i_max (by omega) him_le _ (by rw [subPathFwd_length]; omega),
          subPathFwd_getElem P 0 i_max (by omega) him_le 0 (by rw [subPathFwd_length]; omega)]
      have h1 : (⟨0 + ((subPathFwd P 0 i_max him_le).length - 1), by rw [subPathFwd_length]; omega⟩ : Fin (m + 1)) =
          ⟨i_max, by omega⟩ := Fin.ext (by simp [subPathFwd_length])
      have h2 : (⟨0 + 0, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [h1, h2]; exact him_adj.symm
    exact ⟨L.length, _, by omega, isSimpleCycle_of_list L (by omega) hLs.1 hLs.2 hLc⟩
  -- 2) Si `m - j_min ≥ 6`, `[P j_min, ..., P m]` cierra un ciclo de longitud `≥ 7`.
  by_cases hjm6 : 6 ≤ m - j_min
  · let L := subPathFwd P j_min m (le_refl m)
    have hLs := isSimpleList_subPathFwd hP j_min m (by omega) (le_refl m)
    have hLlen : L.length = m + 1 - j_min := by simp [L, subPathFwd_length]
    have hLc : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      dsimp only [L]
      rw [subPathFwd_getElem P j_min m (by omega) (le_refl m) _ (by rw [subPathFwd_length]; omega),
          subPathFwd_getElem P j_min m (by omega) (le_refl m) 0 (by rw [subPathFwd_length]; omega)]
      have h1 : (⟨j_min + ((subPathFwd P j_min m (le_refl m)).length - 1), by rw [subPathFwd_length]; omega⟩ : Fin (m + 1)) =
          ⟨m, by omega⟩ := Fin.ext (by simp [subPathFwd_length]; omega)
      have h2 : (⟨j_min + 0, by omega⟩ : Fin (m + 1)) = ⟨j_min, by omega⟩ := Fin.ext (by dsimp)
      rw [h1, h2]; exact hjm_adj
    exact ⟨L.length, _, by omega, isSimpleCycle_of_list L (by omega) hLs.1 hLs.2 hLc⟩
  -- 3) Si `j_min < i_max` (solapamiento), aplicamos `path_cycle_of_overlap`!
  by_cases hov : j_min < i_max
  · obtain ⟨c, C, hc, hC⟩ := path_cycle_of_overlap (by omega) hP A B hA_sub hB_sub ⟨j_min, hjm_mem, i_max, him_mem, hov⟩
    exact ⟨c, C, by omega, hC⟩
  -- 4) Ahora `i_max ≤ j_min`, con `4 ≤ i_max ≤ 5` y `3 ≤ m - j_min ≤ 5` (luego `1 ≤ i_max < m`).
  have hij : i_max ≤ j_min := by omega
  -- Helper para cerrar un ciclo desde un puente `Q` que va de `P a` (`a < i_max`) a `P b` (`b > i_max`):
  have cycle_from_bridge : ∀ (a b : ℕ) (_ : a < i_max) (_ : i_max < b) (_ : b ≤ m)
      (Q : List V) (hQlen : 2 ≤ Q.length),
      IsSimpleList G Q →
      Q[0]'(by omega) = P ⟨a, by omega⟩ → Q[Q.length - 1]'(by omega) = P ⟨b, by omega⟩ →
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < Q.length), ∀ k : Fin (m + 1), Q[i]'(by omega) ≠ P k) →
      (j_min < b ∨ i_max + 2 ≤ b ∨ 3 ≤ Q.length ∨ 5 ≤ A.card) →
      ∃ (c : ℕ) (C : Fin c → V), 7 ≤ c ∧ Cycles.IsSimpleCycle G c C := by
    intro a b ha hb1 hb2 Q hQlen hQs hQ0 hQlast hQint hcond
    obtain ⟨R, hRs, hRsub, hRlen, hRends⟩ :=
      prefix_detour_path hP A hA_sub i_max him_mem (fun i hi => by have := him_max i hi; simpa using this) a ha
    have hRne : 0 < R.length := by omega
    obtain ⟨hR0, hRlast⟩ := hRends hRne
    let Qint : List V := (Q.drop 1).take (Q.length - 2)
    have hQint_len : Qint.length = Q.length - 2 := by simp [Qint]; omega
    have hQint_get : ∀ (i : ℕ) (hi : i < Qint.length), Qint[i] = Q[i + 1]'(by omega) := by
      intro i hi; simp [Qint]
    have hQint_s : IsSimpleList G Qint := by
      refine ⟨hQs.1.drop.take, fun i hi => ?_⟩
      rw [hQint_get i (by omega), hQint_get (i + 1) hi]
      exact hQs.2 (i + 1) (by omega)
    have hQint_out : ∀ x ∈ Qint, ∀ k : Fin (m + 1), x ≠ P k := by
      intro x hx k
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [hQint_get i hi]; exact hQint (i + 1) (by omega) (by omega) k
    by_cases hbj : j_min < b
    · -- Caso `b > j_min`: usamos `prefix_detour_path` en el sufijo invertido `Prev`!
      let Prev : Fin (m + 1) → V := fun i => P ⟨m - i.1, by omega⟩
      have hPrev : IsSPath G m Prev := isSPath_reverse hP
      let Brev : Finset ℕ := B.image (fun j => m - j)
      have hBrev_card : Brev.card = B.card := Finset.card_image_of_injOn (fun x hx y hy h => by
        have hx' := (hB_sub x hx).1; have hy' := (hB_sub y hy).1; omega)
      have hBrev_sub : ∀ i ∈ Brev, 1 ≤ i ∧ ∃ hi : i ≤ m, G.Adj (Prev ⟨0, by omega⟩) (Prev ⟨i, by omega⟩) := by
        intro i hi; obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hjb_lt, hjb_adj⟩ := hB_sub j hjB
        refine ⟨by omega, by omega, ?_⟩
        have h1 : Prev ⟨0, by omega⟩ = P ⟨m, by omega⟩ := congrArg P (Fin.ext (Nat.sub_zero m))
        have h2 : Prev ⟨m - j, by omega⟩ = P ⟨j, by omega⟩ := congrArg P (Fin.ext (by dsimp; omega))
        rw [h1, h2]; exact hjb_adj
      have hjm_rev_mem : m - j_min ∈ Brev := Finset.mem_image_of_mem _ hjm_mem
      have hjm_rev_max : ∀ i ∈ Brev, i ≤ m - j_min := by
        intro i hi; obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hi
        have := hjm_min j hjB; simp at this; omega
      obtain ⟨R2rev, hR2s, hR2sub, hR2len, hR2ends⟩ :=
        prefix_detour_path hPrev Brev hBrev_sub (m - j_min) hjm_rev_mem hjm_rev_max (m - b) (by omega)
      have hR2ne : 0 < R2rev.length := by omega
      obtain ⟨hR2_0, hR2_last⟩ := hR2ends hR2ne
      -- `R2 = R2rev.reverse` va de `P b` a `P j_min`, dentro de `{P j_min, ..., P m}`, con longitud `≥ |B| + 1`!
      let R2 : List V := R2rev.reverse
      have hR2_len : R2.length = R2rev.length := List.length_reverse
      have hR2_simple : IsSimpleList G R2 := by
        refine ⟨List.nodup_reverse.mpr hR2s.1, fun i hi => ?_⟩
        rw [List.length_reverse] at hi
        rw [List.getElem_reverse, List.getElem_reverse]
        have := (hR2s.2 (R2rev.length - 1 - (i + 1)) (by omega)).symm
        convert this using 2; omega
      have hR2_0' : R2[0]'(by omega) = P ⟨b, by omega⟩ := by
        dsimp only [R2]; rw [List.getElem_reverse]
        have heq : R2rev.length - 1 - 0 = R2rev.length - 1 := by omega
        simp only [heq, hR2_last, Prev]; congr 1; exact Fin.ext (by dsimp; omega)
      have hR2_last' : R2[R2.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
        dsimp only [R2]; rw [List.getElem_reverse]
        have heq : R2rev.length - 1 - (R2rev.length - 1) = 0 := by omega
        simp only [List.length_reverse, heq, hR2_0, Prev]; congr 1; exact Fin.ext (by dsimp; omega)
      have hR2_mem : ∀ x ∈ R2, ∃ k : Fin (m + 1), j_min ≤ k.1 ∧ P k = x := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := hR2sub x (List.mem_reverse.mp hx)
        exact ⟨⟨m - k.1, by omega⟩, by dsimp; omega, rfl⟩
      -- Si `i_max = j_min`, quitamos el último vértice `P j_min = P i_max` de `R2`;
      -- si `i_max < j_min`, añadimos el puente medio `[P (j_min - 1), ..., P (i_max + 1)]`.
      let Mid : List V := if hlt : i_max + 1 < j_min then subPathBwd P (i_max + 1) (j_min - 1) (by omega) else []
      let R2' : List V := if i_max = j_min then R2.take (R2.length - 1) else R2
      let L : List V := (R ++ Qint) ++ (R2' ++ Mid)
      have hRQ_disj : ∀ x ∈ R, x ∉ Qint := fun x hx hq => by
        obtain ⟨k, _, rfl⟩ := hRsub x hx; exact hQint_out (P k) hq k rfl
      have hRQ_s : IsSimpleList G (R ++ Qint) := by
        refine isSimpleList_append R Qint hRs hQint_s hRQ_disj ?_
        intro _ hqne
        rw [hRlast, hQint_get 0 hqne, ← hQ0]
        exact hQs.2 0 (by omega)
      have hR2'_len : R2'.length = if i_max = j_min then R2.length - 1 else R2.length := by
        dsimp only [R2']; split_ifs <;> simp
      have hR2'_pos : 1 ≤ R2'.length := by rw [hR2'_len]; split_ifs <;> omega
      have hR2'_s : IsSimpleList G R2' := by
        dsimp only [R2']; split_ifs
        · refine ⟨hR2_simple.1.take, fun i hi => ?_⟩
          rw [List.getElem_take, List.getElem_take]; exact hR2_simple.2 i (by simp at hi; omega)
        · exact hR2_simple
      have hR2'_gt : ∀ x ∈ R2', ∃ k : Fin (m + 1), i_max < k.1 ∧ P k = x := by
        intro x hx
        dsimp only [R2'] at hx
        split_ifs at hx with heq
        · obtain ⟨k, hk, rfl⟩ := hR2_mem x (List.mem_of_mem_take hx)
          by_cases hkj : k.1 = j_min
          · exfalso
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx
            rw [List.getElem_take] at hget
            have hlt : idx < R2.length - 1 := by simp at hidx; omega
            have heq2 : R2[idx]'(by omega) = R2[R2.length - 1]'(by omega) := by
              rw [hget, hR2_last']; exact congrArg P (Fin.ext hkj)
            have := (List.Nodup.getElem_inj_iff hR2_simple.1).mp heq2; omega
          · exact ⟨k, by omega, rfl⟩
        · obtain ⟨k, hk, rfl⟩ := hR2_mem x hx; exact ⟨k, by omega, rfl⟩
      have hMid_s : IsSimpleList G Mid := by
        dsimp only [Mid]; split_ifs with hlt
        · exact isSimpleList_subPathBwd hP (i_max + 1) (j_min - 1) (by omega) (by omega)
        · exact ⟨List.nodup_nil, fun _ hi => by simp at hi⟩
      have hMid_mem : ∀ x ∈ Mid, ∃ k : Fin (m + 1), i_max < k.1 ∧ k.1 < j_min ∧ P k = x := by
        intro x hx; dsimp only [Mid] at hx; split_ifs at hx with hlt
        · obtain ⟨k, hk1, hk2, rfl⟩ := (mem_subPathBwd_iff hP.1 (i_max + 1) (j_min - 1) (by omega) (by omega) x).mp hx
          exact ⟨k, by omega, by omega, rfl⟩
        · simp at hx
      have hR2Mid_disj : ∀ x ∈ R2', x ∉ Mid := by
        intro x hx1 hx2
        obtain ⟨k₂, _, hk₂, rfl⟩ := hMid_mem x hx2
        dsimp only [R2'] at hx1
        have hxR2 : P k₂ ∈ R2 := by split_ifs at hx1; exact List.mem_of_mem_take hx1; exact hx1
        obtain ⟨k₁, hk₁, heq⟩ := hR2_mem (P k₂) hxR2
        have := congrArg Fin.val (hP.1 heq); omega
      have hR2Mid_s : IsSimpleList G (R2' ++ Mid) := by
        refine isSimpleList_append R2' Mid hR2'_s hMid_s hR2Mid_disj ?_
        intro _ hmne
        have hlt : i_max + 1 < j_min := by
          by_contra h; dsimp only [Mid] at hmne; rw [dif_neg h] at hmne; simp at hmne
        have hne_ij : i_max ≠ j_min := by omega
        have h1 : R2'[R2'.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
          simp only [R2', if_neg hne_ij]; exact hR2_last'
        have h2 : Mid[0]'hmne = P ⟨j_min - 1, by omega⟩ := by
          simp only [Mid, dif_pos hlt]
          rw [subPathBwd_getElem P (i_max + 1) (j_min - 1) (by omega)]; simp only [Nat.sub_zero]
        rw [h1, h2]
        have := (hP.2 ⟨j_min - 1, by omega⟩).symm
        convert this using 2 <;> (ext; simp; try omega)
      have hLR_disj : ∀ x ∈ R ++ Qint, x ∉ R2' ++ Mid := by
        intro x hx1 hx2
        rcases List.mem_append.mp hx1 with hR1 | hQ1
        · obtain ⟨k₁, hk₁, rfl⟩ := hRsub x hR1
          rcases List.mem_append.mp hx2 with hR2'' | hM2
          · obtain ⟨k₂, hk₂, heq⟩ := hR2'_gt (P k₁) hR2''
            have := congrArg Fin.val (hP.1 heq); omega
          · obtain ⟨k₂, hk₂, _, heq⟩ := hMid_mem (P k₁) hM2
            have := congrArg Fin.val (hP.1 heq); omega
        · rcases List.mem_append.mp hx2 with hR2'' | hM2
          · obtain ⟨k₂, _, rfl⟩ := hR2'_gt x hR2''
            exact hQint_out (P k₂) hQ1 k₂ rfl
          · obtain ⟨k₂, _, _, rfl⟩ := hMid_mem x hM2
            exact hQint_out (P k₂) hQ1 k₂ rfl
      have hL_s : IsSimpleList G L := by
        refine isSimpleList_append (R ++ Qint) (R2' ++ Mid) hRQ_s hR2Mid_s hLR_disj ?_
        intro _ _
        have h2 : (R2' ++ Mid)[0]'(by rw [List.length_append]; omega) = P ⟨b, by omega⟩ := by
          rw [List.getElem_append_left (by omega)]
          dsimp only [R2']; split_ifs
          · rw [List.getElem_take]; exact hR2_0'
          · exact hR2_0'
        rw [h2]
        by_cases hQ0' : Qint.length = 0
        · rw [List.getElem_append_left (by rw [List.length_append]; omega)]
          have heq : (R ++ Qint).length - 1 = R.length - 1 := by rw [List.length_append, hQ0']; omega
          simp only [heq, hRlast, ← hQ0]
          have hQlen2 : Q.length = 2 := by omega
          have := hQs.2 0 (by omega)
          have h1 : Q[1]'(by omega) = P ⟨b, by omega⟩ := by
            convert hQlast using 2; omega
          rwa [h1] at this
        · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          have heq : (R ++ Qint).length - 1 - R.length = Qint.length - 1 := by rw [List.length_append]; omega
          simp only [heq, hQint_get (Qint.length - 1) (by omega)]
          have := hQs.2 (Q.length - 2) (by omega)
          have h1 : Q[Qint.length - 1 + 1]'(by omega) = Q[Q.length - 2]'(by omega) := by congr 1; omega
          have h2' : Q[Q.length - 2 + 1]'(by omega) = P ⟨b, by omega⟩ := by
            convert hQlast using 2; omega
          rw [h1]; rwa [h2'] at this
      have hL_len : 7 ≤ L.length := by
        dsimp only [L]
        rw [List.length_append, List.length_append, List.length_append, hR2'_len]
        split_ifs at * <;> omega
      have hL_close : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
        have h0 : L[0]'(by omega) = P ⟨i_max, by omega⟩ := by
          dsimp only [L]
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_left (by omega)]
          exact hR0
        rw [h0]
        dsimp only [L]
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        have heq : ((R ++ Qint) ++ (R2' ++ Mid)).length - 1 - (R ++ Qint).length = (R2' ++ Mid).length - 1 := by
          rw [List.length_append]; omega
        simp only [heq]
        by_cases hlt : i_max + 1 < j_min
        · rw [List.getElem_append_right (by rw [List.length_append]; simp [Mid, dif_pos hlt, subPathBwd_length]; omega)]
          have hMid_len : Mid.length = j_min - 1 - i_max := by simp [Mid, dif_pos hlt, subPathBwd_length]
          have heq2 : (R2' ++ Mid).length - 1 - R2'.length = Mid.length - 1 := by rw [List.length_append]; omega
          have hget : Mid[Mid.length - 1]'(by omega) = P ⟨i_max + 1, by omega⟩ := by
            simp only [Mid, dif_pos hlt]
            rw [subPathBwd_getElem P (i_max + 1) (j_min - 1) (by omega)]
            congr 1; exact Fin.ext (by simp [subPathBwd_length]; omega)
          simp only [heq2, hget]
          have := (hP.2 ⟨i_max, by omega⟩).symm
          convert this using 2 <;> (ext; simp; try omega)
        · have hMid0 : Mid.length = 0 := by simp [Mid, dif_neg hlt]
          rw [List.getElem_append_left (by rw [List.length_append, hMid0]; omega)]
          have heq2 : (R2' ++ Mid).length - 1 = R2'.length - 1 := by rw [List.length_append, hMid0]; omega
          simp only [heq2]
          by_cases heqij : i_max = j_min
          · -- `i_max = j_min`: el último de `R2'` es `R2[R2.length - 2]`, adyacente a `R2[R2.length - 1] = P j_min = P i_max`!
            have h1 : R2'[R2'.length - 1]'(by omega) = R2[R2.length - 2]'(by omega) := by
              simp only [R2', if_pos heqij, List.getElem_take]
              congr 1; simp; omega
            rw [h1]
            have hadj := hR2_simple.2 (R2.length - 2) (by omega)
            have h2 : R2[R2.length - 2 + 1]'(by omega) = P ⟨i_max, by omega⟩ := by
              have : R2.length - 2 + 1 = R2.length - 1 := by omega
              simp only [this, hR2_last']; exact congrArg P (Fin.ext heqij.symm)
            rwa [h2] at hadj
          · -- `j_min = i_max + 1`: el último de `R2' = R2` es `P j_min = P (i_max + 1)`, adyacente a `P i_max`!
            have h1 : R2'[R2'.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
              simp only [R2', if_neg heqij]; exact hR2_last'
            rw [h1]
            have := (hP.2 ⟨i_max, by omega⟩).symm
            convert this using 2 <;> (ext; simp; try omega)
      exact ⟨L.length, _, hL_len, isSimpleCycle_of_list L (by omega) hL_s.1 hL_s.2 hL_close⟩
    · -- Caso `b ≤ j_min`: pegamos `R ++ Qint ++ [P b, P (b - 1), ..., P (i_max + 1)]`!
      let Back : List V := subPathBwd P (i_max + 1) b hb2
      have hBack_len : Back.length = b - i_max := by simp [Back, subPathBwd_length]
      have hBack_s : IsSimpleList G Back := isSimpleList_subPathBwd hP (i_max + 1) b (by omega) hb2
      have hRQ_disj : ∀ x ∈ R, x ∉ Qint := fun x hx hq => by
        obtain ⟨k, _, rfl⟩ := hRsub x hx; exact hQint_out (P k) hq k rfl
      have hRQ_s : IsSimpleList G (R ++ Qint) := by
        refine isSimpleList_append R Qint hRs hQint_s hRQ_disj ?_
        intro _ hqne
        rw [hRlast, hQint_get 0 hqne, ← hQ0]; exact hQs.2 0 (by omega)
      have hdisj_back : ∀ x ∈ R ++ Qint, x ∉ Back := by
        intro x hx1 hx2
        obtain ⟨k₂, hk₂, _, rfl⟩ := (mem_subPathBwd_iff hP.1 (i_max + 1) b (by omega) hb2 x).mp hx2
        rcases List.mem_append.mp hx1 with hR1 | hQ1
        · obtain ⟨k₁, hk₁, heq⟩ := hRsub (P k₂) hR1
          have := congrArg Fin.val (hP.1 heq); omega
        · exact hQint_out (P k₂) hQ1 k₂ rfl
      let L : List V := (R ++ Qint) ++ Back
      have hL_s : IsSimpleList G L := by
        refine isSimpleList_append (R ++ Qint) Back hRQ_s hBack_s hdisj_back ?_
        intro _ _
        have h2 : Back[0]'(by omega) = P ⟨b, by omega⟩ := by
          rw [subPathBwd_getElem P (i_max + 1) b hb2]; simp only [Nat.sub_zero]
        rw [h2]
        by_cases hQ0' : Qint.length = 0
        · rw [List.getElem_append_left (by rw [List.length_append]; omega)]
          have heq : (R ++ Qint).length - 1 = R.length - 1 := by rw [List.length_append, hQ0']; omega
          simp only [heq, hRlast, ← hQ0]
          have hQlen2 : Q.length = 2 := by omega
          have := hQs.2 0 (by omega)
          have h1 : Q[1]'(by omega) = P ⟨b, by omega⟩ := by convert hQlast using 2; omega
          rwa [h1] at this
        · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          have heq : (R ++ Qint).length - 1 - R.length = Qint.length - 1 := by rw [List.length_append]; omega
          simp only [heq, hQint_get (Qint.length - 1) (by omega)]
          have := hQs.2 (Q.length - 2) (by omega)
          have h1 : Q[Qint.length - 1 + 1]'(by omega) = Q[Q.length - 2]'(by omega) := by congr 1; omega
          have h2' : Q[Q.length - 2 + 1]'(by omega) = P ⟨b, by omega⟩ := by convert hQlast using 2; omega
          rw [h1]; rwa [h2'] at this
      have hL_len : 7 ≤ L.length := by
        dsimp only [L]; rw [List.length_append, List.length_append, hQint_len, hBack_len]
        rcases hcond with h | h | h | h
        · exact absurd h hbj
        · omega
        · omega
        · omega
      have hL_close : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
        have h0 : L[0]'(by omega) = P ⟨i_max, by omega⟩ := by
          dsimp only [L]
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_left (by omega)]
          exact hR0
        have hlast : L[L.length - 1]'(by omega) =
            P ⟨i_max + 1, by omega⟩ := by
          dsimp only [L]
          rw [List.getElem_append_right (by simp only [List.length_append, hBack_len]; omega)]
          have heq : ((R ++ Qint) ++ Back).length - 1 - (R ++ Qint).length = Back.length - 1 := by
            rw [List.length_append]; omega
          simp only [heq]
          rw [subPathBwd_getElem P (i_max + 1) b hb2]
          congr 1; exact Fin.ext (by simp [Back, subPathBwd_length]; omega)
        rw [h0, hlast]
        have := (hP.2 ⟨i_max, by omega⟩).symm
        convert this using 2 <;> (ext; simp; try omega)
      exact ⟨L.length, _, hL_len, isSimpleCycle_of_list L (by omega) hL_s.1 hL_s.2 hL_close⟩
  -- Aplicamos `shortest_bridge_avoiding` en `s = i_max`:
  obtain ⟨a, b, ha, hb1, hb2, Q, hQlen, hQs, hQ0, hQlast, hQint⟩ :=
    shortest_bridge_avoiding h2c hP i_max (by omega) (by omega)
  by_cases hgood : j_min < b ∨ i_max + 2 ≤ b ∨ 3 ≤ Q.length ∨ 5 ≤ A.card
  · exact cycle_from_bridge a b ha hb1 hb2 Q hQlen hQs hQ0 hQlast hQint hgood
  -- Solo queda `b = i_max + 1 ≤ j_min`, `Q.length = 2` (luego `P a ~ P (i_max + 1)`), y `A.card = 4`!
  have hb_eq : b = i_max + 1 := by omega
  have hQlen2 : Q.length = 2 := by omega
  have hadj_a : G.Adj (P ⟨a, by omega⟩) (P ⟨i_max + 1, by omega⟩) := by
    have := hQs.2 0 (by omega)
    rw [hQ0] at this
    have h1 : Q[1]'(by omega) = P ⟨i_max + 1, by omega⟩ := by
      have : Q[Q.length - 1]'(by omega) = Q[1]'(by omega) := by congr 1; omega
      rw [← this, hQlast]; exact congrArg P (Fin.ext hb_eq)
    rwa [h1] at this
  -- Aplicamos `shortest_bridge_avoiding` por segunda vez en `s = i_max + 1 < m`!
  obtain ⟨u, w, hu, hw1, hw2, Q', hQ'len, hQ's, hQ'0, hQ'last, hQ'int⟩ :=
    shortest_bridge_avoiding h2c hP (i_max + 1) (by omega) (by omega)
  by_cases hu_lt : u < i_max
  · exact cycle_from_bridge u w hu_lt (by omega) hw2 Q' hQ'len hQ's hQ'0 hQ'last hQ'int (Or.inr (Or.inl (by omega)))
  -- Aquí `u = i_max`! Pegamos `R(i_max → a) ++ [P (i_max + 1)..P w] ++ Q'int.reverse`!
  have hu_eq : u = i_max := by omega
  obtain ⟨R, hRs, hRsub, hRlen, hRends⟩ :=
    prefix_detour_path hP A hA_sub i_max him_mem (fun i hi => by have := him_max i hi; simpa using this) a ha
  have hRne : 0 < R.length := by omega
  obtain ⟨hR0, hRlast⟩ := hRends hRne
  let Fwd : List V := subPathFwd P (i_max + 1) w hw2
  have hFwd_len : Fwd.length = w - i_max := by simp [Fwd, subPathFwd_length]
  have hFwd_s : IsSimpleList G Fwd := isSimpleList_subPathFwd hP (i_max + 1) w (by omega) hw2
  let Q'int : List V := ((Q'.drop 1).take (Q'.length - 2)).reverse
  have hQ'int_len : Q'int.length = Q'.length - 2 := by simp [Q'int]; omega
  have hQ'int_out : ∀ x ∈ Q'int, ∀ k : Fin (m + 1), x ≠ P k := by
    intro x hx k
    have hx' := List.mem_reverse.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
    rw [List.getElem_take, List.getElem_drop]
    have hi2 : i < Q'.length - 2 := by simp at hi; omega
    exact hQ'int (1 + i) (by omega) (by omega) k
  have hQ'int_s : IsSimpleList G Q'int := by
    refine ⟨List.nodup_reverse.mpr hQ's.1.drop.take, fun i hi => ?_⟩
    rw [hQ'int_len] at hi
    dsimp only [Q'int]
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_take, List.getElem_take,
        List.getElem_drop, List.getElem_drop]
    have hlen_t : ((Q'.drop 1).take (Q'.length - 2)).length = Q'.length - 2 := by simp; omega
    have := (hQ's.2 (1 + (Q'.length - 2 - 1 - (i + 1))) (by omega)).symm
    convert this using 2 <;> omega
  have hRFwd_disj : ∀ x ∈ R, x ∉ Fwd := by
    intro x hx1 hx2
    obtain ⟨k₁, hk₁, rfl⟩ := hRsub x hx1
    obtain ⟨k₂, hk₂, _, heq⟩ := (mem_subPathFwd_iff hP.1 (i_max + 1) w (by omega) hw2 (P k₁)).mp hx2
    have := congrArg Fin.val (hP.1 heq); omega
  have hRFwd_s : IsSimpleList G (R ++ Fwd) := by
    refine isSimpleList_append R Fwd hRs hFwd_s hRFwd_disj ?_
    intro _ _
    rw [hRlast, subPathFwd_getElem P (i_max + 1) w (by omega) hw2]
    have h1 : (⟨i_max + 1 + 0, by omega⟩ : Fin (m + 1)) = ⟨i_max + 1, by omega⟩ := Fin.ext (by dsimp)
    rw [h1]; exact hadj_a
  have hdisj_q : ∀ x ∈ R ++ Fwd, x ∉ Q'int := by
    intro x hx1 hx2
    rcases List.mem_append.mp hx1 with hR1 | hF1
    · obtain ⟨k, _, rfl⟩ := hRsub x hR1; exact hQ'int_out (P k) hx2 k rfl
    · obtain ⟨k, _, _, rfl⟩ := (mem_subPathFwd_iff hP.1 (i_max + 1) w (by omega) hw2 x).mp hF1
      exact hQ'int_out (P k) hx2 k rfl
  let L : List V := (R ++ Fwd) ++ Q'int
  have hL_s : IsSimpleList G L := by
    refine isSimpleList_append (R ++ Fwd) Q'int hRFwd_s hQ'int_s hdisj_q ?_
    intro _ hqne
    have h1 : (R ++ Fwd)[(R ++ Fwd).length - 1]'(by rw [List.length_append]; omega) = P ⟨w, by omega⟩ := by
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have heq : (R ++ Fwd).length - 1 - R.length = Fwd.length - 1 := by rw [List.length_append]; omega
      simp only [heq]
      rw [subPathFwd_getElem P (i_max + 1) w (by omega) hw2]
      congr 1; exact Fin.ext (by simp [Fwd, subPathFwd_length]; omega)
    have h2 : Q'int[0]'hqne = Q'[Q'.length - 2]'(by omega) := by
      dsimp only [Q'int]
      rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
      have hlen_t : ((Q'.drop 1).take (Q'.length - 2)).length = Q'.length - 2 := by simp; omega
      congr 1; omega
    rw [h1, h2, ← hQ'last]
    have := (hQ's.2 (Q'.length - 2) (by omega)).symm
    convert this using 2; omega
  have hL_len : 7 ≤ L.length := by
    dsimp only [L]; rw [List.length_append, List.length_append, hFwd_len, hQ'int_len]; omega
  have hL_close : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
    have h0 : L[0]'(by omega) = P ⟨i_max, by omega⟩ := by
      dsimp only [L]
      rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left (by omega)]
      exact hR0
    rw [h0]
    by_cases hQ'0_len : Q'int.length = 0
    · dsimp only [L]
      rw [List.getElem_append_left (by simp only [List.length_append, hQ'0_len]; omega)]
      have heq : ((R ++ Fwd) ++ Q'int).length - 1 = (R ++ Fwd).length - 1 := by
        rw [List.length_append, hQ'0_len]; omega
      simp only [heq]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have heq2 : (R ++ Fwd).length - 1 - R.length = Fwd.length - 1 := by rw [List.length_append]; omega
      simp only [heq2]
      rw [subPathFwd_getElem P (i_max + 1) w (by omega) hw2]
      have h1 : (⟨i_max + 1 + (Fwd.length - 1), by omega⟩ : Fin (m + 1)) = ⟨w, by omega⟩ :=
        Fin.ext (by simp [Fwd, subPathFwd_length]; omega)
      rw [h1]
      have hQ'len2 : Q'.length = 2 := by omega
      have hadj := (hQ's.2 0 (by omega)).symm
      have hQ'0' : Q'[0]'(by omega) = P ⟨i_max, by omega⟩ := by rw [hQ'0]; exact congrArg P (Fin.ext hu_eq)
      have hQ'1' : Q'[1]'(by omega) = P ⟨w, by omega⟩ := by
        have : Q'[Q'.length - 1]'(by omega) = Q'[1]'(by omega) := by congr 1; omega
        rw [← this, hQ'last]
      rwa [hQ'0', hQ'1'] at hadj
    · dsimp only [L]
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      have heq : ((R ++ Fwd) ++ Q'int).length - 1 - (R ++ Fwd).length = Q'int.length - 1 := by
        rw [List.length_append]; omega
      simp only [heq]
      have h1 : Q'int[Q'int.length - 1]'(by omega) = Q'[1]'(by omega) := by
        dsimp only [Q'int]
        rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
        have hlen_t : ((Q'.drop 1).take (Q'.length - 2)).length = Q'.length - 2 := by simp; omega
        congr 1; rw [List.length_reverse, hlen_t]; omega
      rw [h1]
      have hadj := (hQ's.2 0 (by omega)).symm
      have hQ'0' : Q'[0]'(by omega) = P ⟨i_max, by omega⟩ := by rw [hQ'0]; exact congrArg P (Fin.ext hu_eq)
      rwa [hQ'0'] at hadj
  exact ⟨L.length, _, hL_len, isSimpleCycle_of_list L (by omega) hL_s.1 hL_s.2 hL_close⟩

/-! ### Parte 4: `α`-desintegración y Teorema de Kopylov (1977) para `c = 6` (`N ≥ 7`) -/

/-- Número de aristas inducidas en un subconjunto `H : Finset V` (como el doble de aristas sobre 2). -/
noncomputable def inducedDoubleEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset V) : ℕ :=
  ∑ v ∈ H, (G.neighborFinset v ∩ H).card

lemma inducedDoubleEdges_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    inducedDoubleEdges G Finset.univ = 2 * G.edgeSet.ncard := by
  unfold inducedDoubleEdges
  have h1 : ∀ v : V, (G.neighborFinset v ∩ Finset.univ).card = G.degree v := by
    intro v; rw [Finset.inter_univ, card_neighborFinset_eq_degree]
  simp_rw [h1]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset]
  simp [edgeFinset]

lemma inducedDoubleEdges_le_clique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset V) :
    inducedDoubleEdges G H ≤ H.card * (H.card - 1) := by
  unfold inducedDoubleEdges
  calc ∑ v ∈ H, (G.neighborFinset v ∩ H).card
      ≤ ∑ _v ∈ H, (H.card - 1) := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hsub : G.neighborFinset v ∩ H ⊆ H.erase v := by
          intro w hw
          have hadj : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1
          exact Finset.mem_erase.mpr ⟨hadj.ne.symm, (Finset.mem_inter.mp hw).2⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv])
    _ = H.card * (H.card - 1) := by simp

lemma inducedDoubleEdges_erase {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : Finset V)
    {v : V} (hv : v ∈ H) :
    inducedDoubleEdges G H = inducedDoubleEdges G (H.erase v) + 2 * (G.neighborFinset v ∩ H).card := by
  unfold inducedDoubleEdges
  rw [← Finset.add_sum_erase H _ hv]
  have hsum : ∑ w ∈ H.erase v, (G.neighborFinset w ∩ H).card =
      ∑ w ∈ H.erase v, ((G.neighborFinset w ∩ H.erase v).card + if G.Adj v w then 1 else 0) := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have hwne : w ≠ v := (Finset.mem_erase.mp hw).1
    by_cases hadj : G.Adj v w
    · rw [if_pos hadj]
      have hins : G.neighborFinset w ∩ H = insert v (G.neighborFinset w ∩ H.erase v) := by
        ext u; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; by_cases huv : u = v; exact Or.inl huv; exact Or.inr ⟨h1, huv, h2⟩
        · rintro (rfl | ⟨h1, _, h2⟩); exact ⟨hadj.symm, hv⟩; exact ⟨h1, h2⟩
      rw [hins, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hadj]
      have heq : G.neighborFinset w ∩ H = G.neighborFinset w ∩ H.erase v := by
        ext u; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun huv => hadj (huv ▸ h1.symm), h2⟩
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      rw [heq]; omega
  rw [hsum, Finset.sum_add_distrib]
  have hcnt : ∑ w ∈ H.erase v, (if G.Adj v w then 1 else 0) = (G.neighborFinset v ∩ H).card := by
    rw [← Finset.card_filter]; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1.ne.symm, h2⟩, h1⟩⟩
  rw [hcnt]; omega

/-- **`α`-desintegración general:** dado `G` y un conjunto `U : Finset V`, borrando iterativamente
    vértices de grado `≤ α` dentro de `U` se obtiene `H ⊆ U` con grado mínimo `≥ α + 1` en `H`
    (o `H = ∅`), y `inducedDoubleEdges G U ≤ inducedDoubleEdges G H + 2 * α * (|U| - |H|)`
    (y si `H = ∅` y `α ≤ |U|`, `inducedDoubleEdges G U ≤ α * (α - 1) + 2 * α * (|U| - α)`). -/
lemma alpha_disintegration {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℕ) :
    ∀ (k : ℕ) (U : Finset V), U.card = k →
    ∃ H : Finset V, H ⊆ U ∧
      (∀ v ∈ H, α + 1 ≤ (G.neighborFinset v ∩ H).card) ∧
      inducedDoubleEdges G U ≤ inducedDoubleEdges G H + 2 * α * (U.card - H.card) ∧
      (H = ∅ → α ≤ U.card → inducedDoubleEdges G U ≤ α * (α - 1) + 2 * α * (U.card - α)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hUk
    by_cases hlow : ∃ v ∈ U, (G.neighborFinset v ∩ U).card ≤ α
    · obtain ⟨v, hvU, hvdeg⟩ := hlow
      have hcard_er : (U.erase v).card = k - 1 := by rw [Finset.card_erase_of_mem hvU, hUk]
      have hk_pos : 0 < k := by rw [← hUk]; exact Finset.card_pos.mpr ⟨v, hvU⟩
      obtain ⟨H, hHU, hHdeg, hHedge, hHempty⟩ := ih (k - 1) (by omega) (U.erase v) hcard_er
      have her := inducedDoubleEdges_erase G U hvU
      have hHle : H.card ≤ (U.erase v).card := Finset.card_le_card hHU
      have hUer : (U.erase v).card + 1 = U.card := by rw [Finset.card_erase_of_mem hvU]; omega
      refine ⟨H, hHU.trans (Finset.erase_subset v U), hHdeg, ?_, ?_⟩
      · have : U.card - H.card = ((U.erase v).card - H.card) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
        omega
      · intro hHe hαU
        by_cases hαer : α ≤ (U.erase v).card
        · have h1 := hHempty hHe hαer
          have : U.card - α = ((U.erase v).card - α) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]; omega
        · -- `U.card = α`!
          have hUα : U.card = α := by omega
          have := inducedDoubleEdges_le_clique G U
          rw [hUα] at this ⊢; simp; exact this
    · push Not at hlow
      refine ⟨U, Finset.Subset.refl U, fun v hv => hlow v hv, by simp, ?_⟩
      intro hUe hαU
      rw [hUe] at hαU ⊢; simp [inducedDoubleEdges]

/-- Si `H ⊆ univ` es un clique de tamaño `≥ 6` en un grafo 2-conexo `G` en `N ≥ 7` vértices,
    entonces `G` contiene un ciclo simple de longitud `≥ 7`. -/
lemma cycle_ge7_of_clique6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) (hN7 : 7 ≤ Fintype.card V)
    (H : Finset V) (hH6 : 6 ≤ H.card)
    (hclique : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) :
    ∃ (c : ℕ) (C : Fin c → V), 7 ≤ c ∧ Cycles.IsSimpleCycle G c C := by
  by_cases hH7 : 7 ≤ H.card
  · -- `H` ya contiene un `K_7`, luego un `C_7` directo!
    have hL : (H.toList).length = H.card := Finset.length_toList H
    let L := H.toList.take 7
    have hLlen : L.length = 7 := by simp [L, hL]; omega
    have hLnd : L.Nodup := (Finset.nodup_toList H).take
    have hLmem : ∀ x ∈ L, x ∈ H := fun x hx => (Finset.mem_toList.mp (List.mem_of_mem_take hx))
    have hLadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1] := by
      intro i hi
      apply hclique _ (hLmem _ (List.getElem_mem _)) _ (hLmem _ (List.getElem_mem _))
      intro heq; have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
    have hLc : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      apply hclique _ (hLmem _ (List.getElem_mem _)) _ (hLmem _ (List.getElem_mem _))
      intro heq; have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
    exact ⟨L.length, _, by omega, isSimpleCycle_of_list L (by omega) hLnd hLadj hLc⟩
  · -- `H.card = 6` y existe `w ∉ H` (pues `N ≥ 7`).
    have hH_eq6 : H.card = 6 := by omega
    have hne : (Hᶜ : Finset V).Nonempty := by
      have := Finset.card_compl_add_card H; exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hwC⟩ := hne
    have hw_notH : w ∉ H := Finset.mem_compl.mp hwC
    -- Tomamos el ordenamiento `P : Fin 6 → V` de `H`. Por 2-conexidad, construimos un camino simple
    -- desde `w` hasta `H`, luego borrando su punto de llegada `a ∈ H` obtenemos otro camino de `w` a `b ∈ H \ {a}`!
    -- Más sencillo aún: `H` es un `K_6`, así que en `G` existe un camino `Q` (de longitud `≥ 2`, `Q.length ≥ 3`)
    -- con `Q[0] = a ∈ H`, `Q.last = b ∈ H` (`a ≠ b`) y todos los internos fuera de `H`!
    -- Prueba (20 líneas): sea `D` el conjunto de vértices alcanzables desde `w` en `G - H`.
    -- `D` tiene al menos 2 vecinos distintos `a, b ∈ H` (si tuviera `≤ 1` vecino `u ∈ H`,
    -- entonces `G - u` desconectaría `w` de cualquier `x ∈ H \ {u}`, contradiciendo 2-conexidad!).
    let Gout := G.induce {x : V | x ∉ H}
    let D : Finset V := Finset.univ.filter (fun x => ∃ hx : x ∉ H, Gout.Reachable ⟨w, hw_notH⟩ ⟨x, hx⟩)
    have hwD : w ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hw_notH, Reachable.refl _⟩⟩
    have hD_out : ∀ x ∈ D, x ∉ H := fun x hx => (Finset.mem_filter.mp hx).2.choose
    let NH : Finset V := H.filter (fun u => ∃ x ∈ D, G.Adj u x)
    have hNH_ge2 : 2 ≤ NH.card := by
      by_contra hlt; push Not at hlt
      -- Existe `u_cut ∈ H` tal que `NH ⊆ {u_cut}` y algún `z ∈ H` con `z ≠ u_cut`.
      have hex_cut : ∃ u_cut ∈ H, ∀ u ∈ NH, u = u_cut := by
        by_cases h0 : NH.card = 0
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
          exact ⟨u, hu, fun v hv => absurd (Finset.card_pos.mpr ⟨v, hv⟩) (by omega)⟩
        · have h1 : NH.card = 1 := by omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          exact ⟨u, (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1,
            fun v hv => Finset.mem_singleton.mp (hu ▸ hv)⟩
      obtain ⟨u_cut, huH, hu_only⟩ := hex_cut
      obtain ⟨z, hzH, hzne⟩ : ∃ z ∈ H, z ≠ u_cut := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huH]; omega : 0 < (H.erase u_cut).card)
        exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
      -- En `G - u_cut`, `w` y `z` están conectados por 2-conexidad!
      have hw_ne : w ≠ u_cut := fun h => hw_notH (h ▸ huH)
      obtain ⟨walk⟩ := (h2c.2 u_cut) ⟨w, hw_ne⟩ ⟨z, hzne⟩
      -- Primer vértice de `walk` que cae en `H`: su predecesor está en `D` y él mismo está en `NH`, luego es `u_cut`!
      have hwalk_hits : ∀ (x y : {u : V | u ≠ u_cut})
          (p : (G.induce {u : V | u ≠ u_cut}).Walk x y),
          x.1 ∈ D → y.1 ∈ H → False := by
        intro x y p
        induction p with
        | nil => intro hxD hyH; exact hD_out _ hxD hyH
        | @cons a b _ hab _ ih =>
          intro haD hyH
          by_cases hbH : b.1 ∈ H
          · have hbNH : b.1 ∈ NH := Finset.mem_filter.mpr ⟨hbH, ⟨a.1, haD, hab.symm⟩⟩
            exact b.2 (hu_only b.1 hbNH)
          · apply ih
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbH, ?_⟩⟩
              obtain ⟨_, hreach_a⟩ := (Finset.mem_filter.mp haD).2
              exact hreach_a.trans (Adj.reachable hab)
            · exact hyH
      exact hwalk_hits ⟨w, hw_ne⟩ ⟨z, hzne⟩ walk hwD hzH
    -- Obtenemos dos vértices distintos `a, b ∈ NH`, luego un camino simple en `D` entre `x_a` y `x_b`!
    obtain ⟨a, haNH, b, hbNH, hab_ne⟩ := Finset.one_lt_card.mp hNH_ge2
    have haH : a ∈ H := (Finset.mem_filter.mp haNH).1
    have hbH : b ∈ H := (Finset.mem_filter.mp hbNH).1
    obtain ⟨xa, hxaD, haxa⟩ := (Finset.mem_filter.mp haNH).2
    obtain ⟨xb, hxbD, hbxb⟩ := (Finset.mem_filter.mp hbNH).2
    obtain ⟨hxa_out, hra⟩ := (Finset.mem_filter.mp hxaD).2
    obtain ⟨hxb_out, hrb⟩ := (Finset.mem_filter.mp hxbD).2
    obtain ⟨wD⟩ := hra.symm.trans hrb
    let pD := wD.toPath
    let Lout : List V := pD.1.support.map Subtype.val
    have hLout_nd : Lout.Nodup := pD.2.support_nodup.map Subtype.val_injective
    have hLout_ne : 1 ≤ Lout.length := by simp [Lout, Walk.length_support]
    have hLout_adj : ∀ (i : ℕ) (hi : i + 1 < Lout.length), G.Adj Lout[i] Lout[i + 1] := by
      intro i hi; simp only [Lout, List.length_map] at hi; simp only [Lout, List.getElem_map]
      exact List.isChain_iff_getElem.mp (Walk.isChain_adj_support pD.1) i hi
    have hLout_0 : Lout[0]'(by omega) = xa := by
      simp only [Lout, List.getElem_map, walk_support_getElem_zero pD.1]
    have hLout_last : Lout[Lout.length - 1]'(by omega) = xb := by
      simp only [Lout, List.getElem_map, List.length_map]
      have hlast : pD.1.support.getLast (Walk.support_ne_nil _) = ⟨xb, hxb_out⟩ := Walk.getLast_support pD.1
      rw [List.getLast_eq_getElem] at hlast
      exact congrArg Subtype.val hlast
    have hLout_disj : ∀ x ∈ Lout, x ∉ H := by
      intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
    -- Construimos el camino hamiltoniano `L_H` en `H` de `b` a `a`: `[b] ++ ((H.erase a).erase b).toList ++ [a]`!
    let Hmid : Finset V := (H.erase a).erase b
    have hHmid_card : Hmid.card = 4 := by
      have hb_er : b ∈ H.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbH⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haH, hH_eq6]
    let LH : List V := b :: (Hmid.toList ++ [a])
    have hLH_len : LH.length = 6 := by simp [LH, Finset.length_toList, hHmid_card]
    have hLH_mem : ∀ x ∈ LH, x ∈ H := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact hbH
      · rcases List.mem_append.mp hx1 with hx2 | hx3
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp hx2)).2).2
        · rw [List.mem_singleton.mp hx3]; exact haH
    have hLH_nd : LH.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hb_in
        rcases List.mem_append.mp hb_in with h1 | h2
        · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h1)).1 rfl
        · exact hab_ne (List.mem_singleton.mp h2).symm
      · rw [List.nodup_append]
        refine ⟨Finset.nodup_toList Hmid, List.nodup_singleton a, ?_⟩
        intro x hx y hy hxy; subst hxy
        rw [List.mem_singleton.mp hy] at hx
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp hx)).2).1 rfl
    have hLH_s : IsSimpleList G LH := by
      refine ⟨hLH_nd, fun i hi => ?_⟩
      apply hclique _ (hLH_mem _ (List.getElem_mem _)) _ (hLH_mem _ (List.getElem_mem _))
      intro heq; have := (List.Nodup.getElem_inj_iff hLH_nd).mp heq; omega
    let L : List V := Lout ++ LH
    have hL_len : 7 ≤ L.length := by dsimp only [L]; rw [List.length_append, hLH_len]; omega
    have hL_s : IsSimpleList G L := by
      refine isSimpleList_append Lout LH ⟨hLout_nd, hLout_adj⟩ hLH_s (fun x hx h2 => hLout_disj x hx (hLH_mem x h2)) ?_
      intro _ _
      rw [hLout_last]
      have : LH[0]'(by omega) = b := rfl
      rw [this]; exact hbxb.symm
    have hL_close : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      have h0 : L[0]'(by omega) = xa := by
        dsimp only [L]; rw [List.getElem_append_left (by omega)]; exact hLout_0
      have hlast : L[L.length - 1]'(by omega) = a := by
        dsimp only [L]; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
        have heq : (Lout ++ LH).length - 1 - Lout.length = LH.length - 1 := by rw [List.length_append]; omega
        simp only [heq]
        have hlast_eq : LH.getLast (by simp [LH]) = a := by simp [LH]
        rw [List.getLast_eq_getElem] at hlast_eq; exact hlast_eq
      rw [h0, hlast]; exact haxa
    exact ⟨L.length, _, hL_len, isSimpleCycle_of_list L (by omega) hL_s.1 hL_s.2 hL_close⟩

/-- **Teorema de Kopylov (1977) para `c = 6` (`kopylov_2connected_no_C7`, para todo `N ≥ 7`):**
    Todo grafo simple 2-conexo `G` en `N ≥ 7` vértices sin ciclos simples de longitud `≥ 7`
    satisface `2 * e(G) ≤ 6 * N - 12` (es decir `e(G) ≤ 3 * N - 6`). -/
theorem kopylov_2connected_no_C7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) (hN7 : 7 ≤ Fintype.card V)
    (hno7 : ∀ (c : ℕ) (C : Fin c → V), Cycles.IsSimpleCycle G c C → c ≤ 6) :
    2 * G.edgeSet.ncard ≤ 6 * Fintype.card V - 12 := by
  -- 1) Tomamos una supergrafía `G* ≥ G` maximal en aristas entre los grafos sin `C_{≥ 7}`!
  let validEdges : Finset ℕ := (Finset.range (Fintype.card V * Fintype.card V + 1)).filter (fun e =>
    ∃ G' : SimpleGraph V, G ≤ G' ∧
      (∀ (c : ℕ) (C : Fin c → V), Cycles.IsSimpleCycle G' c C → c ≤ 6) ∧
      G'.edgeSet.ncard = e)
  have hvalid_ne : validEdges.Nonempty := by
    refine ⟨G.edgeSet.ncard, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨G, le_rfl, hno7, rfl⟩⟩⟩
    have hle := inducedDoubleEdges_le_clique G Finset.univ
    rw [inducedDoubleEdges_univ, Finset.card_univ] at hle
    have hle2 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  obtain ⟨emax, hemax_mem, hemax_ge⟩ := Finset.exists_max_image validEdges id hvalid_ne
  obtain ⟨Gs, hG_le_Gs, hGs_no7, hGs_edges⟩ := (Finset.mem_filter.mp hemax_mem).2
  have hG_edges_le : G.edgeSet.ncard ≤ Gs.edgeSet.ncard := by
    have hsub : G.edgeFinset ⊆ Gs.edgeFinset := fun e he =>
      SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hG_le_Gs (SimpleGraph.mem_edgeFinset.mp he))
    have hle := Finset.card_le_card hsub
    have heq1 : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
    have heq2 : Gs.edgeFinset.card = Gs.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
    omega
  have hGs_2c : IsTwoConnected Gs := by
    refine ⟨h2c.1, fun v => ?_⟩
    exact { preconnected := fun x y => by
              obtain ⟨w⟩ := (h2c.2 v) x y
              exact ⟨w.map (Hom.ofLE (fun _ _ hab => hG_le_Gs hab :
                G.induce {u : V | u ≠ v} ≤ Gs.induce {u : V | u ≠ v}))⟩
            nonempty := (h2c.2 v).nonempty }
  -- `Gs` es 7-cerrado: entre cualesquiera dos vértices no adyacentes `x ≠ y`, existe un camino
  -- simple en `Gs` de longitud `≥ 6`!
  have hGs_closed : ∀ x y : V, x ≠ y → ¬ Gs.Adj x y →
      ∃ (m : ℕ) (P : Fin (m + 1) → V), 6 ≤ m ∧ IsSPath Gs m P ∧
        P ⟨0, by omega⟩ = x ∧ P ⟨m, by omega⟩ = y := by
    intro x y hxy hnotadj
    let Gs' : SimpleGraph V := Gs ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    have hle' : Gs ≤ Gs' := le_sup_left
    have hstrict : Gs.edgeSet.ncard < Gs'.edgeSet.ncard := by
      have hsub : Gs.edgeFinset ⊂ Gs'.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle' (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(x, y) ∈ Gs'.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset]
          exact Or.inr ⟨Set.mem_singleton _, hxy⟩
        rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
        exact hnotadj hmem
      have hlt := Finset.card_lt_card hsub
      have heq1 : Gs.edgeFinset.card = Gs.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
      have heq2 : Gs'.edgeFinset.card = Gs'.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
      omega
    -- Como `Gs'` tiene más aristas que `Gs`, debe contener un ciclo de longitud `≥ 7`!
    have hex_c7 : ∃ (c : ℕ) (C : Fin c → V), 7 ≤ c ∧ Cycles.IsSimpleCycle Gs' c C := by
      by_contra hno
      push Not at hno
      have hmem' : Gs'.edgeSet.ncard ∈ validEdges := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨Gs', hG_le_Gs.trans hle', fun c C hC => by
          by_contra hgt; exact hno c C (by omega) hC, rfl⟩⟩
        have hle := inducedDoubleEdges_le_clique Gs' Finset.univ
        rw [inducedDoubleEdges_univ, Finset.card_univ] at hle
        have hle2 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      have := hemax_ge Gs'.edgeSet.ncard hmem'; simp at this; omega
    obtain ⟨c, C, hc7, hC⟩ := hex_c7
    -- El ciclo `C` en `Gs'` debe usar la nueva arista `s(x, y)` (pues `Gs` no tiene `C_{≥ 7}`).
    have huses_xy : ∃ i : Fin c,
        (C i = x ∧ C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ = y) ∨
        (C i = y ∧ C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ = x) := by
      by_contra hno
      push Not at hno
      have hC_Gs : Cycles.IsSimpleCycle Gs c C := by
        refine ⟨hC.1, hC.2.1, fun i => ?_⟩
        rcases hC.2.2 i with hGs_adj | ⟨hmem_s, _⟩
        · exact hGs_adj
        · simp only [Sym2.toRel_prop, Set.mem_singleton_iff, Sym2.eq_iff] at hmem_s
          rcases hmem_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h2 ((hno i).1 h1)
          · exact absurd h2 ((hno i).2 h1)
      have := hGs_no7 c C hC_Gs; omega
    obtain ⟨i₀, hi₀⟩ := huses_xy
    -- Al abrir el ciclo `C` quitando la arista `i₀ → i₀ + 1`, obtenemos un camino en `Gs` de longitud `c - 1 ≥ 6`!
    have hall_other : ∀ j : Fin c, j ≠ i₀ → Gs.Adj (C j) (C ⟨(j.1 + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
      intro j hj
      rcases hC.2.2 j with hGs_adj | ⟨hmem_s, _⟩
      · exact hGs_adj
      · exfalso
        simp only [Sym2.toRel_prop, Set.mem_singleton_iff, Sym2.eq_iff] at hmem_s
        -- Como `C` es inyectiva y `c ≥ 7`, solo un índice puede tener arista `{x, y}`!
        rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmem_s with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hj (hC.2.1 (h3.trans h1.symm))
        · have hj1 := hC.2.1 (h3.trans h2.symm)
          have hj2 := hC.2.1 (h4.trans h1.symm)
          have hv1 := congrArg Fin.val hj1; have hv2 := congrArg Fin.val hj2; dsimp at hv1 hv2
          have : (i₀.1 + 2) % c = i₀.1 := by
            rw [show i₀.1 + 2 = (i₀.1 + 1) + 1 by omega, ← Nat.mod_add_mod, ← hv1, hv2]
          by_cases hlt : i₀.1 + 2 < c
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        · have hj1 := hC.2.1 (h3.trans h2.symm)
          have hj2 := hC.2.1 (h4.trans h1.symm)
          have hv1 := congrArg Fin.val hj1; have hv2 := congrArg Fin.val hj2; dsimp at hv1 hv2
          have : (i₀.1 + 2) % c = i₀.1 := by
            rw [show i₀.1 + 2 = (i₀.1 + 1) + 1 by omega, ← Nat.mod_add_mod, ← hv1, hv2]
          by_cases hlt : i₀.1 + 2 < c
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        · exact hj (hC.2.1 (h3.trans h1.symm))
    -- Camino `P_fwd t = C ((i₀ + 1 + t) % c)` de `C (i₀ + 1)` a `C i₀` (longitud `c - 1 ≥ 6`)!
    let Pfwd : Fin c → V := fun t => C ⟨(i₀.1 + 1 + t.1) % c, Nat.mod_lt _ (by omega)⟩
    have hPfwd : IsSPath Gs (c - 1) (fun t : Fin (c - 1 + 1) => Pfwd ⟨t.1, by omega⟩) := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hv := congrArg Fin.val (hC.2.1 hab); dsimp [Pfwd] at hv
        set s := (i₀.1 + 1) % c
        have hs : s < c := Nat.mod_lt _ (by omega)
        have hv' : (s + a.1) % c = (s + b.1) % c := by
          dsimp [s]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hv
        by_cases ha : s + a.1 < c <;> by_cases hb : s + b.1 < c
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv'; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv'; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv'; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv'; exact Fin.ext (by omega)
      · intro t
        let j : Fin c := ⟨(i₀.1 + 1 + t.1) % c, Nat.mod_lt _ (by omega)⟩
        have hj_ne : j ≠ i₀ := by
          intro h; have hv := congrArg Fin.val h; dsimp [j] at hv
          have h1 : (i₀.1 + (1 + t.1)) % c = i₀.1 := by simpa only [Nat.add_assoc] using hv
          by_cases hlt : i₀.1 + (1 + t.1) < c
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hadj := hall_other j hj_ne
        convert hadj using 2
        congr 1; apply Fin.ext; dsimp [Pfwd, j]; rw [Nat.mod_add_mod, ← Nat.add_assoc]
    have hPfwd_0 : Pfwd ⟨0, by omega⟩ = C ⟨(i₀.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ := by
      simp [Pfwd]
    have hPfwd_last : Pfwd ⟨c - 1, by omega⟩ = C i₀ := by
      dsimp only [Pfwd]; congr 1; apply Fin.ext; dsimp
      have : i₀.1 + 1 + (c - 1) = i₀.1 + c := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- `C i₀ = x`, `C (i₀ + 1) = y`: invertimos `Pfwd`!
      refine ⟨c - 1, fun t => Pfwd ⟨c - 1 - t.1, by omega⟩, by omega, isSPath_reverse hPfwd, ?_, ?_⟩
      · simpa [hPfwd_last] using h1
      · have : c - 1 - (c - 1) = 0 := by omega
        simpa [this, hPfwd_0] using h2
    · -- `C i₀ = y`, `C (i₀ + 1) = x`: usamos `Pfwd` directamente!
      refine ⟨c - 1, fun t => Pfwd ⟨t.1, by omega⟩, by omega, hPfwd, ?_, ?_⟩
      · simpa [hPfwd_0] using h2
      · simpa [hPfwd_last] using h1
  -- Lema auxiliar: si `X ⊆ Y` en `Gs`, cada `x ∈ X` tiene grado `≥ dx` en `X`, cada `y ∈ Y` tiene
  -- grado `≥ dy` en `Y` con `dx ≥ 4`, `dy ≥ 3`, entonces no puede existir ninguna no-arista `x ∈ X, y ∈ Y`!
  have no_nonedge_pair : ∀ (X Y : Finset V), X ⊆ Y →
      (∀ x ∈ X, 4 ≤ (Gs.neighborFinset x ∩ X).card) →
      (∀ y ∈ Y, 3 ≤ (Gs.neighborFinset y ∩ Y).card) →
      ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → Gs.Adj x y := by
    intro X Y hXY hXdeg hYdeg
    by_contra hbad
    push Not at hbad
    -- Elegimos un camino simple `P` de longitud máxima entre pares no adyacentes `(x, y) ∈ X × Y`!
    let lens : Finset ℕ := (Finset.range (Fintype.card V)).filter (fun m =>
      ∃ (P : Fin (m + 1) → V), 6 ≤ m ∧ IsSPath Gs m P ∧
        P ⟨0, by omega⟩ ∈ X ∧ P ⟨m, by omega⟩ ∈ Y ∧ ¬ Gs.Adj (P ⟨0, by omega⟩) (P ⟨m, by omega⟩))
    have hlens_ne : lens.Nonempty := by
      obtain ⟨x, hxX, y, hyY, hxy, hnot⟩ := hbad
      obtain ⟨m, P, hm6, hP, hP0, hPm⟩ := hGs_closed x y hxy hnot
      have hmlt : m < Fintype.card V := by
        have := Fintype.card_le_of_injective P hP.1; rw [Fintype.card_fin] at this; omega
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, ⟨P, hm6, hP, hP0 ▸ hxX, hPm ▸ hyY,
        by rwa [hP0, hPm]⟩⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image lens id hlens_ne
    obtain ⟨P, hm6, hP, hxX, hyY, hxy_not⟩ := (Finset.mem_filter.mp hm_mem).2
    -- Todo vecino de `P 0` en `X` pertenece a `im(P)` (si no, `x' - P 0 - ... - P m` o cierra `C_{≥ 7}` o alarga `P`).
    have hX_inP : Gs.neighborFinset (P ⟨0, by omega⟩) ∩ X ⊆ Finset.univ.image P := by
      intro x' hx'
      by_contra hx'_not
      have hx'_adj : Gs.Adj (P ⟨0, by omega⟩) x' := (mem_neighborFinset Gs _ _).mp (Finset.mem_inter.mp hx').1
      have hx'_inX : x' ∈ X := (Finset.mem_inter.mp hx').2
      have hx'_ne : ∀ i : Fin (m + 1), P i ≠ x' := fun i hi =>
        hx'_not (hi ▸ Finset.mem_image_of_mem P (Finset.mem_univ i))
      let P' : Fin (m + 2) → V := fun i => if h : i.1 = 0 then x' else P ⟨i.1 - 1, by omega⟩
      have hP' : IsSPath Gs (m + 1) P' := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [P', dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hx'_ne _)
          · simp only [P', dif_neg ha, dif_pos hb] at hab; exact absurd hab (hx'_ne _)
          · simp only [P', dif_neg ha, dif_neg hb] at hab
            have := congrArg Fin.val (hP.1 hab); dsimp at this; exact Fin.ext (by omega)
        · intro i
          by_cases hi : i.1 = 0
          · have h1 : (i.castSucc : Fin (m + 2)).1 = 0 := by simpa using hi
            have h2 : (i.succ : Fin (m + 2)).1 ≠ 0 := by simp
            simp only [P', dif_pos h1, dif_neg h2]
            convert hx'_adj.symm using 2; ext; simp [hi]
          · have h1 : (i.castSucc : Fin (m + 2)).1 ≠ 0 := by simpa using hi
            have h2 : (i.succ : Fin (m + 2)).1 ≠ 0 := by simp
            simp only [P', dif_neg h1, dif_neg h2]
            convert hP.2 ⟨i.1 - 1, by omega⟩ using 2 <;> (ext; simp; try omega)
      by_cases hclose : Gs.Adj x' (P ⟨m, by omega⟩)
      · -- Ciclo de longitud `m + 2 ≥ 8`!
        let L := subPathFwd P' 0 (m + 1) (le_refl _)
        have hLs := isSimpleList_subPathFwd hP' 0 (m + 1) (by omega) (le_refl _)
        have hLlen : L.length = m + 2 := by simp [L, subPathFwd_length]
        have hLc : Gs.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
          dsimp only [L]
          rw [subPathFwd_getElem P' 0 (m + 1) (by omega) (le_refl _) _ (by rw [subPathFwd_length]; omega),
              subPathFwd_getElem P' 0 (m + 1) (by omega) (le_refl _) 0 (by rw [subPathFwd_length]; omega)]
          have h1 : P' ⟨0 + ((subPathFwd P' 0 (m + 1) (le_refl _)).length - 1), by rw [subPathFwd_length]; omega⟩ =
              P ⟨m, by omega⟩ := by
            simp only [P', dif_neg (by rw [subPathFwd_length]; omega : ¬ 0 + ((subPathFwd P' 0 (m + 1) (le_refl _)).length - 1) = 0)]
            congr 1; exact Fin.ext (by simp [subPathFwd_length])
          have h2 : P' ⟨0 + 0, by omega⟩ = x' := by simp [P']
          rw [h1, h2]; exact hclose.symm
        have := hGs_no7 L.length _ (isSimpleCycle_of_list L (by omega) hLs.1 hLs.2 hLc); omega
      · -- Camino más largo entre `x' ∈ X` y `P m ∈ Y` no adyacentes!
        have hm1_lt : m + 1 < Fintype.card V := by
          have := Fintype.card_le_of_injective P' hP'.1; rw [Fintype.card_fin] at this; omega
        have hP'0 : P' ⟨0, by omega⟩ = x' := by simp [P']
        have hP'last : P' ⟨m + 1, by omega⟩ = P ⟨m, by omega⟩ := by
          simp only [P', dif_neg (by omega : ¬ m + 1 = 0), Nat.add_sub_cancel]
        have hmem' : m + 1 ∈ lens := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hm1_lt, ⟨P', by omega, hP', hP'0 ▸ hx'_inX, hP'last ▸ hyY,
            by rwa [hP'0, hP'last]⟩⟩
        have := hm_max (m + 1) hmem'; simp at this
    -- Análogamente, todo vecino de `P m` en `Y` pertenece a `im(P)`!
    have hY_inP : Gs.neighborFinset (P ⟨m, by omega⟩) ∩ Y ⊆ Finset.univ.image P := by
      intro y' hy'
      by_contra hy'_not
      have hy'_adj : Gs.Adj (P ⟨m, by omega⟩) y' := (mem_neighborFinset Gs _ _).mp (Finset.mem_inter.mp hy').1
      have hy'_inY : y' ∈ Y := (Finset.mem_inter.mp hy').2
      have hy'_ne : ∀ i : Fin (m + 1), P i ≠ y' := fun i hi =>
        hy'_not (hi ▸ Finset.mem_image_of_mem P (Finset.mem_univ i))
      let P' : Fin (m + 2) → V := fun i => if h : i.1 ≤ m then P ⟨i.1, by omega⟩ else y'
      have hP' : IsSPath Gs (m + 1) P' := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
          · simp only [P', dif_pos ha, dif_pos hb] at hab
            have := congrArg Fin.val (hP.1 hab); dsimp at this; exact Fin.ext this
          · simp only [P', dif_pos ha, dif_neg hb] at hab; exact absurd hab (hy'_ne _)
          · simp only [P', dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (hy'_ne _)
          · exact Fin.ext (by omega)
        · intro i
          by_cases hi : i.1 < m
          · have h1 : (i.castSucc : Fin (m + 2)).1 ≤ m := by simp; omega
            have h2 : (i.succ : Fin (m + 2)).1 ≤ m := by simp; omega
            simp only [P', dif_pos h1, dif_pos h2]; exact hP.2 ⟨i.1, hi⟩
          · have h1 : (i.castSucc : Fin (m + 2)).1 ≤ m := by simp; omega
            have h2 : ¬ (i.succ : Fin (m + 2)).1 ≤ m := by simp; omega
            simp only [P', dif_pos h1, dif_neg h2]
            convert hy'_adj using 2; ext; simp; omega
      by_cases hclose : Gs.Adj (P ⟨0, by omega⟩) y'
      · let L := subPathFwd P' 0 (m + 1) (le_refl _)
        have hLs := isSimpleList_subPathFwd hP' 0 (m + 1) (by omega) (le_refl _)
        have hLlen : L.length = m + 2 := by simp [L, subPathFwd_length]
        have hLc : Gs.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
          dsimp only [L]
          rw [subPathFwd_getElem P' 0 (m + 1) (by omega) (le_refl _) _ (by rw [subPathFwd_length]; omega),
              subPathFwd_getElem P' 0 (m + 1) (by omega) (le_refl _) 0 (by rw [subPathFwd_length]; omega)]
          have h1 : P' ⟨0 + ((subPathFwd P' 0 (m + 1) (le_refl _)).length - 1), by rw [subPathFwd_length]; omega⟩ = y' := by
            simp only [P', dif_neg (by rw [subPathFwd_length]; omega : ¬ 0 + ((subPathFwd P' 0 (m + 1) (le_refl _)).length - 1) ≤ m)]
          have h2 : P' ⟨0 + 0, by omega⟩ = P ⟨0, by omega⟩ := by
            simp only [P', dif_pos (by omega : 0 + 0 ≤ m)]
          rw [h1, h2]; exact hclose.symm
        have := hGs_no7 L.length _ (isSimpleCycle_of_list L (by omega) hLs.1 hLs.2 hLc); omega
      · have hm1_lt : m + 1 < Fintype.card V := by
          have := Fintype.card_le_of_injective P' hP'.1; rw [Fintype.card_fin] at this; omega
        have hP'0 : P' ⟨0, by omega⟩ = P ⟨0, by omega⟩ := by simp [P']
        have hP'last : P' ⟨m + 1, by omega⟩ = y' := by simp [P']
        have hmem' : m + 1 ∈ lens := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hm1_lt, ⟨P', by omega, hP', hP'0 ▸ hxX, hP'last ▸ hy'_inY,
            by rwa [hP'0, hP'last]⟩⟩
        have := hm_max (m + 1) hmem'; simp at this
    -- Ahora aplicamos `kopylov_path_cycle_7` con `A` (vecinos de `P 0` en `P`) y `B` (vecinos de `P m` en `P`)!
    let A : Finset ℕ := (Finset.range (m + 1)).filter (fun i =>
      ∃ hi : i < m + 1, 1 ≤ i ∧ Gs.Adj (P ⟨0, by omega⟩) (P ⟨i, hi⟩))
    let B : Finset ℕ := (Finset.range m).filter (fun j =>
      ∃ hj : j < m, Gs.Adj (P ⟨m, by omega⟩) (P ⟨j, by omega⟩))
    have hA_card : 4 ≤ A.card := by
      have hsub : Gs.neighborFinset (P ⟨0, by omega⟩) ∩ X ⊆ A.image (fun i => if h : i < m + 1 then P ⟨i, h⟩ else P ⟨0, by omega⟩) := by
        intro z hz
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hX_inP hz)
        have hadj : Gs.Adj (P ⟨0, by omega⟩) (P k) := (mem_neighborFinset Gs _ _).mp (Finset.mem_inter.mp hz).1
        have hk_pos : 1 ≤ k.1 := by
          by_contra h0; have : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this] at hadj; exact hadj.ne rfl
        refine Finset.mem_image.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, ⟨k.2, hk_pos, hadj⟩⟩, ?_⟩
        simp [dif_pos k.2]
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have := hXdeg (P ⟨0, by omega⟩) hxX; omega
    have hB_card : 3 ≤ B.card := by
      have hsub : Gs.neighborFinset (P ⟨m, by omega⟩) ∩ Y ⊆ B.image (fun j => if h : j < m + 1 then P ⟨j, h⟩ else P ⟨0, by omega⟩) := by
        intro z hz
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hY_inP hz)
        have hadj : Gs.Adj (P ⟨m, by omega⟩) (P k) := (mem_neighborFinset Gs _ _).mp (Finset.mem_inter.mp hz).1
        have hk_lt : k.1 < m := by
          by_contra hge; have : k = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this] at hadj; exact hadj.ne rfl
        refine Finset.mem_image.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ⟨hk_lt, hadj⟩⟩, ?_⟩
        simp [dif_pos k.2]
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have := hYdeg (P ⟨m, by omega⟩) hyY; omega
    obtain ⟨c, C, hc7, hC⟩ := kopylov_path_cycle_7 hGs_2c hm6 hP A B
      (fun i hi => by
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hi).2; exact ⟨h2, by omega, h3⟩)
      (fun j hj => (Finset.mem_filter.mp hj).2)
      hA_card hB_card
    have := hGs_no7 c C hC; omega
  -- 2) Aplicamos 3-desintegración a `Gs`!
  obtain ⟨H, _, hHdeg, hHedge, hHempty⟩ := alpha_disintegration Gs 3 (Fintype.card V) Finset.univ rfl
  rw [inducedDoubleEdges_univ, Finset.card_univ] at hHedge hHempty
  by_cases hHe : H = ∅
  · have := hHempty hHe (by omega); omega
  -- `H` es no vacío, luego es un clique (`no_nonedge_pair H H`)!
  have hH_clique : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → Gs.Adj x y :=
    no_nonedge_pair H H (Finset.Subset.refl H) hHdeg (fun y hy => by have := hHdeg y hy; omega)
  have hH_ge5 : 5 ≤ H.card := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hHe
    have h1 := hHdeg v hv
    have hsub : Gs.neighborFinset v ∩ H ⊆ H.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset Gs v w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hv] at h2; omega
  have hH_le5 : H.card ≤ 5 := by
    by_contra h6; push Not at h6
    obtain ⟨c, C, hc7, hC⟩ := cycle_ge7_of_clique6 hGs_2c hN7 H h6 hH_clique
    have := hGs_no7 c C hC; omega
  have hH_eq5 : H.card = 5 := by omega
  -- 3) Aplicamos 2-desintegración a `Gs`: como `H` tiene grado mínimo 4 ≥ 3, `H ⊆ H'`.
  --    Si `H' ≠ H`, algún `y ∈ H' \ H` tendría una no-arista hacia `H` (pues si fuera adyacente a
  --    todo `H`, `insert y H` sería un `K_6`, contradicción por `cycle_ge7_of_clique6`),
  --    contradiciendo `no_nonedge_pair H H'`!
  obtain ⟨H', _, hH'deg, hH'edge, _⟩ := alpha_disintegration Gs 2 (Fintype.card V) Finset.univ rfl
  rw [inducedDoubleEdges_univ, Finset.card_univ] at hH'edge
  -- Definimos `Y = H ∪ H'`: todo vértice de `Y` tiene grado `≥ 3` en `Y`.
  let Y : Finset V := H ∪ H'
  have hYdeg : ∀ y ∈ Y, 3 ≤ (Gs.neighborFinset y ∩ Y).card := by
    intro y hy
    rcases Finset.mem_union.mp hy with h1 | h2
    · exact le_trans (by have := hHdeg y h1; omega)
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left))
    · exact le_trans (hH'deg y h2)
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right))
  have hH_all_Y : ∀ x ∈ H, ∀ y ∈ Y, x ≠ y → Gs.Adj x y :=
    no_nonedge_pair H Y Finset.subset_union_left hHdeg hYdeg
  have hH'_sub_H : H' ⊆ H := by
    intro y hyH'
    by_contra hy_notH
    let K6 : Finset V := insert y H
    have hK6_card : K6.card = 6 := by rw [Finset.card_insert_of_notMem hy_notH, hH_eq5]
    have hK6_clique : ∀ a ∈ K6, ∀ b ∈ K6, a ≠ b → Gs.Adj a b := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with haeq | haH <;> rcases Finset.mem_insert.mp hb with hbeq | hbH
      · exact absurd (haeq.trans hbeq.symm) hab
      · rw [haeq]; exact (hH_all_Y b hbH y (Finset.mem_union_right _ hyH') (haeq ▸ hab).symm).symm
      · rw [hbeq]; exact hH_all_Y a haH y (Finset.mem_union_right _ hyH') (hbeq ▸ hab)
      · exact hH_clique a haH b hbH hab
    obtain ⟨c, C, hc7, hC⟩ := cycle_ge7_of_clique6 hGs_2c hN7 K6 (by omega) hK6_clique
    have := hGs_no7 c C hC; omega
  have hH'_card_le5 : H'.card ≤ 5 := (Finset.card_le_card hH'_sub_H).trans (by omega)
  have hH'_ed := inducedDoubleEdges_le_clique Gs H'
  -- `2 * e(Gs) ≤ H'.card * (H'.card - 1) + 4 * (N - H'.card) ≤ 20 + 4 * (N - 5) = 4 * N ≤ 6 * N - 12`!
  have hpoly : H'.card * (H'.card - 1) + 4 * (Fintype.card V - H'.card) ≤ 4 * Fintype.card V := by
    have : H'.card * (H'.card - 1) ≤ 4 * H'.card := by
      cases h : H'.card with
      | zero => simp
      | succ t =>
        have ht : t ≤ 4 := by omega
        have hmul : (t + 1) * t ≤ (t + 1) * 4 := Nat.mul_le_mul_left (t + 1) ht
        simp only [Nat.add_sub_cancel]
        omega
    omega
  omega

/-! ### Parte 5: Dirac en 6 vértices y estructura exacta en 11 vértices sin `C_{≥ 7}` -/

/-- **Dirac/Ore en 6 vértices (`dirac_6_hamiltonian`):**
    Todo grafo simple en `6` vértices con `≥ 13` aristas (`2 * e ≥ 26`, es decir `K_6` menos a lo
    sumo `2` aristas) contiene un ciclo hamiltoniano `C_6`. -/
lemma dirac_6_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 6) (hedges : 26 ≤ 2 * G.edgeSet.ncard) :
    ∃ C : Fin 6 → V, Cycles.IsSimpleCycle G 6 C := by
  -- 1) Todo vértice tiene grado `≥ 3` (si `deg v ≤ 2`, borrar `v` deja `≤ 5 * 4 = 20` luego `2e ≤ 24 < 26`).
  have hdeg3 : ∀ v : V, 3 ≤ (G.neighborFinset v).card := by
    intro v
    by_contra hlt; push Not at hlt
    have her := inducedDoubleEdges_erase G Finset.univ (Finset.mem_univ v)
    rw [inducedDoubleEdges_univ, Finset.inter_univ] at her
    have hle := inducedDoubleEdges_le_clique G (Finset.univ.erase v)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at hle
    omega
  -- 2) Tomamos un camino simple de longitud máxima `m` en `G`.
  let valid : Finset ℕ := (Finset.range 6).filter (fun m => ∃ P : Fin (m + 1) → V, IsSPath G m P)
  have h0_mem : 0 ∈ valid := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨fun _ => v0, fun a b _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image valid id ⟨0, h0_mem⟩
  obtain ⟨P, hP⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_lt6 : m < 6 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  -- Todo vecino de `P 0` y de `P m` está en `im(P)` (por maximalidad de `m`).
  have h0_inP : G.neighborFinset (P ⟨0, by omega⟩) ⊆ Finset.univ.image P := by
    intro x hx; by_contra hnot
    have hadj := (mem_neighborFinset G _ _).mp hx
    have hne : ∀ i : Fin (m + 1), P i ≠ x := fun i hi => hnot (hi ▸ Finset.mem_image_of_mem P (Finset.mem_univ i))
    let P' : Fin (m + 2) → V := fun i => if h : i.1 = 0 then x else P ⟨i.1 - 1, by omega⟩
    have hP' : IsSPath G (m + 1) P' := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [P', dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hne _)
        · simp only [P', dif_neg ha, dif_pos hb] at hab; exact absurd hab (hne _)
        · simp only [P', dif_neg ha, dif_neg hb] at hab
          have := congrArg Fin.val (hP.1 hab); dsimp at this; exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.1 = 0
        · have h1 : (i.castSucc : Fin (m + 2)).1 = 0 := by simpa using hi
          have h2 : (i.succ : Fin (m + 2)).1 ≠ 0 := by simp
          simp only [P', dif_pos h1, dif_neg h2]; convert hadj.symm using 2; ext; simp [hi]
        · have h1 : (i.castSucc : Fin (m + 2)).1 ≠ 0 := by simpa using hi
          have h2 : (i.succ : Fin (m + 2)).1 ≠ 0 := by simp
          simp only [P', dif_neg h1, dif_neg h2]
          convert hP.2 ⟨i.1 - 1, by omega⟩ using 2 <;> (ext; simp; try omega)
    have hm1_lt : m + 1 < 6 := by
      have := Fintype.card_le_of_injective P' hP'.1; rw [Fintype.card_fin, hcard] at this; omega
    have := hm_max (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, ⟨P', hP'⟩⟩); simp at this
  have hm_inP : G.neighborFinset (P ⟨m, by omega⟩) ⊆ Finset.univ.image P := by
    intro x hx; by_contra hnot
    have hadj := (mem_neighborFinset G _ _).mp hx
    have hne : ∀ i : Fin (m + 1), P i ≠ x := fun i hi => hnot (hi ▸ Finset.mem_image_of_mem P (Finset.mem_univ i))
    let P' : Fin (m + 2) → V := fun i => if h : i.1 ≤ m then P ⟨i.1, by omega⟩ else x
    have hP' : IsSPath G (m + 1) P' := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 ≤ m <;> by_cases hb : b.1 ≤ m
        · simp only [P', dif_pos ha, dif_pos hb] at hab
          have := congrArg Fin.val (hP.1 hab); dsimp at this; exact Fin.ext this
        · simp only [P', dif_pos ha, dif_neg hb] at hab; exact absurd hab (hne _)
        · simp only [P', dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (hne _)
        · exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.1 < m
        · have h1 : (i.castSucc : Fin (m + 2)).1 ≤ m := by simp; omega
          have h2 : (i.succ : Fin (m + 2)).1 ≤ m := by simp; omega
          simp only [P', dif_pos h1, dif_pos h2]; exact hP.2 ⟨i.1, hi⟩
        · have h1 : (i.castSucc : Fin (m + 2)).1 ≤ m := by simp; omega
          have h2 : ¬ (i.succ : Fin (m + 2)).1 ≤ m := by simp; omega
          simp only [P', dif_pos h1, dif_neg h2]; convert hadj using 2; ext; simp; omega
    have hm1_lt : m + 1 < 6 := by
      have := Fintype.card_le_of_injective P' hP'.1; rw [Fintype.card_fin, hcard] at this; omega
    have := hm_max (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, ⟨P', hP'⟩⟩); simp at this
  have hm_ge3 : 3 ≤ m := by
    have hsub : G.neighborFinset (P ⟨0, by omega⟩) ⊆ (Finset.univ.image P).erase (P ⟨0, by omega⟩) :=
      fun x hx => Finset.mem_erase.mpr ⟨((mem_neighborFinset G _ _).mp hx).ne.symm, h0_inP hx⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem P (Finset.mem_univ _)),
        Finset.card_image_of_injective _ hP.1, Finset.card_fin] at hle
    have := hdeg3 (P ⟨0, by omega⟩); omega
  -- Por el principio del palomar en `{1, ..., m}`, existe `i` con `P 0 ~ P i` y `P m ~ P (i - 1)`,
  -- lo que cierra un ciclo `C_{m+1}` sobre `im(P)`!
  let A : Finset ℕ := (Finset.Ico 1 (m + 1)).filter (fun i => ∃ hi : i < m + 1, G.Adj (P ⟨0, by omega⟩) (P ⟨i, hi⟩))
  let B' : Finset ℕ := (Finset.Ico 1 (m + 1)).filter (fun i => ∃ hi : i - 1 < m + 1, G.Adj (P ⟨m, by omega⟩) (P ⟨i - 1, hi⟩))
  have hA_ge3 : 3 ≤ A.card := by
    have hsub : G.neighborFinset (P ⟨0, by omega⟩) ⊆ A.image (fun i => if h : i < m + 1 then P ⟨i, h⟩ else P ⟨0, by omega⟩) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (h0_inP hx)
      have hadj := (mem_neighborFinset G _ _).mp hx
      have hk1 : 1 ≤ k.1 := by by_contra h0; exact hadj.ne (congrArg P (Fin.ext (by dsimp; omega)))
      exact Finset.mem_image.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, k.2⟩, ⟨k.2, hadj⟩⟩, by simp [dif_pos k.2]⟩
    exact le_trans (hdeg3 _) ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hB'_ge3 : 3 ≤ B'.card := by
    have hsub : G.neighborFinset (P ⟨m, by omega⟩) ⊆ B'.image (fun i => if h : i - 1 < m + 1 then P ⟨i - 1, h⟩ else P ⟨0, by omega⟩) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hm_inP hx)
      have hadj := (mem_neighborFinset G _ _).mp hx
      have hkm : k.1 < m := by by_contra hge; exact hadj.ne (congrArg P (Fin.ext (by dsimp; omega)))
      refine Finset.mem_image.mpr ⟨k.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩, ?_⟩
      · exact hadj
      · simp [dif_pos k.2]
    exact le_trans (hdeg3 _) ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hne_inter : (A ∩ B').Nonempty := by
    have h1 := Finset.card_union_add_card_inter A B'
    have h2 : (A ∪ B').card ≤ m := by
      have hsub : A ∪ B' ⊆ Finset.Ico 1 (m + 1) :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub; rwa [Nat.card_Ico, Nat.add_sub_cancel] at this
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne_inter
  have hi₀A := Finset.mem_filter.mp (Finset.mem_inter.mp hi₀).1
  have hi₀B := Finset.mem_filter.mp (Finset.mem_inter.mp hi₀).2
  have hi₀_range := Finset.mem_Ico.mp hi₀A.1
  -- Si `m < 5`, existe `z ∉ im(P)` y como `deg z ≥ 3` y `|univ \ im(P)| ≤ 2`, `z` es adyacente a algún `P j`,
  -- lo cual abre el ciclo `C_{m+1}` en un camino de longitud `m + 1`, contradicción!
  have hm_eq5 : m = 5 := by
    by_contra hne5
    have hm_le4 : m ≤ 4 := by omega
    have hex_out : ∃ z : V, z ∉ Finset.univ.image P := by
      have hne : ((Finset.univ.image P)ᶜ : Finset V).Nonempty := by
        have h1 := Finset.card_compl_add_card (Finset.univ.image P)
        rw [Finset.card_image_of_injective _ hP.1, Finset.card_fin, hcard] at h1
        exact Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hne; exact ⟨z, Finset.mem_compl.mp hz⟩
    obtain ⟨z, hz_out⟩ := hex_out
    -- `z` tiene grado ≥ 3 y solo hay `≤ 1` otro vértice fuera de `im(P)`, luego `z` toca `im(P)`!
    have hex_adj : ∃ x ∈ Finset.univ.image P, G.Adj z x := by
      by_contra hno; push Not at hno
      have hsub : G.neighborFinset z ⊆ ((Finset.univ.image P)ᶜ).erase z := by
        intro w hw
        have hadj := (mem_neighborFinset G z w).mp hw
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_compl.mpr (fun h => hno w h hadj)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hz_out)] at hle
      have h1 := Finset.card_compl_add_card (Finset.univ.image P)
      rw [Finset.card_image_of_injective _ hP.1, Finset.card_fin, hcard] at h1
      have := hdeg3 z; omega
    -- Construimos el ciclo `C_{m+1}` sobre `im(P)` y colgamos `z` para obtener un camino de longitud `m + 1`!
    let L1 := subPathFwd P 0 (i₀ - 1) (by omega)
    let L2 := subPathBwd P i₀ m (le_refl m)
    let Lc := L1 ++ L2
    have hLc_len : Lc.length = m + 1 := by simp [Lc, L1, L2, subPathFwd_length, subPathBwd_length]; omega
    have hLc_disj : ∀ x ∈ L1, x ∉ L2 := fun x hx1 hx2 => by
      obtain ⟨k1, _, hk1, rfl⟩ := (mem_subPathFwd_iff hP.1 0 (i₀ - 1) (by omega) (by omega) x).mp hx1
      obtain ⟨k2, hk2, _, heq⟩ := (mem_subPathBwd_iff hP.1 i₀ m (by omega) (le_refl m) (P k1)).mp hx2
      have := congrArg Fin.val (hP.1 heq); omega
    have hLc_s : IsSimpleList G Lc := by
      refine isSimpleList_append L1 L2
        (isSimpleList_subPathFwd hP 0 (i₀ - 1) (by omega) (by omega))
        (isSimpleList_subPathBwd hP i₀ m (by omega) (le_refl m)) hLc_disj ?_
      intro _ _
      have h1 : L1[L1.length - 1]'(by simp [L1, subPathFwd_length]) = P ⟨i₀ - 1, by omega⟩ := by
        rw [subPathFwd_getElem P 0 (i₀ - 1) (by omega) (by omega)]
        congr 1; exact Fin.ext (by simp [L1, subPathFwd_length])
      have h2 : L2[0]'(by simp [L2, subPathBwd_length]; omega) = P ⟨m, by omega⟩ := by
        rw [subPathBwd_getElem P i₀ m (le_refl m)]; simp only [Nat.sub_zero]
      rw [h1, h2]; exact hi₀B.2.choose_spec.symm
    have hLc_close : G.Adj (Lc[Lc.length - 1]'(by omega)) (Lc[0]'(by omega)) := by
      have h1 : Lc[Lc.length - 1]'(by omega) = P ⟨i₀, by omega⟩ := by
        dsimp only [Lc]; rw [List.getElem_append_right (by simp [L1, L2, subPathFwd_length, subPathBwd_length]; omega)]
        rw [subPathBwd_getElem P i₀ m (le_refl m)]
        congr 1; exact Fin.ext (by simp [L1, L2, subPathFwd_length, subPathBwd_length]; omega)
      have h2 : Lc[0]'(by omega) = P ⟨0, by omega⟩ := by
        dsimp only [Lc]; rw [List.getElem_append_left (by simp [L1, subPathFwd_length])]
        rw [subPathFwd_getElem P 0 (i₀ - 1) (by omega) (by omega)]
      rw [h1, h2]; exact hi₀A.2.choose_spec.symm
    have hC := isSimpleCycle_of_list Lc (by omega) hLc_s.1 hLc_s.2 hLc_close
    obtain ⟨x, hxP, hzx⟩ := hex_adj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxP
    have hk_in : P k ∈ Lc := by
      by_cases hk : k.1 ≤ i₀ - 1
      · exact List.mem_append_left _ ((mem_subPathFwd_iff hP.1 0 (i₀ - 1) (by omega) (by omega) _).mpr ⟨k, by omega, hk, rfl⟩)
      · exact List.mem_append_right _ ((mem_subPathBwd_iff hP.1 i₀ m (by omega) (le_refl m) _).mpr ⟨k, by omega, by omega, rfl⟩)
    obtain ⟨r, hr, hLr⟩ := List.getElem_of_mem hk_in
    have hz_notLc : ∀ j : Fin Lc.length, Lc[j.1] ≠ z := fun j hj => by
      have hmem : Lc[j.1] ∈ Lc := List.getElem_mem _
      rw [hj] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨t, _, _, ht⟩ := (mem_subPathFwd_iff hP.1 0 (i₀ - 1) (by omega) (by omega) z).mp h1
        exact hz_out (ht ▸ Finset.mem_image_of_mem P (Finset.mem_univ t))
      · obtain ⟨t, _, _, ht⟩ := (mem_subPathBwd_iff hP.1 i₀ m (by omega) (le_refl m) z).mp h2
        exact hz_out (ht ▸ Finset.mem_image_of_mem P (Finset.mem_univ t))
    let P' : Fin (m + 2) → V := fun j =>
      if h : j.1 = 0 then z else Lc[(r + j.1 - 1) % Lc.length]'(Nat.mod_lt _ (by omega))
    have hP' : IsSPath G (m + 1) P' := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [P', dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hz_notLc ⟨_, Nat.mod_lt _ (by omega)⟩)
        · simp only [P', dif_neg ha, dif_pos hb] at hab; exact absurd hab (hz_notLc ⟨_, Nat.mod_lt _ (by omega)⟩)
        · simp only [P', dif_neg ha, dif_neg hb] at hab
          have hv := (List.Nodup.getElem_inj_iff hLc_s.1).mp hab
          by_cases ha1 : r + a.1 - 1 < Lc.length <;> by_cases hb1 : r + b.1 - 1 < Lc.length
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb1] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
      · intro j
        by_cases hj : j.1 = 0
        · have h1 : (j.castSucc : Fin (m + 2)).1 = 0 := by simpa using hj
          have h2 : (j.succ : Fin (m + 2)).1 ≠ 0 := by simp
          simp only [P', dif_pos h1, dif_neg h2]
          have hidx : (r + (j.succ : Fin (m + 2)).1 - 1) % Lc.length = r := by
            simp [hj, Nat.mod_eq_of_lt hr]
          convert hzx using 2
          rw [← hLr]; congr 1
        · have h1 : (j.castSucc : Fin (m + 2)).1 ≠ 0 := by simpa using hj
          have h2 : (j.succ : Fin (m + 2)).1 ≠ 0 := by simp
          simp only [P', dif_neg h1, dif_neg h2]
          have hstep := hC.2.2 ⟨(r + j.1 - 1) % Lc.length, Nat.mod_lt _ (by omega)⟩
          have hidx : (r + (j.succ : Fin (m + 2)).1 - 1) % Lc.length =
              ((r + j.1 - 1) % Lc.length + 1) % Lc.length := by
            rw [Nat.mod_add_mod]; congr 1; simp; omega
          have h1eq : Lc[(r + (j.castSucc : Fin (m + 2)).1 - 1) % Lc.length]'(Nat.mod_lt _ (by omega)) =
              Lc[(r + j.1 - 1) % Lc.length]'(Nat.mod_lt _ (by omega)) := rfl
          have h2eq : Lc[(r + (j.succ : Fin (m + 2)).1 - 1) % Lc.length]'(Nat.mod_lt _ (by omega)) =
              Lc[((r + j.1 - 1) % Lc.length + 1) % Lc.length]'(Nat.mod_lt _ (by omega)) := by congr 1
          rw [h1eq, h2eq]; exact hstep
    have := hm_max (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨P', hP'⟩⟩); simp at this
  -- Con `m = 5`, `Lc` es un ciclo de longitud `6`!
  let L1 := subPathFwd P 0 (i₀ - 1) (by omega)
  let L2 := subPathBwd P i₀ m (le_refl m)
  let Lc := L1 ++ L2
  have hLc_len : Lc.length = 6 := by simp [Lc, L1, L2, subPathFwd_length, subPathBwd_length]; omega
  have hLc_disj : ∀ x ∈ L1, x ∉ L2 := fun x hx1 hx2 => by
    obtain ⟨k1, _, hk1, rfl⟩ := (mem_subPathFwd_iff hP.1 0 (i₀ - 1) (by omega) (by omega) x).mp hx1
    obtain ⟨k2, hk2, _, heq⟩ := (mem_subPathBwd_iff hP.1 i₀ m (by omega) (le_refl m) (P k1)).mp hx2
    have := congrArg Fin.val (hP.1 heq); omega
  have hLc_s : IsSimpleList G Lc := by
    refine isSimpleList_append L1 L2
      (isSimpleList_subPathFwd hP 0 (i₀ - 1) (by omega) (by omega))
      (isSimpleList_subPathBwd hP i₀ m (by omega) (le_refl m)) hLc_disj ?_
    intro _ _
    have h1 : L1[L1.length - 1]'(by simp [L1, subPathFwd_length]) = P ⟨i₀ - 1, by omega⟩ := by
      rw [subPathFwd_getElem P 0 (i₀ - 1) (by omega) (by omega)]
      congr 1; exact Fin.ext (by simp [L1, subPathFwd_length])
    have h2 : L2[0]'(by simp [L2, subPathBwd_length]; omega) = P ⟨m, by omega⟩ := by
      rw [subPathBwd_getElem P i₀ m (le_refl m)]; simp only [Nat.sub_zero]
    rw [h1, h2]; exact hi₀B.2.choose_spec.symm
  have hLc_close : G.Adj (Lc[Lc.length - 1]'(by omega)) (Lc[0]'(by omega)) := by
    have h1 : Lc[Lc.length - 1]'(by omega) = P ⟨i₀, by omega⟩ := by
      dsimp only [Lc]; rw [List.getElem_append_right (by simp [L1, L2, subPathFwd_length, subPathBwd_length]; omega)]
      rw [subPathBwd_getElem P i₀ m (le_refl m)]
      congr 1; exact Fin.ext (by simp [L1, L2, subPathFwd_length, subPathBwd_length]; omega)
    have h2 : Lc[0]'(by omega) = P ⟨0, by omega⟩ := by
      dsimp only [Lc]; rw [List.getElem_append_left (by simp [L1, subPathFwd_length])]
      rw [subPathFwd_getElem P 0 (i₀ - 1) (by omega) (by omega)]
    rw [h1, h2]; exact hi₀A.2.choose_spec.symm
  have hC := isSimpleCycle_of_list Lc (by omega) hLc_s.1 hLc_s.2 hLc_close
  refine ⟨fun i => Lc[i.1]'(by omega), by omega, ?_, ?_⟩
  · intro a b hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hLc_s.1).mp hab)
  · intro i
    have hstep := hC.2.2 ⟨i.1, by omega⟩
    convert hstep using 2; simp [hLc_len]

/-- Lema auxiliar: si `G` es disconexo (existe una partición no trivial sin aristas cruzadas) y
    no tiene `C_{≥ 7}`, entonces `2 * e(G) ≤ 6 * (N - 2)`! -/
lemma disconnected_no_C7_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnotconn : ¬ G.Connected) (hN2 : 2 ≤ Fintype.card V)
    (hno7 : ∀ (c : ℕ) (C : Fin c → V), Cycles.IsSimpleCycle G c C → c ≤ 6) :
    2 * G.edgeSet.ncard ≤ 6 * (Fintype.card V - 2) := by
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let A : Finset V := Finset.univ.filter (fun x => G.Reachable v0 x)
  let B : Finset V := Aᶜ
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl v0⟩⟩
  have hB_pos : 1 ≤ B.card := by
    by_contra h0
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnotconn
    exact { preconnected := fun x y => by
              have hx : x ∈ A := by
                by_contra h; have hmem : x ∈ B := Finset.mem_compl.mpr h; rw [hBe] at hmem; simp at hmem
              have hy : y ∈ A := by
                by_contra h; have hmem : y ∈ B := Finset.mem_compl.mpr h; rw [hBe] at hmem; simp at hmem
              exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
            nonempty := ⟨v0⟩ }
  have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj =>
    (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
  -- `2 * e(G) = inducedDoubleEdges G A + inducedDoubleEdges G B`.
  have hsplit : 2 * G.edgeSet.ncard = inducedDoubleEdges G A + inducedDoubleEdges G B := by
    rw [← inducedDoubleEdges_univ]
    have hun : A ∪ B = Finset.univ := Finset.union_compl A
    have hdisj : Disjoint A B := disjoint_compl_right
    unfold inducedDoubleEdges
    rw [← hun, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl (fun a ha => ?_)
      congr 1; ext w; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_union]
      exact ⟨fun ⟨hadj, _⟩ => ⟨hadj, by by_contra hw; exact hno_cross a ha w (Finset.mem_compl.mpr hw) hadj⟩,
             fun ⟨hadj, hw⟩ => ⟨hadj, Or.inl hw⟩⟩
    · refine Finset.sum_congr rfl (fun b hb => ?_)
      congr 1; ext w; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_union]
      exact ⟨fun ⟨hadj, _⟩ => ⟨hadj, by by_contra hw; exact hno_cross w (by simpa [B] using hw) b hb hadj.symm⟩,
             fun ⟨hadj, hw⟩ => ⟨hadj, Or.inr hw⟩⟩
  have hEG_sub : ∀ S : Finset V, inducedDoubleEdges G S ≤ 6 * (S.card - 1) := by
    intro S
    let GS := G.induce (S : Set V)
    have hno7S : ∀ (c : ℕ) (C : Fin c → (S : Set V)), 6 < c → ¬ Cycles.IsSimpleCycle GS c C :=
      fun c C hc hC => by
        have := hno7 c (fun i => (C i).1) ⟨hC.1, Subtype.val_injective.comp hC.2.1, hC.2.2⟩
        omega
    have hcardS : Fintype.card (S : Set V) = S.card := by simp
    have heg := Cycles.erdos_gallai_cycles (r := 6) (by omega) S.card (S : Set V) GS hcardS hno7S
    have hedgeS : inducedDoubleEdges G S = 2 * GS.edgeSet.ncard :=
      Bipartite.sum_internal_deg_eq_twice_edges G S
    omega
  have hAB : A.card + B.card = Fintype.card V := by
    have := Finset.card_compl_add_card A; dsimp only [B]; omega
  have h1 := hEG_sub A
  have h2 := hEG_sub B
  omega

/-- Cota auxiliar para un grafo `G` en `N` vértices con vértice de corte `v`:
    `G - v` se parte en dos conjuntos no vacíos disjuntos `A, B` sin aristas entre sí, y
    `2 * e(G) = inducedDoubleEdges G (insert v A) + inducedDoubleEdges G (insert v B)`. -/
lemma split_at_cut_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hN2 : 2 ≤ Fintype.card V)
    (hnotconn : ¬ (G.induce {x : V | x ≠ v}).Connected) :
    ∃ (A B : Finset V), v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧ 1 ≤ A.card ∧ 1 ≤ B.card ∧
      A.card + B.card + 1 = Fintype.card V ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      2 * G.edgeSet.ncard = inducedDoubleEdges G (insert v A) + inducedDoubleEdges G (insert v B) := by
  let Gv := G.induce {x : V | x ≠ v}
  have hne_sub : Nonempty {x : V | x ≠ v} := by
    have hpos : 0 < (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
  obtain ⟨u0⟩ := hne_sub
  let A : Finset V := Finset.univ.filter (fun x => ∃ hx : x ≠ v, Gv.Reachable u0 ⟨x, hx⟩)
  let B : Finset V := (Finset.univ.erase v) \ A
  have hvA : v ∉ A := fun h => (Finset.mem_filter.mp h).2.choose rfl
  have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u0.2, Reachable.refl u0⟩⟩⟩
  have hB_pos : 1 ≤ B.card := by
    by_contra h0
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnotconn
    exact { preconnected := fun x y => by
              have hxA : x.1 ∈ A := by
                by_contra hx; have : x.1 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, hx⟩
                rw [hBe] at this; simp at this
              have hyA : y.1 ∈ A := by
                by_contra hy; have : y.1 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, hy⟩
                rw [hBe] at this; simp at this
              exact (Finset.mem_filter.mp hxA).2.choose_spec.symm.trans (Finset.mem_filter.mp hyA).2.choose_spec
            nonempty := ⟨u0⟩ }
  have hA_sub : A ⊆ Finset.univ.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.choose, Finset.mem_univ _⟩
  have hun : A ∪ B = Finset.univ.erase v := Finset.union_sdiff_of_subset hA_sub
  have hsum_card : A.card + B.card + 1 = Fintype.card V := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨ha_ne, hreach⟩ := (Finset.mem_filter.mp ha).2
    have hb_ne : b ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
    have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hb_ne, hreach.trans (Adj.reachable hadj)⟩⟩
    exact (Finset.mem_sdiff.mp hb).2 hbA
  have hsplit : 2 * G.edgeSet.ncard = inducedDoubleEdges G (insert v A) + inducedDoubleEdges G (insert v B) := by
    rw [← inducedDoubleEdges_univ]
    unfold inducedDoubleEdges
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
        Finset.sum_insert hvA, Finset.sum_insert hvB, ← hun, Finset.sum_union hdisj]
    have hdeg_v : (G.neighborFinset v ∩ Finset.univ).card =
        (G.neighborFinset v ∩ insert v A).card + (G.neighborFinset v ∩ insert v B).card := by
      rw [Finset.inter_univ]
      have hdisj_v : Disjoint (G.neighborFinset v ∩ insert v A) (G.neighborFinset v ∩ insert v B) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have h1 := Finset.mem_inter.mp hw1; have h2 := Finset.mem_inter.mp hw2
        have hne : w ≠ v := ((mem_neighborFinset G v w).mp h1.1).ne.symm
        rcases Finset.mem_insert.mp h1.2 with rfl | hA; exact hne rfl
        rcases Finset.mem_insert.mp h2.2 with rfl | hB; exact hne rfl
        exact Finset.disjoint_left.mp hdisj hA hB
      rw [← Finset.card_union_of_disjoint hdisj_v]; congr 1; ext w
      simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
      constructor
      · intro hadj
        have hw_er : w ∈ A ∪ B := by rw [hun]; exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ _⟩
        rcases Finset.mem_union.mp hw_er with hA | hB
        · exact Or.inl ⟨hadj, Or.inr hA⟩
        · exact Or.inr ⟨hadj, Or.inr hB⟩
      · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
    have hsumA : ∑ a ∈ A, (G.neighborFinset a ∩ Finset.univ).card =
        ∑ a ∈ A, (G.neighborFinset a ∩ insert v A).card := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      congr 1; ext w; simp only [Finset.inter_univ, Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
      constructor
      · intro hadj
        by_cases hwv : w = v
        · exact ⟨hadj, Or.inl hwv⟩
        · have hw_er : w ∈ A ∪ B := by rw [hun]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
          rcases Finset.mem_union.mp hw_er with hA | hB
          · exact ⟨hadj, Or.inr hA⟩
          · exact absurd hadj (hno_cross a ha w hB)
      · exact fun h => h.1
    have hsumB : ∑ b ∈ B, (G.neighborFinset b ∩ Finset.univ).card =
        ∑ b ∈ B, (G.neighborFinset b ∩ insert v B).card := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      congr 1; ext w; simp only [Finset.inter_univ, Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
      constructor
      · intro hadj
        by_cases hwv : w = v
        · exact ⟨hadj, Or.inl hwv⟩
        · have hw_er : w ∈ A ∪ B := by rw [hun]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
          rcases Finset.mem_union.mp hw_er with hA | hB
          · exact absurd hadj.symm (hno_cross w hA b hb)
          · exact ⟨hadj, Or.inr hB⟩
      · exact fun h => h.1
    rw [hdeg_v, hsumA, hsumB]; omega
  exact ⟨A, B, hvA, hvB, hdisj, hA_pos, hB_pos, hsum_card, hno_cross, hsplit⟩

/-- Cota `2 * e(G) ≤ 32` en `7` vértices sin `C_{≥ 7}` (y `2 * e(G) ≤ 50` en `10` vértices sin `C_{≥ 7}`). -/
lemma no_C7_bound_7 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 7)
    (hno7 : ∀ (c : ℕ) (C : Fin c → V), Cycles.IsSimpleCycle G c C → c ≤ 6) :
    2 * G.edgeSet.ncard ≤ 32 := by
  by_cases hconn : G.Connected
  · by_cases h2c : IsTwoConnected G
    · have := kopylov_2connected_no_C7 h2c (by omega) hno7; omega
    · have hex_cut : ∃ v : V, ¬ (G.induce {x : V | x ≠ v}).Connected := by
        unfold IsTwoConnected at h2c; push Not at h2c; exact h2c (by omega)
      obtain ⟨v, hv⟩ := hex_cut
      obtain ⟨A, B, hvA, hvB, _, hA1, hB1, hsum, _, hsplit⟩ := split_at_cut_vertex (by omega) hv
      have h1 := inducedDoubleEdges_le_clique G (insert v A)
      have h2 := inducedDoubleEdges_le_clique G (insert v B)
      rw [Finset.card_insert_of_notMem hvA] at h1
      rw [Finset.card_insert_of_notMem hvB] at h2
      -- `A.card + B.card = 6` con `A.card, B.card ≥ 1`: máximo de `(a+1)a + (b+1)b` es `2*1 + 6*5 = 32`!
      have : (A.card + 1) * A.card + (B.card + 1) * B.card ≤ 32 := by
        have hAB : A.card + B.card = 6 := by omega
        have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
        rcases hcases with h | h | h | h | h <;>
          (have hB : B.card = 6 - A.card := by omega
           simp only [h] at hB; simp only [h, hB]; omega)
      simp only [Nat.add_sub_cancel] at h1 h2
      omega
  · have := disconnected_no_C7_bound hconn (by omega) hno7; omega

lemma no_C7_bound_10 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 10)
    (hno7 : ∀ (c : ℕ) (C : Fin c → V), Cycles.IsSimpleCycle G c C → c ≤ 6) :
    2 * G.edgeSet.ncard ≤ 50 := by
  by_cases hconn : G.Connected
  · by_cases h2c : IsTwoConnected G
    · have := kopylov_2connected_no_C7 h2c (by omega) hno7; omega
    · have hex_cut : ∃ v : V, ¬ (G.induce {x : V | x ≠ v}).Connected := by
        unfold IsTwoConnected at h2c; push Not at h2c; exact h2c (by omega)
      obtain ⟨v, hv⟩ := hex_cut
      obtain ⟨A, B, hvA, hvB, _, hA1, hB1, hsum, _, hsplit⟩ := split_at_cut_vertex (by omega) hv
      have hEG_sub : ∀ S : Finset V, inducedDoubleEdges G S ≤ 6 * (S.card - 1) := by
        intro S
        let GS := G.induce (S : Set V)
        have hno7S : ∀ (c : ℕ) (C : Fin c → (S : Set V)), 6 < c → ¬ Cycles.IsSimpleCycle GS c C :=
          fun c C hc hC => by
            have := hno7 c (fun i => (C i).1) ⟨hC.1, Subtype.val_injective.comp hC.2.1, hC.2.2⟩
            omega
        have hcardS : Fintype.card (S : Set V) = S.card := by simp
        have heg := Cycles.erdos_gallai_cycles (r := 6) (by omega) S.card (S : Set V) GS hcardS hno7S
        have hedgeS : inducedDoubleEdges G S = 2 * GS.edgeSet.ncard :=
          Bipartite.sum_internal_deg_eq_twice_edges G S
        omega
      have hA_eg := hEG_sub (insert v A); rw [Finset.card_insert_of_notMem hvA] at hA_eg
      have hB_eg := hEG_sub (insert v B); rw [Finset.card_insert_of_notMem hvB] at hB_eg
      have hA_cl := inducedDoubleEdges_le_clique G (insert v A); rw [Finset.card_insert_of_notMem hvA] at hA_cl
      have hB_cl := inducedDoubleEdges_le_clique G (insert v B); rw [Finset.card_insert_of_notMem hvB] at hB_cl
      -- `A.card + B.card = 9`, `min((a+1)a, 6a) + min((b+1)b, 6b) ≤ 50` para todo `a ∈ {1..8}`!
      have ha_cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨
          A.card = 5 ∨ A.card = 6 ∨ A.card = 7 ∨ A.card = 8 := by omega
      rcases ha_cases with h | h | h | h | h | h | h | h <;>
        (have hB : B.card = 9 - A.card := by omega
         rw [h] at hA_eg hA_cl hB; rw [hB] at hB_eg hB_cl; omega)
  · have := disconnected_no_C7_bound hconn (by omega) hno7; omega

/-- **Teorema estructural en 11 vértices sin `C_{≥ 7}` (`eleven_vertex_no_C7_structure`):**
    Sea `G` un grafo simple en `11` vértices con `2 * e(G) ≥ 56` (`e(G) ≥ 28`) y sin ciclos de
    longitud `≥ 7`. Entonces existen un vértice `v` y dos conjuntos disjuntos `A, B` de tamaño `5`
    (sin `v` y sin aristas entre `A` y `B`) junto con dos ciclos simples `C₁, C₂ : Fin 6 → V` de
    longitud `6` tales que `C₁ 0 = v`, `C₂ 0 = v`, `im(C₁) = insert v A` y `im(C₂) = insert v B`. -/
theorem eleven_vertex_no_C7_structure {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 11) (hedges : 56 ≤ 2 * G.edgeSet.ncard)
    (hno7 : ∀ (c : ℕ) (C : Fin c → V), Cycles.IsSimpleCycle G c C → c ≤ 6) :
    ∃ (v : V) (A B : Finset V) (C₁ C₂ : Fin 6 → V),
      v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 5 ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      Cycles.IsSimpleCycle G 6 C₁ ∧ Cycles.IsSimpleCycle G 6 C₂ ∧
      C₁ ⟨0, by omega⟩ = v ∧ C₂ ⟨0, by omega⟩ = v ∧
      Finset.univ.image C₁ = insert v A ∧ Finset.univ.image C₂ = insert v B := by
  have hconn : G.Connected := by
    by_contra hnc; have := disconnected_no_C7_bound hnc (by omega) hno7; omega
  have hnot2c : ¬ IsTwoConnected G := by
    intro h2c; have := kopylov_2connected_no_C7 h2c (by omega) hno7; omega
  have hex_cut : ∃ v : V, ¬ (G.induce {x : V | x ≠ v}).Connected := by
    unfold IsTwoConnected at hnot2c; push Not at hnot2c; exact hnot2c (by omega)
  obtain ⟨v, hv⟩ := hex_cut
  obtain ⟨A, B, hvA, hvB, hdisj, hA1, hB1, hsum, hno_cross, hsplit⟩ := split_at_cut_vertex (by omega) hv
  -- Helper para traducir `inducedDoubleEdges G S` a `2 * (G.induce S).edgeSet.ncard`.
  have hsub_edges : ∀ S : Finset V, 2 * (G.induce (S : Set V)).edgeSet.ncard = inducedDoubleEdges G S :=
    fun S => (Bipartite.sum_internal_deg_eq_twice_edges G S).symm
  have hno7_sub : ∀ S : Finset V, ∀ (c : ℕ) (C : Fin c → (S : Set V)),
      Cycles.IsSimpleCycle (G.induce (S : Set V)) c C → c ≤ 6 :=
    fun S c C hC => hno7 c (fun i => (C i).1) ⟨hC.1, Subtype.val_injective.comp hC.2.1, hC.2.2⟩
  have hEG_sub : ∀ S : Finset V, inducedDoubleEdges G S ≤ 6 * (S.card - 1) := by
    intro S
    have hcardS : Fintype.card (S : Set V) = S.card := by simp
    have heg := Cycles.erdos_gallai_cycles (r := 6) (by omega) S.card (S : Set V)
      (G.induce (S : Set V)) hcardS (fun c C hc hC => by have := hno7_sub S c C hC; omega)
    rw [hsub_edges S] at heg; exact heg
  have hA_eg := hEG_sub (insert v A); rw [Finset.card_insert_of_notMem hvA] at hA_eg
  have hB_eg := hEG_sub (insert v B); rw [Finset.card_insert_of_notMem hvB] at hB_eg
  have hA_cl := inducedDoubleEdges_le_clique G (insert v A); rw [Finset.card_insert_of_notMem hvA] at hA_cl
  have hB_cl := inducedDoubleEdges_le_clique G (insert v B); rw [Finset.card_insert_of_notMem hvB] at hB_cl
  -- Descartamos todos los tamaños `A.card ≠ 5` usando `no_C7_bound_7`, `no_C7_bound_10` y `erdos_gallai_cycles`!
  have hA5 : A.card = 5 := by
    have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
        A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · -- `A = 1, B = 9`: `insert v B` tiene 10 vértices (`≤ 50`), `insert v A` tiene `≤ 2`, total `≤ 52 < 56`!
      have hB10 : Fintype.card ((insert v B : Finset V) : Set V) = 10 := by
        simp [Finset.card_insert_of_notMem hvB]; omega
      have hb := no_C7_bound_10 hB10 (hno7_sub (insert v B))
      rw [hsub_edges] at hb; rw [h] at hA_cl; omega
    · have hB8 : B.card = 8 := by omega
      rw [h] at hA_cl; rw [hB8] at hB_eg; omega
    · have hB7 : B.card = 7 := by omega
      rw [h] at hA_cl; rw [hB7] at hB_eg; omega
    · -- `A = 4, B = 6`: `insert v B` tiene 7 vértices (`≤ 32`), `insert v A` tiene `≤ 20`, total `≤ 52 < 56`!
      have hB7 : Fintype.card ((insert v B : Finset V) : Set V) = 7 := by
        simp [Finset.card_insert_of_notMem hvB]; omega
      have hb := no_C7_bound_7 hB7 (hno7_sub (insert v B))
      rw [hsub_edges] at hb; rw [h] at hA_cl; omega
    · exact h
    · have hA7 : Fintype.card ((insert v A : Finset V) : Set V) = 7 := by
        simp [Finset.card_insert_of_notMem hvA]; omega
      have ha := no_C7_bound_7 hA7 (hno7_sub (insert v A))
      have hB4 : B.card = 4 := by omega
      rw [hsub_edges] at ha; rw [hB4] at hB_cl; omega
    · have hB3 : B.card = 3 := by omega
      rw [h] at hA_eg; rw [hB3] at hB_cl; omega
    · have hB2 : B.card = 2 := by omega
      rw [h] at hA_eg; rw [hB2] at hB_cl; omega
    · have hA10 : Fintype.card ((insert v A : Finset V) : Set V) = 10 := by
        simp [Finset.card_insert_of_notMem hvA]; omega
      have ha := no_C7_bound_10 hA10 (hno7_sub (insert v A))
      have hB1 : B.card = 1 := by omega
      rw [hsub_edges] at ha; rw [hB1] at hB_cl; omega
  have hB5 : B.card = 5 := by omega
  rw [hA5] at hA_cl; rw [hB5] at hB_cl
  -- Ambos bloques `insert v A` e `insert v B` tienen `6` vértices y `≥ 26` dobles-aristas (`≥ 13` aristas)!
  have hGA_card : Fintype.card ((insert v A : Finset V) : Set V) = 6 := by
    simp [Finset.card_insert_of_notMem hvA, hA5]
  have hGB_card : Fintype.card ((insert v B : Finset V) : Set V) = 6 := by
    simp [Finset.card_insert_of_notMem hvB, hB5]
  have hGA_ed : 26 ≤ 2 * (G.induce ((insert v A : Finset V) : Set V)).edgeSet.ncard := by
    rw [hsub_edges]; omega
  have hGB_ed : 26 ≤ 2 * (G.induce ((insert v B : Finset V) : Set V)).edgeSet.ncard := by
    rw [hsub_edges]; omega
  obtain ⟨C₁₀, hC₁₀⟩ := dirac_6_hamiltonian hGA_card hGA_ed
  obtain ⟨C₂₀, hC₂₀⟩ := dirac_6_hamiltonian hGB_card hGB_ed
  -- Rotamos cada ciclo `C₁₀, C₂₀` para que empiece exactamente en `v`!
  have rot_to_v : ∀ (S : Finset V) (hvS : v ∈ S) (hScard : Fintype.card (S : Set V) = 6)
      (C0 : Fin 6 → (S : Set V)), Cycles.IsSimpleCycle (G.induce (S : Set V)) 6 C0 →
      ∃ C : Fin 6 → V, Cycles.IsSimpleCycle G 6 C ∧ C ⟨0, by omega⟩ = v ∧ Finset.univ.image C = S := by
    intro S hvS hScard C0 hC0
    have hsurj : Function.Surjective C0 := by
      have himg : Finset.univ.image C0 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hC0.2.1, Finset.card_fin, hScard])
      intro u; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ u); exact ⟨i, hi⟩
    obtain ⟨r, hr⟩ := hsurj ⟨v, hvS⟩
    let C : Fin 6 → V := fun i => (C0 ⟨(r.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩).1
    refine ⟨C, ⟨by omega, ?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      have h1 := hC0.2.1 (Subtype.val_injective hab)
      have hv := congrArg Fin.val h1; dsimp at hv
      by_cases ha : r.1 + a.1 < 6 <;> by_cases hb : r.1 + b.1 < 6
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · intro i
      have hstep : G.Adj (C0 ⟨(r.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩).1
          (C0 ⟨((r.1 + i.1) % 6 + 1) % 6, Nat.mod_lt _ (by omega)⟩).1 :=
        hC0.2.2 ⟨(r.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩
      have hidx : (r.1 + (i.1 + 1) % 6) % 6 = ((r.1 + i.1) % 6 + 1) % 6 := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      dsimp only [C]
      have heq : (C0 ⟨(r.1 + (i.1 + 1) % 6) % 6, Nat.mod_lt _ (by omega)⟩).1 =
          (C0 ⟨((r.1 + i.1) % 6 + 1) % 6, Nat.mod_lt _ (by omega)⟩).1 := by
        congr 2; exact Fin.ext hidx
      rw [heq]; exact hstep
    · dsimp only [C]; simp only [Nat.add_zero, Nat.mod_eq_of_lt r.2]; exact congrArg Subtype.val hr
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (C0 _).2
      · rw [Finset.card_image_of_injective _ (fun a b hab => by
          have h1 := hC0.2.1 (Subtype.val_injective hab); have hv := congrArg Fin.val h1; dsimp at hv
          by_cases ha : r.1 + a.1 < 6 <;> by_cases hb : r.1 + b.1 < 6
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)),
          Finset.card_fin]
        have : S.card = 6 := by simpa using hScard
        omega
  obtain ⟨C₁, hC₁, hC₁0, hC₁img⟩ := rot_to_v (insert v A) (Finset.mem_insert_self v A) hGA_card C₁₀ hC₁₀
  obtain ⟨C₂, hC₂, hC₂0, hC₂img⟩ := rot_to_v (insert v B) (Finset.mem_insert_self v B) hGB_card C₂₀ hC₂₀
  exact ⟨v, A, B, C₁, C₂, hvA, hvB, hdisj, hA5, hB5, hno_cross, hC₁, hC₂, hC₁0, hC₂0, hC₁img, hC₂img⟩

end Erdos580.Kopylov
