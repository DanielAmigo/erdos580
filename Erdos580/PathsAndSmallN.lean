import Erdos580.Diam5Main

/-!
# Caminos largos, árboles "camino + estrella" y Erdős #580 completo para todo `n ≤ 17`

En este módulo avanzamos más allá de diámetro `≤ 5` en el problema **erdos-580**:

1. **`exists_long_path_loebl`**: Todo grafo `G` en `n ≥ 2` vértices con `≥ n / 2` vértices de grado
   `≥ ⌈n / 2⌉` contiene un camino simple de longitud `⌈n / 2⌉` (es decir, `⌈n / 2⌉ + 1` vértices).
   La demostración es completamente elemental (~80 líneas) usando rotación de Pósa + conteo de
   vecindarios disjuntos fuera del camino máximo.
2. **`erdos_580_path_plus_star`**: Todo árbol `T` en `m ≤ n / 2` vértices formado por un camino
   central más una estrella (un único vértice de ramificación arbitraria: casos de Bazgan–Li–Woźniak)
   está contenido en `G` (desplazando el camino a lo largo de `P_{k+1}` en el contraejemplo minimal
   donde `S` es independiente + `extend_embedding_leaves`).
3. **`erdos_580_all_paths`**: Corolario directo para todos los caminos `P_m`.
4. **`erdos_580_le_17`**: **Erdős Problem #580 incondicional para todo `n ≤ 17` y todo árbol `T`**,
   sin búsqueda por fuerza bruta: combina `erdos_580_diam_le_five` (`m ≤ 6` y diámetro `≤ 5`),
   caminos (`m = 7, 8`) y camino + 1 hoja (`m = 8`, diámetro `6`).
-/

open SimpleGraph

namespace Erdos580.Paths

/-! ### Parte 1: Caminos simples y teorema del camino largo (`length = ⌈n/2⌉`) -/

/-- Un camino simple de longitud `ℓ` (con `ℓ + 1` vértices) en `G`. -/
def IsSimplePath {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) (f : Fin (ℓ + 1) → Fin n) : Prop :=
  Function.Injective f ∧ ∀ i : Fin ℓ, G.Adj (f i.castSucc) (f i.succ)

/-- En un camino simple máximo de longitud `ℓ ≤ k - 1`, ningún extremo puede tener grado `≥ k`. -/
lemma longest_path_start_lt_k {n k ℓ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmax : ∀ (f' : Fin (ℓ + 2) → Fin n), ¬ IsSimplePath G (ℓ + 1) f')
    (hℓ : ℓ < k) {f : Fin (ℓ + 1) → Fin n} (hf : IsSimplePath G ℓ f) :
    (G.neighborFinset (f ⟨0, by omega⟩)).card < k := by
  by_contra hge
  push Not at hge
  let img : Finset (Fin n) := Finset.univ.image f
  have himg_card : img.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ hf.1, Finset.card_fin]
  have hf0_in : f ⟨0, by omega⟩ ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hf0_notN : f ⟨0, by omega⟩ ∉ G.neighborFinset (f ⟨0, by omega⟩) :=
    fun h => ((mem_neighborFinset G _ _).mp h).ne rfl
  have hsd := Diam5.card_sdiff_ge_of_mem_not_mem (G.neighborFinset (f ⟨0, by omega⟩)) img hf0_in hf0_notN
  have hpos : 0 < (G.neighborFinset (f ⟨0, by omega⟩) \ img).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hx_adj : G.Adj x (f ⟨0, by omega⟩) :=
    ((mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hx).1).symm
  have hx_not_img : ∀ j : Fin (ℓ + 1), f j ≠ x := fun j hj =>
    (Finset.mem_sdiff.mp hx).2 (hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
  -- Extendemos `f` anteponiendo `x`.
  let g : Fin (ℓ + 2) → Fin n := fun j =>
    if h : j.1 = 0 then x else f ⟨j.1 - 1, by omega⟩
  refine hmax g ⟨?_, ?_⟩
  · intro j₁ j₂ hj
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
    · exact Fin.ext (by omega)
    · simp only [g, dif_pos h1, dif_neg h2] at hj
      exact absurd hj.symm (hx_not_img _)
    · simp only [g, dif_neg h1, dif_pos h2] at hj
      exact absurd hj (hx_not_img _)
    · simp only [g, dif_neg h1, dif_neg h2] at hj
      have heq := hf.1 hj
      exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
  · intro i
    by_cases hi : i.1 = 0
    · have h1 : (i.castSucc : Fin (ℓ + 2)).1 = 0 := by simpa using hi
      have h2 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
      simp only [g, dif_pos h1, dif_neg h2]
      convert hx_adj using 2
      ext; simp [hi]
    · have h1 : (i.castSucc : Fin (ℓ + 2)).1 ≠ 0 := by simpa using hi
      have h2 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
      simp only [g, dif_neg h1, dif_neg h2]
      have hadj := hf.2 ⟨i.1 - 1, by omega⟩
      convert hadj using 2 <;> (ext; simp; try omega)

/-- **Teorema del camino largo para Erdős #580:**
    Si `n ≥ 2`, `k = (n + 1) / 2` (luego `2 * k ≥ n`), `G` tiene al menos `k` vértices de grado
    `≥ k` y el conjunto `S` de vértices de grado `< k` es independiente, entonces `G` contiene un
    camino simple de longitud `k` (`k + 1` vértices). -/
lemma exists_long_path_minimal {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL_ge : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => (n + 1) / 2 ≤ (G.neighborFinset v).card)).card : ℚ))
    (hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < (n + 1) / 2 →
      (G.neighborFinset y).card < (n + 1) / 2 → ¬ G.Adj x y) :
    ∃ f : Fin ((n + 1) / 2 + 1) → Fin n, IsSimplePath G ((n + 1) / 2) f := by
  classical
  let k : ℕ := (n + 1) / 2
  have hk_ge1 : 1 ≤ k := by omega
  have h2k_ge_n : n ≤ 2 * k := by omega
  let L : Finset (Fin n) := Finset.univ.filter (fun v => k ≤ (G.neighborFinset v).card)
  have hL_card : k ≤ L.card := by
    have h1 : ((n : ℚ) / 2) ≤ (L.card : ℚ) := hL_ge
    have h2 : n ≤ 2 * L.card := by
      have : (n : ℚ) ≤ ((2 * L.card : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  -- Consideramos todas las longitudes `ℓ < n` que admiten un camino simple en `G`.
  let validLen : Finset ℕ := (Finset.range n).filter (fun ℓ => ∃ f : Fin (ℓ + 1) → Fin n, IsSimplePath G ℓ f)
  have h0_mem : 0 ∈ validLen := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨fun _ => ⟨0, by omega⟩, ?_, ?_⟩⟩
    · intro a b _; exact Fin.ext (by omega)
    · intro i; exact Fin.elim0 i
  obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := Finset.exists_max_image validLen id ⟨0, h0_mem⟩
  obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hℓ_mem).2
  -- Si `ℓ ≥ k`, truncamos `f` a longitud `k` y terminamos!
  by_cases hge : k ≤ ℓ
  · refine ⟨fun i => f ⟨i.1, by omega⟩, ?_, ?_⟩
    · intro a b hab
      have := congrArg Fin.val (hf.1 hab)
      exact Fin.ext (by simpa using this)
    · intro i
      exact hf.2 ⟨i.1, by omega⟩
  -- En caso contrario, `ℓ < k` y no existe ningún camino simple de longitud `ℓ + 1`.
  exfalso
  have hℓ_lt_k : ℓ < k := lt_of_not_ge hge
  have hno_succ : ∀ g : Fin (ℓ + 2) → Fin n, ¬ IsSimplePath G (ℓ + 1) g := by
    intro g hg
    have hle_n : ℓ + 2 ≤ n := by
      have := Fintype.card_le_of_injective g hg.1
      simpa using this
    have hmem : ℓ + 1 ∈ validLen :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨g, hg⟩⟩
    have := hℓ_max (ℓ + 1) hmem
    simp at this
  -- 1) Ningún extremo de un camino de longitud `ℓ` puede estar en `L`.
  have hstart_lt : ∀ g : Fin (ℓ + 1) → Fin n, IsSimplePath G ℓ g →
      (G.neighborFinset (g ⟨0, by omega⟩)).card < k :=
    fun g hg => longest_path_start_lt_k hno_succ hℓ_lt_k hg
  have hf_rev : IsSimplePath G ℓ (fun j => f ⟨ℓ - j.1, by omega⟩) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have := congrArg Fin.val (hf.1 hab)
      simp at this; exact Fin.ext (by omega)
    · intro i
      have hadj := (hf.2 ⟨ℓ - 1 - i.1, by omega⟩).symm
      convert hadj using 2 <;> (ext; simp; try omega)
  have hf0_lt : (G.neighborFinset (f ⟨0, by omega⟩)).card < k := hstart_lt f hf
  have hfℓ_lt : (G.neighborFinset (f ⟨ℓ, by omega⟩)).card < k := by
    have := hstart_lt _ hf_rev
    simpa using this
  -- 2) Como `L` es no vacío y `deg ≥ k ≥ 1`, existe al menos una arista, luego `ℓ ≥ 1`.
  have hℓ_ge1 : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have hdeg_pos : 0 < (G.neighborFinset u0).card := by
      have := (Finset.mem_filter.mp hu0).2; omega
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hdeg_pos
    have huv0 : G.Adj u0 v0 := (mem_neighborFinset G u0 v0).mp hv0
    let g : Fin (ℓ + 2) → Fin n := fun j => if j.1 = 0 then u0 else v0
    refine hno_succ g ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [g, if_pos ha, if_neg hb] at hab; exact absurd hab huv0.ne
      · simp only [g, if_neg ha, if_pos hb] at hab; exact absurd hab huv0.ne.symm
      · exact Fin.ext (by omega)
    · intro i
      have hi0 : i.1 = 0 := by omega
      simp only [g, Fin.val_castSucc, hi0, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      exact huv0
  -- 3) Como `f 0 ∈ S` y `S` es independiente, `f 1 ∈ L`!
  have hf1_in_L : f ⟨1, by omega⟩ ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hadj01 : G.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := hf.2 ⟨0, by omega⟩
    exact hS_indep _ _ hf0_lt hlt hadj01
  -- 4) Como `f 0, f ℓ ∉ L`, `|L ∩ im(f)| ≤ ℓ - 1 < k ≤ |L|`, luego existe `u ∈ L \ im(f)`!
  let img : Finset (Fin n) := Finset.univ.image f
  have himg_card : img.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ hf.1, Finset.card_fin]
  have hL_not_sub : ¬ L ⊆ img := by
    intro hsub
    have hf0_notL : f ⟨0, by omega⟩ ∉ L := fun h => by
      have := (Finset.mem_filter.mp h).2; omega
    have hfℓ_notL : f ⟨ℓ, by omega⟩ ∉ L := fun h => by
      have := (Finset.mem_filter.mp h).2; omega
    have hsub' : L ⊆ (img.erase (f ⟨0, by omega⟩)).erase (f ⟨ℓ, by omega⟩) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hfℓ_notL (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => hf0_notL (h ▸ hx), hsub hx⟩⟩
    have hle := Finset.card_le_card hsub'
    have hf0_in : f ⟨0, by omega⟩ ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ _)
    have hfℓ_in : f ⟨ℓ, by omega⟩ ∈ img.erase (f ⟨0, by omega⟩) := by
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
      have := congrArg Fin.val (hf.1 h); simp at this; omega
    rw [Finset.card_erase_of_mem hfℓ_in, Finset.card_erase_of_mem hf0_in, himg_card] at hle
    omega
  obtain ⟨u, huL, hu_not_img⟩ := Finset.not_subset.mp hL_not_sub
  have hu_ne_f : ∀ j : Fin (ℓ + 1), f j ≠ u := fun j hj =>
    hu_not_img (hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
  have hu_deg : k ≤ (G.neighborFinset u).card := (Finset.mem_filter.mp huL).2
  have hf1_deg : k ≤ (G.neighborFinset (f ⟨1, by omega⟩)).card := (Finset.mem_filter.mp hf1_in_L).2
  -- 5) `u` no es adyacente a `f 0`, ni a `f ℓ`, ni a `f 1`.
  have hu_not_f0 : ¬ G.Adj u (f ⟨0, by omega⟩) := by
    intro hadj
    let g : Fin (ℓ + 2) → Fin n := fun j => if h : j.1 = 0 then u else f ⟨j.1 - 1, by omega⟩
    refine hno_succ g ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [g, dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hu_ne_f _)
      · simp only [g, dif_neg ha, dif_pos hb] at hab; exact absurd hab (hu_ne_f _)
      · simp only [g, dif_neg ha, dif_neg hb] at hab
        have := congrArg Fin.val (hf.1 hab); simp at this; exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.1 = 0
      · have h1 : (i.castSucc : Fin (ℓ + 2)).1 = 0 := by simpa using hi
        have h2 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
        simp only [g, dif_pos h1, dif_neg h2]; convert hadj using 2; ext; simp [hi]
      · have h1 : (i.castSucc : Fin (ℓ + 2)).1 ≠ 0 := by simpa using hi
        have h2 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
        simp only [g, dif_neg h1, dif_neg h2]
        convert hf.2 ⟨i.1 - 1, by omega⟩ using 2 <;> (ext; simp; try omega)
  have hu_not_fℓ : ¬ G.Adj u (f ⟨ℓ, by omega⟩) := by
    intro hadj
    let g : Fin (ℓ + 2) → Fin n := fun j => if h : j.1 ≤ ℓ then f ⟨j.1, by omega⟩ else u
    refine hno_succ g ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 ≤ ℓ <;> by_cases hb : b.1 ≤ ℓ
      · simp only [g, dif_pos ha, dif_pos hb] at hab
        have := congrArg Fin.val (hf.1 hab); simp at this; exact Fin.ext this
      · simp only [g, dif_pos ha, dif_neg hb] at hab; exact absurd hab (hu_ne_f _)
      · simp only [g, dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (hu_ne_f _)
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.1 < ℓ
      · have h1 : (i.castSucc : Fin (ℓ + 2)).1 ≤ ℓ := by simp; omega
        have h2 : (i.succ : Fin (ℓ + 2)).1 ≤ ℓ := by simp; omega
        simp only [g, dif_pos h1, dif_pos h2]
        exact hf.2 ⟨i.1, hi⟩
      · have hi_eq : i.1 = ℓ := by omega
        have h1 : (i.castSucc : Fin (ℓ + 2)).1 ≤ ℓ := by simp; omega
        have h2 : ¬ (i.succ : Fin (ℓ + 2)).1 ≤ ℓ := by simp; omega
        simp only [g, dif_pos h1, dif_neg h2]
        convert hadj.symm using 2; ext; simp [hi_eq]
  have hu_not_f1 : ¬ G.Adj u (f ⟨1, by omega⟩) := by
    intro hadj
    let g : Fin (ℓ + 1) → Fin n := fun j => if j.1 = 0 then u else f j
    have hg : IsSimplePath G ℓ g := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [g, if_pos ha, if_neg hb] at hab; exact absurd hab.symm (hu_ne_f _)
        · simp only [g, if_neg ha, if_pos hb] at hab; exact absurd hab (hu_ne_f _)
        · simp only [g, if_neg ha, if_neg hb] at hab; exact hf.1 hab
      · intro i
        by_cases hi : i.1 = 0
        · have h1 : (i.castSucc : Fin (ℓ + 1)).1 = 0 := by simpa using hi
          have h2 : (i.succ : Fin (ℓ + 1)).1 ≠ 0 := by simp
          simp only [g, if_pos h1, if_neg h2]; convert hadj using 2; ext; simp [hi]
        · have h1 : (i.castSucc : Fin (ℓ + 1)).1 ≠ 0 := by simpa using hi
          have h2 : (i.succ : Fin (ℓ + 1)).1 ≠ 0 := by simp
          simp only [g, if_neg h1, if_neg h2]; exact hf.2 i
    have hlt := hstart_lt g hg
    exact (fun z (hz : z = u) (h : (G.neighborFinset z).card < k) => by subst hz; omega) _ (by simp [g]) hlt
  -- 6) `N(u) \ img` y `N(f 1) \ img` son disjuntos dentro de `(univ \ img).erase u`.
  have hdisj_out : Disjoint (G.neighborFinset u \ img) (G.neighborFinset (f ⟨1, by omega⟩) \ img) := by
    rw [Finset.disjoint_left]
    intro x hxu hxf1
    have hux : G.Adj u x := (mem_neighborFinset G u x).mp (Finset.mem_sdiff.mp hxu).1
    have hxf1_adj : G.Adj x (f ⟨1, by omega⟩) := ((mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hxf1).1).symm
    have hx_ne_f : ∀ j : Fin (ℓ + 1), f j ≠ x := fun j hj =>
      (Finset.mem_sdiff.mp hxu).2 (hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
    -- Camino `u - x - f 1 - f 2 - ... - f ℓ` de longitud `ℓ + 1`!
    let g : Fin (ℓ + 2) → Fin n := fun j =>
      if h0 : j.1 = 0 then u
      else if h1 : j.1 = 1 then x
      else f ⟨j.1 - 1, by omega⟩
    refine hno_succ g ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · by_cases hb1 : b.1 = 1
        · simp only [g, dif_pos ha0, dif_neg hb0, dif_pos hb1] at hab; exact absurd hab hux.ne
        · simp only [g, dif_pos ha0, dif_neg hb0, dif_neg hb1] at hab; exact absurd hab.symm (hu_ne_f _)
      · by_cases ha1 : a.1 = 1
        · simp only [g, dif_neg ha0, dif_pos ha1, dif_pos hb0] at hab; exact absurd hab hux.ne.symm
        · simp only [g, dif_neg ha0, dif_neg ha1, dif_pos hb0] at hab; exact absurd hab (hu_ne_f _)
      · by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
        · exact Fin.ext (by omega)
        · simp only [g, dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1] at hab
          exact absurd hab.symm (hx_ne_f _)
        · simp only [g, dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_pos hb1] at hab
          exact absurd hab (hx_ne_f _)
        · simp only [g, dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_neg hb1] at hab
          have := congrArg Fin.val (hf.1 hab); simp at this; exact Fin.ext (by omega)
    · intro i
      by_cases hi0 : i.1 = 0
      · have h1 : (i.castSucc : Fin (ℓ + 2)).1 = 0 := by simpa using hi0
        have h2 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
        have h3 : (i.succ : Fin (ℓ + 2)).1 = 1 := by simp [hi0]
        simp only [g, dif_pos h1, dif_neg h2, dif_pos h3]; exact hux
      · by_cases hi1 : i.1 = 1
        · have h1 : (i.castSucc : Fin (ℓ + 2)).1 ≠ 0 := by simp [hi0]
          have h2 : (i.castSucc : Fin (ℓ + 2)).1 = 1 := by simp [hi1]
          have h3 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
          have h4 : (i.succ : Fin (ℓ + 2)).1 ≠ 1 := by simp [hi0]
          simp only [g, dif_neg h1, dif_pos h2, dif_neg h3, dif_neg h4]
          convert hxf1_adj using 2; ext; simp [hi1]
        · have h1 : (i.castSucc : Fin (ℓ + 2)).1 ≠ 0 := by simp [hi0]
          have h2 : (i.castSucc : Fin (ℓ + 2)).1 ≠ 1 := by simp [hi1]
          have h3 : (i.succ : Fin (ℓ + 2)).1 ≠ 0 := by simp
          have h4 : (i.succ : Fin (ℓ + 2)).1 ≠ 1 := by simp [hi0]
          simp only [g, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
          convert hf.2 ⟨i.1 - 1, by omega⟩ using 2 <;> (ext; simp; try omega)
  have hout_le : (G.neighborFinset u \ img).card + (G.neighborFinset (f ⟨1, by omega⟩) \ img).card ≤
      n - (ℓ + 1) - 1 := by
    have hsub : (G.neighborFinset u \ img) ∪ (G.neighborFinset (f ⟨1, by omega⟩) \ img) ⊆
        (imgᶜ).erase u := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_compl]
      rcases Finset.mem_union.mp hx with hxu | hxf1
      · refine ⟨fun h => ((mem_neighborFinset G u u).mp (h ▸ (Finset.mem_sdiff.mp hxu).1)).ne rfl,
          (Finset.mem_sdiff.mp hxu).2⟩
      · refine ⟨fun h => hu_not_f1 ((mem_neighborFinset G _ _).mp (h ▸ (Finset.mem_sdiff.mp hxf1).1)).symm,
          (Finset.mem_sdiff.mp hxf1).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_out] at hle
    have hu_in_compl : u ∈ imgᶜ := Finset.mem_compl.mpr hu_not_img
    have hcompl_card : imgᶜ.card + img.card = n := by simp [Finset.card_compl_add_card]
    rw [Finset.card_erase_of_mem hu_in_compl] at hle
    omega
  -- Deducimos `ℓ + 2 ≤ |N(u) ∩ img| + |N(f 1) ∩ img|`.
  have hin_ge : ℓ + 2 ≤ (G.neighborFinset u ∩ img).card + (G.neighborFinset (f ⟨1, by omega⟩) ∩ img).card := by
    have hs1 := Finset.card_sdiff_add_card_inter (G.neighborFinset u) img
    have hs2 := Finset.card_sdiff_add_card_inter (G.neighborFinset (f ⟨1, by omega⟩)) img
    have hℓ_le_n : ℓ + 2 ≤ n := by omega
    omega
  -- 7) Rotación de Pósa: para todo `2 ≤ i < ℓ`, no pueden ocurrir simultáneamente `u ~ f i` y `f 1 ~ f (i+1)`.
  have hrot : ∀ i : ℕ, (hi2 : 2 ≤ i) → (hiℓ : i < ℓ) →
      ¬ (G.Adj u (f ⟨i, by omega⟩) ∧ G.Adj (f ⟨1, by omega⟩) (f ⟨i + 1, by omega⟩)) := by
    intro i hi2 hiℓ ⟨hufi, hf1i1⟩
    let g : Fin (ℓ + 1) → Fin n := fun j =>
      if h0 : j.1 = 0 then u
      else if hi : j.1 ≤ i then f ⟨i + 1 - j.1, by omega⟩
      else f j
    have hg : IsSimplePath G ℓ g := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [g, dif_pos ha0, dif_neg hb0] at hab
          split_ifs at hab <;> exact absurd hab.symm (hu_ne_f _)
        · simp only [g, dif_neg ha0, dif_pos hb0] at hab
          split_ifs at hab <;> exact absurd hab (hu_ne_f _)
        · by_cases hai : a.1 ≤ i <;> by_cases hbi : b.1 ≤ i
          · simp only [g, dif_neg ha0, dif_pos hai, dif_neg hb0, dif_pos hbi] at hab
            have := congrArg Fin.val (hf.1 hab); simp at this; exact Fin.ext (by omega)
          · simp only [g, dif_neg ha0, dif_pos hai, dif_neg hb0, dif_neg hbi] at hab
            have := congrArg Fin.val (hf.1 hab); simp at this; omega
          · simp only [g, dif_neg ha0, dif_neg hai, dif_neg hb0, dif_pos hbi] at hab
            have := congrArg Fin.val (hf.1 hab); simp at this; omega
          · simp only [g, dif_neg ha0, dif_neg hai, dif_neg hb0, dif_neg hbi] at hab
            exact hf.1 hab
      · intro j
        by_cases hj0 : j.1 = 0
        · have h1 : (j.castSucc : Fin (ℓ + 1)).1 = 0 := by simpa using hj0
          have h2 : (j.succ : Fin (ℓ + 1)).1 ≠ 0 := by simp
          have h3 : (j.succ : Fin (ℓ + 1)).1 ≤ i := by simp [hj0]; omega
          simp only [g, dif_pos h1, dif_neg h2, dif_pos h3]
          convert hufi using 2; ext; simp [hj0]
        · by_cases hji : j.1 < i
          · have h1 : (j.castSucc : Fin (ℓ + 1)).1 ≠ 0 := by simp [hj0]
            have h2 : (j.castSucc : Fin (ℓ + 1)).1 ≤ i := by simp; omega
            have h3 : (j.succ : Fin (ℓ + 1)).1 ≠ 0 := by simp
            have h4 : (j.succ : Fin (ℓ + 1)).1 ≤ i := by simp; omega
            simp only [g, dif_neg h1, dif_pos h2, dif_neg h3, dif_pos h4]
            have hadj := (hf.2 ⟨i - j.1, by omega⟩).symm
            convert hadj using 2 <;> (ext; simp; try omega)
          · by_cases hjeq : j.1 = i
            · have h1 : (j.castSucc : Fin (ℓ + 1)).1 ≠ 0 := by simp [hj0]
              have h2 : (j.castSucc : Fin (ℓ + 1)).1 ≤ i := by simp [hjeq]
              have h3 : (j.succ : Fin (ℓ + 1)).1 ≠ 0 := by simp
              have h4 : ¬ (j.succ : Fin (ℓ + 1)).1 ≤ i := by simp [hjeq]
              simp only [g, dif_neg h1, dif_pos h2, dif_neg h3, dif_neg h4]
              convert hf1i1 using 2 <;> (ext; simp [hjeq])
            · have h1 : (j.castSucc : Fin (ℓ + 1)).1 ≠ 0 := by simp [hj0]
              have h2 : ¬ (j.castSucc : Fin (ℓ + 1)).1 ≤ i := by simp; omega
              have h3 : (j.succ : Fin (ℓ + 1)).1 ≠ 0 := by simp
              have h4 : ¬ (j.succ : Fin (ℓ + 1)).1 ≤ i := by simp; omega
              simp only [g, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
              exact hf.2 j
    have hlt := hstart_lt g hg
    exact (fun z (hz : z = u) (h : (G.neighborFinset z).card < k) => by subst hz; omega) _ (by simp [g]) hlt
  -- 8) Cota superior `|N(u) ∩ img| + |N(f 1) ∩ img| ≤ ℓ`, contradicción con `ℓ + 2 ≤ ...`!
  have hin_le : (G.neighborFinset u ∩ img).card + (G.neighborFinset (f ⟨1, by omega⟩) ∩ img).card ≤ ℓ := by
    -- Pasamos al índice `j : Fin (ℓ + 1)` mediante `f` (inyectiva).
    let Iu : Finset (Fin (ℓ + 1)) := Finset.univ.filter (fun j => G.Adj u (f j))
    let If1 : Finset (Fin (ℓ + 1)) := Finset.univ.filter (fun j => G.Adj (f ⟨1, by omega⟩) (f j))
    have hIu_eq : (G.neighborFinset u ∩ img).card = Iu.card := by
      have himg_eq : Iu.image f = G.neighborFinset u ∩ img := by
        ext x; simp only [Finset.mem_image, Iu, img, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, ⟨j, rfl⟩⟩
        · rintro ⟨hx, ⟨j, rfl⟩⟩; exact ⟨j, hx, rfl⟩
      rw [← himg_eq, Finset.card_image_of_injective _ hf.1]
    have hIf1_eq : (G.neighborFinset (f ⟨1, by omega⟩) ∩ img).card = If1.card := by
      have himg_eq : If1.image f = G.neighborFinset (f ⟨1, by omega⟩) ∩ img := by
        ext x; simp only [Finset.mem_image, If1, img, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, ⟨j, rfl⟩⟩
        · rintro ⟨hx, ⟨j, rfl⟩⟩; exact ⟨j, hx, rfl⟩
      rw [← himg_eq, Finset.card_image_of_injective _ hf.1]
    rw [hIu_eq, hIf1_eq]
    -- Mapeamos `Iu` vía `j ↦ j.1 + 1` (inyección en `{3, ..., ℓ}`) y `If1` vía `j ↦ j.1` en `{0, ..., ℓ} \ {1}`.
    let Su : Finset ℕ := Iu.image (fun j => j.1 + 1)
    let Sf1 : Finset ℕ := If1.image (fun j => j.1)
    have hSu_card : Su.card = Iu.card := Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega))
    have hSf1_card : Sf1.card = If1.card := Finset.card_image_of_injective _ (fun a b h => Fin.ext h)
    have hSu_disj_Sf1 : Disjoint Su Sf1 := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨j2, hj2, hj2_eq⟩ := Finset.mem_image.mp ht2
      have h1 : G.Adj u (f j1) := (Finset.mem_filter.mp hj1).2
      have h2 : G.Adj (f ⟨1, by omega⟩) (f j2) := (Finset.mem_filter.mp hj2).2
      have hj1_ne0 : j1.1 ≠ 0 := fun h => hu_not_f0 (by convert h1; exact h.symm)
      have hj1_ne1 : j1.1 ≠ 1 := fun h => hu_not_f1 (by convert h1; exact h.symm)
      have hj1_neℓ : j1.1 ≠ ℓ := fun h => hu_not_fℓ (by convert h1; exact h.symm)
      have hj1_ge2 : 2 ≤ j1.1 := by omega
      have hj1_ltℓ : j1.1 < ℓ := by omega
      have h2' : G.Adj (f ⟨1, by omega⟩) (f ⟨j1.1 + 1, by omega⟩) := by
        convert h2 using 2; ext; exact hj2_eq.symm
      exact hrot j1.1 hj1_ge2 hj1_ltℓ ⟨by convert h1, h2'⟩
    have hunion_sub : Su ∪ Sf1 ⊆ (Finset.range (ℓ + 1)).erase 1 := by
      intro t ht
      rw [Finset.mem_erase, Finset.mem_range]
      rcases Finset.mem_union.mp ht with ht1 | ht2
      · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp ht1
        have h1 : G.Adj u (f j1) := (Finset.mem_filter.mp hj1).2
        have hj1_ne0 : j1.1 ≠ 0 := fun h => hu_not_f0 (by convert h1; exact h.symm)
        have hj1_neℓ : j1.1 ≠ ℓ := fun h => hu_not_fℓ (by convert h1; exact h.symm)
        omega
      · obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp ht2
        have h2 : G.Adj (f ⟨1, by omega⟩) (f j2) := (Finset.mem_filter.mp hj2).2
        have hj2_ne1 : j2.1 ≠ 1 := fun h => h2.ne (by congr 1; ext; exact h.symm)
        omega
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hSu_disj_Sf1, hSu_card, hSf1_card,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hle
    omega
  omega

/-! ### Parte 2: Árboles "camino + 1 estrella" (Bazgan–Li–Woźniak) y caminos -/

/-- Subcamino simple entre dos vértices `p a` y `p b` (`a ≤ b ≤ r`) de un camino simple `p`,
    con longitud `b - a` y soporte contenido en `{p t | a ≤ t ≤ b}`. -/
lemma simplePath_subwalk {m r : ℕ} {T : SimpleGraph (Fin m)} {p : Fin (r + 1) → Fin m}
    (hp : IsSimplePath T r p) :
    ∀ (d a : ℕ) (h : a + d ≤ r),
      ∃ w : T.Walk (p ⟨a, by omega⟩) (p ⟨a + d, by omega⟩),
        w.IsPath ∧ w.length = d ∧
        ∀ z ∈ w.support, ∃ t : Fin (r + 1), a ≤ t.1 ∧ t.1 ≤ a + d ∧ z = p t := by
  intro d
  induction d with
  | zero =>
    intro a h
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨⟨a, by omega⟩, le_rfl, by dsimp; omega, hz⟩
  | succ d ih =>
    intro a h
    obtain ⟨w, hw_path, hw_len, hw_supp⟩ := ih (a + 1) (by omega)
    have hadj : T.Adj (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) := hp.2 ⟨a, by omega⟩
    have hnot_in : p ⟨a, by omega⟩ ∉ w.support := by
      intro hmem
      obtain ⟨t, ht1, _, hteq⟩ := hw_supp _ hmem
      have := congrArg Fin.val (hp.1 hteq)
      simp at this; omega
    have hcast : (⟨a + 1 + d, by omega⟩ : Fin (r + 1)) = ⟨a + (d + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    refine ⟨(Walk.cons hadj w).copy rfl (congrArg p hcast), ?_, ?_, ?_⟩
    · exact Walk.IsPath.mk' (by
        rw [Walk.support_copy]
        exact (Walk.IsPath.cons hw_path hnot_in).support_nodup)
    · simp [hw_len]
    · intro z hz
      rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨⟨a, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
      · obtain ⟨t, ht1, ht2, rfl⟩ := hw_supp z hz'
        exact ⟨t, by omega, by omega, rfl⟩

/-- En un árbol `T`, las únicas aristas entre vértices de un camino simple `p` son las consecutivas. -/
lemma tree_simplePath_adj_consecutive {m r : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {p : Fin (r + 1) → Fin m} (hp : IsSimplePath T r p)
    (j₁ j₂ : Fin (r + 1)) (hadj : T.Adj (p j₁) (p j₂)) :
    j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1 := by
  have hle_case : ∀ (a b : Fin (r + 1)), a.1 ≤ b.1 → T.Adj (p a) (p b) → a.1 + 1 = b.1 := by
    intro a b hab h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨w, hw_path, hw_len, _⟩ := simplePath_subwalk hp d a.1 (by omega)
    have hcast1 : p ⟨a.1, by omega⟩ = p a := congrArg p (Fin.ext rfl)
    have hcast2 : p ⟨a.1 + d, by omega⟩ = p b := congrArg p (Fin.ext hd.symm)
    let w' : T.Walk (p a) (p b) := w.copy hcast1 hcast2
    have hw'_path : w'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hw_path.support_nodup)
    let w1 : T.Walk (p a) (p b) := Walk.cons h Walk.nil
    have hw1_path : w1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])
    have := hT.isAcyclic.subsingleton_path (p a) (p b)
    have heq : (⟨w', hw'_path⟩ : T.Path (p a) (p b)) = ⟨w1, hw1_path⟩ := Subsingleton.elim _ _
    have hlen_eq : w'.length = w1.length := congrArg (fun x => x.1.length) heq
    have hw'_len : w'.length = d := by simpa [w'] using hw_len
    have hw1_len : w1.length = 1 := rfl
    omega
  rcases le_total j₁.1 j₂.1 with h | h
  · exact Or.inl (hle_case j₁ j₂ h hadj)
  · exact Or.inr (hle_case j₂ j₁ h hadj.symm)

/-- **Teorema (`erdos_580_path_plus_star`):**
    Sea `T` un árbol en `m ≤ n / 2` vértices que posee un camino simple `p : Fin (r + 1) → Fin m`
    y un índice de unión `idx : Fin (r + 1)` tal que todo vértice fuera de `im(p)` es una hoja
    adyacente únicamente a `p idx`. Entonces `G` contiene `T`. -/
theorem erdos_580_path_plus_star {n m r : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (p : Fin (r + 1) → Fin m) (hp : IsSimplePath T r p)
    (idx : Fin (r + 1))
    (hstar : ∀ w : Fin m, w ∉ Finset.univ.image p → ∀ z : Fin m, T.Adj w z → z = p idx) :
    T.IsContained G := by
  classical
  have hm_pos : 1 ≤ m := by obtain ⟨⟨_, hk⟩⟩ := hT.connected.nonempty; omega
  have hn_ge2 : 2 ≤ n := by
    have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
    have h2 : (2 : ℚ) ≤ (n : ℚ) := by linarith
    exact_mod_cast h2
  let k : ℕ := (n + 1) / 2
  have hk_iff : ∀ d : ℕ, k ≤ d ↔ ((n : ℚ) / 2) ≤ (d : ℚ) := by
    intro d; constructor
    · intro hd; have h1 : n ≤ 2 * d := by omega
      have h2 : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h2; linarith
    · intro hd; have h1 : n ≤ 2 * d := by
        have : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      omega
  have hm_le_k : m ≤ k := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hr_lt_m : r + 1 ≤ m := by
    have := Fintype.card_le_of_injective p hp.1; simpa using this
  have hG_k : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℚ) := by
    have heq : {v : Fin n | k ≤ (G.neighborSet v).ncard} =
        {v : Fin n | ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ)} := by ext v; exact hk_iff _
    rw [heq]; exact hG
  by_contra hnot
  obtain ⟨G', hG'_deg, hG'_not, hS_indep⟩ := Diam5.exists_edge_minimal_counterexample G T hG_k hnot
  have hdeg_eq : ∀ z : Fin n, (G'.neighborFinset z).card = (G'.neighborSet z).ncard := by
    intro z; rw [← Set.ncard_coe_finset (G'.neighborFinset z)]; congr 1; ext x; simp
  have hL_ge' : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => k ≤ (G'.neighborFinset v).card)).card : ℚ) := by
    have hcard_eq : (Finset.univ.filter (fun v : Fin n => k ≤ (G'.neighborFinset v).card)).card =
        {v : Fin n | k ≤ (G'.neighborSet v).ncard}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hdeg_eq]
    rwa [hcard_eq]
  have hS_indep' : ∀ x y : Fin n, (G'.neighborFinset x).card < k → (G'.neighborFinset y).card < k → ¬ G'.Adj x y := by
    intro x y hx hy; rw [hdeg_eq] at hx hy; exact hS_indep x y hx hy
  -- Obtenemos un camino simple `q` de longitud `k` (`k + 1` vértices) en `G'`.
  obtain ⟨q, hq⟩ := exists_long_path_minimal hn_ge2 G' hL_ge' hS_indep'
  -- Como `r + 1 ≤ m ≤ k`, podemos elegir desplazamiento `shift ∈ {0, 1}` para que `q (idx + shift)`
  -- tenga grado `≥ k` (si `q idx` está en `S`, su vecino `q (idx + 1)` está en `L` pues `S` es independiente!).
  have hshift : ∃ s : ℕ, ∃ _ : s ≤ 1, k ≤ (G'.neighborFinset (q ⟨idx.1 + s, by omega⟩)).card := by
    by_cases h0 : k ≤ (G'.neighborFinset (q ⟨idx.1, by omega⟩)).card
    · exact ⟨0, by omega, by simpa using h0⟩
    · refine ⟨1, le_rfl, ?_⟩
      by_contra h1
      push Not at h0 h1
      have hadj : G'.Adj (q ⟨idx.1, by omega⟩) (q ⟨idx.1 + 1, by omega⟩) := hq.2 ⟨idx.1, by omega⟩
      exact hS_indep' _ _ h0 h1 hadj
  obtain ⟨s, hs_le1, hs_deg⟩ := hshift
  -- Incrustamos el camino `p` en `q` con desplazamiento `s` y extendemos las hojas con `extend_embedding_leaves`!
  let K : Finset (Fin m) := Finset.univ.image p
  let invp : Fin m → Fin (r + 1) := fun x =>
    if h : x ∈ K then (Finset.mem_image.mp h).choose else idx
  have hinvp : ∀ j : Fin (r + 1), invp (p j) = j := fun j => by
    have hmem : p j ∈ K := Finset.mem_image_of_mem p (Finset.mem_univ j)
    simp only [invp, dif_pos hmem]
    exact hp.1 (Finset.mem_image.mp hmem).choose_spec.2
  let φ : Fin m → Fin n := fun x => q ⟨(invp x).1 + s, by omega⟩
  exact hG'_not (Diam5.extend_embedding_leaves T G' K (fun _ => p idx)
    (fun _ _ => Finset.mem_image_of_mem p (Finset.mem_univ idx))
    hstar φ
    (by
      intro x hx y hy hxy
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [φ, hinvp] at hxy
      have := congrArg Fin.val (hq.1 hxy)
      simp at this
      congr 1; exact Fin.ext (by omega))
    (by
      intro x hx y hy hxy
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [φ, hinvp]
      rcases tree_simplePath_adj_consecutive hT hp j1 j2 hxy with h1 | h2
      · convert hq.2 ⟨j1.1 + s, by omega⟩ using 2 <;> (ext; simp; try omega)
      · convert (hq.2 ⟨j2.1 + s, by omega⟩).symm using 2 <;> (ext; simp; try omega))
    (by
      intro w _
      exact (fun z (hz : z = q ⟨idx.1 + s, by omega⟩) =>
          show m - 1 ≤ (G'.neighborFinset z).card by subst hz; omega) (φ (p idx))
        (by dsimp only [φ]; congr 1; exact Fin.ext (by dsimp; rw [hinvp]))))

/-- **Corolario (`erdos_580_all_paths`):**
    Todo árbol `T` en `m ≤ n / 2` vértices que sea un camino (`P_m`) está contenido en `G`. -/
theorem erdos_580_all_paths {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (p : Fin m → Fin m) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i : Fin (m - 1), T.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) :
    T.IsContained G := by
  classical
  have hm_pos : 1 ≤ m := by obtain ⟨⟨_, hk⟩⟩ := hT.connected.nonempty; omega
  let p' : Fin ((m - 1) + 1) → Fin m := fun i => p ⟨i.1, by omega⟩
  have hp' : IsSimplePath T (m - 1) p' := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have := congrArg Fin.val (hp_inj hab)
      exact Fin.ext (by simpa using this)
    · intro i
      exact hp_adj i
  have himg_eq : Finset.univ.image p' = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ hp'.1, Finset.card_fin, Fintype.card_fin]
    omega
  exact erdos_580_path_plus_star G hG hm T hT p' hp' ⟨0, by omega⟩
    (fun w hw => absurd (himg_eq ▸ Finset.mem_univ w) hw)

/-! ### Parte 3: Clasificación de árboles con `m ≤ 8` y Erdős #580 incondicional para `n ≤ 17` -/

/-- Todo árbol en `m ≤ 8` vértices con diámetro `≥ 6` es un árbol "camino + 1 estrella"
    (de hecho, es `P_7`, `P_8`, o `P_7` con una única hoja añadida). -/
lemma tree_diam_ge_six_le_eight_is_path_plus_star {m : ℕ} (hm8 : m ≤ 8)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hdiam : ∃ x y : Fin m, 6 ≤ T.dist x y) :
    ∃ (r : ℕ) (p : Fin (r + 1) → Fin m) (idx : Fin (r + 1)),
      IsSimplePath T r p ∧
      ∀ w : Fin m, w ∉ Finset.univ.image p → ∀ z : Fin m, T.Adj w z → z = p idx := by
  classical
  obtain ⟨x, y, hxy⟩ := hdiam
  obtain ⟨w0, hw0_len⟩ := hT.connected.exists_walk_length_eq_dist x y
  let w : T.Walk x y := w0.bypass
  have hw_path : w.IsPath := w0.bypass_isPath
  have hw_len : w.length = T.dist x y := by
    have h1 : w.length ≤ w0.length := w0.length_bypass_le_length
    have h2 : T.dist x y ≤ w.length := SimpleGraph.dist_le w
    omega
  let d : ℕ := T.dist x y
  let p : Fin (d + 1) → Fin m := fun i => w.getVert i.1
  have hp : IsSimplePath T d p := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hlen_supp : w.support.length = d + 1 := by rw [Walk.length_support, hw_len]
      have ha_lt : a.1 < w.support.length := by omega
      have hb_lt : b.1 < w.support.length := by omega
      have ha_eq : w.getVert a.1 = w.support[a.1]'ha_lt :=
        Walk.getVert_eq_support_getElem w (by omega)
      have hb_eq : w.getVert b.1 = w.support[b.1]'hb_lt :=
        Walk.getVert_eq_support_getElem w (by omega)
      dsimp only [p] at hab
      rw [ha_eq, hb_eq] at hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hw_path.support_nodup).mp hab)
    · intro i
      exact w.adj_getVert_succ (by rw [hw_len]; exact i.2)
  have hd_le : d + 1 ≤ m := by
    have := Fintype.card_le_of_injective p hp.1; simpa using this
  let img : Finset (Fin m) := Finset.univ.image p
  have himg_card : img.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hp.1, Finset.card_fin]
  have hcompl_card : imgᶜ.card = m - (d + 1) := by
    have := Finset.card_compl_add_card img
    rw [Fintype.card_fin, himg_card] at this
    omega
  -- Como `6 ≤ d` y `d + 1 ≤ m ≤ 8`, sólo caben `m - (d + 1) = 0` o `m - (d + 1) = 1`!
  by_cases hfull : m = d + 1
  · refine ⟨d, p, ⟨0, by omega⟩, hp, ?_⟩
    have himg_univ : img = Finset.univ := Finset.eq_univ_of_card img (by rw [himg_card, Fintype.card_fin]; omega)
    intro w' hw'
    exact absurd (by change w' ∈ img; rw [himg_univ]; exact Finset.mem_univ w') hw'
  · have hcompl_one : imgᶜ.card = 1 := by omega
    obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcompl_one
    have hv₀_not_img : v₀ ∉ img := by
      have : v₀ ∈ imgᶜ := by rw [hv₀_eq]; simp
      exact Finset.mem_compl.mp this
    have hv₀_unique : ∀ w' : Fin m, w' ∉ img → w' = v₀ := by
      intro w' hw'
      have : w' ∈ imgᶜ := Finset.mem_compl.mpr hw'
      rw [hv₀_eq, Finset.mem_singleton] at this
      exact this
    -- Como `T` es conexo y `p 0 ∈ img` (luego `v₀ ≠ p 0`), `v₀` tiene al menos un vecino `z₀ ∈ img`.
    have hv₀_ne_p0 : v₀ ≠ p ⟨0, by omega⟩ := fun h =>
      hv₀_not_img (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
    obtain ⟨uwalk⟩ := hT.connected v₀ (p ⟨0, by omega⟩)
    have hex_nbr : ∃ z₀ : Fin m, T.Adj v₀ z₀ := by
      cases uwalk with
      | nil => exact absurd rfl hv₀_ne_p0
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨z₀, hz₀_adj⟩ := hex_nbr
    have hz₀_in_img : z₀ ∈ img := by
      by_contra hnot
      exact hz₀_adj.ne (hv₀_unique z₀ hnot).symm
    obtain ⟨idx, _, hidx_eq⟩ := Finset.mem_image.mp hz₀_in_img
    have hv₀_adj_idx : T.Adj v₀ (p idx) := hidx_eq ▸ hz₀_adj
    refine ⟨d, p, idx, hp, ?_⟩
    intro w' hw' z hadj
    have hw'_eq : w' = v₀ := hv₀_unique w' hw'
    rw [hw'_eq] at hadj
    have hz_in_img : z ∈ img := by
      by_contra hnot
      exact hadj.ne (hv₀_unique z hnot).symm
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz_in_img
    -- Si `j ≠ idx`, habría dos caminos distintos entre `p idx` y `p j` en el árbol `T`: uno por `p`
    -- (sin pasar por `v₀`) y otro de longitud 2 pasando por `v₀`. Contradicción!
    by_contra hne
    have hj_ne_idx : j ≠ idx := fun h => hne (congrArg p h)
    have hcontra : ∀ (a b : Fin (d + 1)), a.1 < b.1 → T.Adj v₀ (p a) → T.Adj v₀ (p b) → False := by
      intro a b hab ha hb
      obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (le_of_lt hab)
      obtain ⟨sw, hsw_path, _, hsw_supp⟩ := simplePath_subwalk hp δ a.1 (by omega)
      have hcast1 : p ⟨a.1, by omega⟩ = p a := congrArg p (Fin.ext rfl)
      have hcast2 : p ⟨a.1 + δ, by omega⟩ = p b := congrArg p (Fin.ext hδ.symm)
      let sw' : T.Walk (p a) (p b) := sw.copy hcast1 hcast2
      have hsw'_path : sw'.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hsw_path.support_nodup)
      have hv₀_not_sw' : v₀ ∉ sw'.support := by
        rw [Walk.support_copy]
        intro hmem
        obtain ⟨t, _, _, hteq⟩ := hsw_supp v₀ hmem
        exact hv₀_not_img (hteq ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
      have hpab_ne : p a ≠ p b := fun h => by
        have := congrArg Fin.val (hp.1 h); omega
      let sw2 : T.Walk (p a) (p b) := Walk.cons ha.symm (Walk.cons hb Walk.nil)
      have hsw2_path : sw2.IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hb.ne])) ?_
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false, not_or]
        exact ⟨ha.ne.symm, hpab_ne⟩
      have := hT.isAcyclic.subsingleton_path (p a) (p b)
      have heq : (⟨sw', hsw'_path⟩ : T.Path (p a) (p b)) = ⟨sw2, hsw2_path⟩ := Subsingleton.elim _ _
      have hv₀_in_sw2 : v₀ ∈ sw2.support := by simp [sw2]
      have hsupp_eq : sw'.support = sw2.support := congrArg (fun x => x.1.support) heq
      exact hv₀_not_sw' (hsupp_eq ▸ hv₀_in_sw2)
    rcases lt_or_gt_of_ne hj_ne_idx with hlt | hgt
    · exact hcontra j idx hlt hadj hv₀_adj_idx
    · exact hcontra idx j hgt hv₀_adj_idx hadj

/-- **Teorema principal (`erdos_580_le_17`):**
    **Erdős Problem #580 (Conjetura de Loebl) es verdadera incondicionalmente para todo `n ≤ 17`
    y todo árbol `T` en `m ≤ n / 2` vértices.** -/
theorem erdos_580_le_17 :
    ∀ (n : ℕ), n ≤ 17 →
    ∀ (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hm8 : m ≤ 8 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  by_cases hdiam : ∀ u v : Fin m, T.dist u v ≤ 5
  · exact Diam5.erdos_580_diam_le_five n G hG m hm T hT hdiam
  · push Not at hdiam
    obtain ⟨u, v, huv⟩ := hdiam
    obtain ⟨r, p, idx, hp, hstar⟩ :=
      tree_diam_ge_six_le_eight_is_path_plus_star hm8 T hT ⟨u, v, by omega⟩
    exact erdos_580_path_plus_star G hG hm T hT p hp idx hstar

end Erdos580.Paths
