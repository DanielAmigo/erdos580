import Erdos580.Diam5

/-!
# Demostración de Piguet–Stein (2008): Descomposición y Pasos 1–7

Este módulo formaliza la demostración completa de la Sección 4 de
Piguet & Stein (`arXiv:0712.3382`, *Electron. J. Combin.* 15 (2008), #R106).
-/

open SimpleGraph

namespace Erdos580.Diam5

/-! ### Parte 2: Descomposición estructural de un árbol de diámetro ≤ 5 -/

/-- Descomposición de un árbol `T` en `Fin m` alrededor de una arista central `r₁ ~ r₂`
    (donde todo vértice está a distancia `≤ 2` de `r₁` o de `r₂`), siguiendo exactamente
    la notación de Piguet–Stein: `V₁, V₂, W₁, W₂, V₁', V₂'`. -/
structure Diam5Decomp {m : ℕ} (T : SimpleGraph (Fin m)) where
  r₁ : Fin m
  r₂ : Fin m
  hr : T.Adj r₁ r₂
  hdist : ∀ v : Fin m, T.dist v r₁ ≤ 2 ∨ T.dist v r₂ ≤ 2

namespace Diam5Decomp

variable {m : ℕ} {T : SimpleGraph (Fin m)} (D : Diam5Decomp T)

open Classical in
/-- `V₁ = N_T(r₁) \ {r₂}` -/
noncomputable def V₁ : Finset (Fin m) :=
  Finset.univ.filter (fun v => v ≠ D.r₂ ∧ T.Adj D.r₁ v)

open Classical in
/-- `V₂ = N_T(r₂) \ {r₁}` -/
noncomputable def V₂ : Finset (Fin m) :=
  Finset.univ.filter (fun v => v ≠ D.r₁ ∧ T.Adj D.r₂ v)

open Classical in
/-- Hojas de `a ∈ V₁`: `leaves₁ a = N_T(a) \ {r₁}` -/
noncomputable def leaves₁ (a : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun w => w ≠ D.r₁ ∧ T.Adj a w)

open Classical in
/-- Hojas de `b ∈ V₂`: `leaves₂ b = N_T(b) \ {r₂}` -/
noncomputable def leaves₂ (b : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun w => w ≠ D.r₂ ∧ T.Adj b w)

open Classical in
/-- `W₁ = N_T(V₁) \ {r₁} = ⋃_{a ∈ V₁} leaves₁ a` -/
noncomputable def W₁ : Finset (Fin m) := D.V₁.biUnion D.leaves₁

open Classical in
/-- `W₂ = N_T(V₂) \ {r₂} = ⋃_{b ∈ V₂} leaves₂ b` -/
noncomputable def W₂ : Finset (Fin m) := D.V₂.biUnion D.leaves₂

open Classical in
/-- `V₁' = {a ∈ V₁ | leaves₁ a ≠ ∅}` -/
noncomputable def V₁' : Finset (Fin m) := D.V₁.filter (fun a => (D.leaves₁ a).Nonempty)

open Classical in
/-- `V₂' = {b ∈ V₂ | leaves₂ b ≠ ∅}` -/
noncomputable def V₂' : Finset (Fin m) := D.V₂.filter (fun b => (D.leaves₂ b).Nonempty)

/-- Intercambiar `r₁` y `r₂` da una descomposición simétrica. -/
def swap : Diam5Decomp T where
  r₁ := D.r₂
  r₂ := D.r₁
  hr := D.hr.symm
  hdist := fun v => (D.hdist v).symm

lemma swap_V₁ : D.swap.V₁ = D.V₂ := rfl

lemma swap_V₂ : D.swap.V₂ = D.V₁ := rfl

lemma swap_leaves₁ : D.swap.leaves₁ = D.leaves₂ := rfl

lemma swap_leaves₂ : D.swap.leaves₂ = D.leaves₁ := rfl

lemma swap_W₁ : D.swap.W₁ = D.W₂ := by
  classical simp [W₁, W₂, swap_V₁, swap_leaves₁]

lemma swap_W₂ : D.swap.W₂ = D.W₁ := by
  classical simp [W₁, W₂, swap_V₂, swap_leaves₂]

lemma swap_V₁' : D.swap.V₁' = D.V₂' := rfl

lemma swap_V₂' : D.swap.V₂' = D.V₁' := rfl

lemma V₁'_subset_V₁ : D.V₁' ⊆ D.V₁ := by
  classical exact Finset.filter_subset _ _

lemma V₂'_subset_V₂ : D.V₂' ⊆ D.V₂ := by
  classical exact Finset.filter_subset _ _

lemma W₁_eq_biUnion_V₁' : D.W₁ = D.V₁'.biUnion D.leaves₁ := by
  classical
  ext w
  simp only [W₁, V₁', Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨a, ha, hw⟩; exact ⟨a, ⟨ha, ⟨w, hw⟩⟩, hw⟩
  · rintro ⟨a, ⟨ha, _⟩, hw⟩; exact ⟨a, ha, hw⟩

lemma W₂_eq_biUnion_V₂' : D.W₂ = D.V₂'.biUnion D.leaves₂ := by
  simpa [swap_W₁, swap_V₁', swap_leaves₁] using D.swap.W₁_eq_biUnion_V₁'

-- Propiedades de disjuntividad y clasificación de aristas cuando `T.IsTree`.

lemma r₁_notMem_V₁ : D.r₁ ∉ D.V₁ := by classical simp [V₁]
lemma r₂_notMem_V₁ : D.r₂ ∉ D.V₁ := by classical simp [V₁]
lemma r₁_notMem_V₂ : D.r₁ ∉ D.V₂ := by classical simp [V₂]
lemma r₂_notMem_V₂ : D.r₂ ∉ D.V₂ := by classical simp [V₂]

lemma V₁_disj_V₂ (hT : T.IsTree) : Disjoint D.V₁ D.V₂ := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact tree_no_triangle hT D.hr (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp hv1).2.2.symm

lemma r₁_notMem_W₁ : D.r₁ ∉ D.W₁ := by
  classical simp [W₁, leaves₁]

lemma r₂_notMem_W₁ (hT : T.IsTree) : D.r₂ ∉ D.W₁ := by
  classical
  simp only [W₁, Finset.mem_biUnion, leaves₁, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  intro a ha _ har2
  exact tree_no_triangle hT D.hr har2.symm (Finset.mem_filter.mp ha).2.2.symm

lemma r₁_notMem_W₂ (hT : T.IsTree) : D.r₁ ∉ D.W₂ := by
  rw [← D.swap_W₁]
  exact D.swap.r₂_notMem_W₁ hT

lemma r₂_notMem_W₂ : D.r₂ ∉ D.W₂ := by
  rw [← D.swap_W₁]
  exact D.swap.r₁_notMem_W₁

lemma V₁_disj_W₁ (hT : T.IsTree) : Disjoint D.V₁ D.W₁ := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hvW
  rw [W₁, Finset.mem_biUnion] at hvW
  obtain ⟨a, ha1, hva⟩ := hvW
  exact tree_no_triangle hT (Finset.mem_filter.mp ha1).2.2 (Finset.mem_filter.mp hva).2.2
    (Finset.mem_filter.mp hv1).2.2.symm

lemma V₂_disj_W₁ (hT : T.IsTree) : Disjoint D.V₂ D.W₁ := by
  classical
  rw [Finset.disjoint_left]
  intro v hv2 hvW
  rw [W₁, Finset.mem_biUnion] at hvW
  obtain ⟨a, ha1, hva⟩ := hvW
  have hne1 : D.r₁ ≠ v := (Finset.mem_filter.mp hva).2.1.symm
  have hne2 : D.r₂ ≠ a := (Finset.mem_filter.mp ha1).2.1.symm
  exact tree_no_four_cycle hT D.hr (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp hva).2.2.symm
    (Finset.mem_filter.mp ha1).2.2.symm hne1 hne2

lemma V₁_disj_W₂ (hT : T.IsTree) : Disjoint D.V₁ D.W₂ := by
  simpa [swap_V₂, swap_W₁] using D.swap.V₂_disj_W₁ hT

lemma V₂_disj_W₂ (hT : T.IsTree) : Disjoint D.V₂ D.W₂ := by
  simpa [swap_V₁, swap_W₁] using D.swap.V₁_disj_W₁ hT

lemma W₁_disj_W₂ (hT : T.IsTree) : Disjoint D.W₁ D.W₂ := by
  classical
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [W₁, Finset.mem_biUnion] at hw1
  rw [W₂, Finset.mem_biUnion] at hw2
  obtain ⟨a, ha1, hwa⟩ := hw1
  obtain ⟨b, hb2, hwb⟩ := hw2
  have ha_ne_r2 : a ≠ D.r₂ := (Finset.mem_filter.mp ha1).2.1
  have hb_ne_r1 : b ≠ D.r₁ := (Finset.mem_filter.mp hb2).2.1
  have hw_ne_r1 : w ≠ D.r₁ := (Finset.mem_filter.mp hwa).2.1
  have hw_ne_r2 : w ≠ D.r₂ := (Finset.mem_filter.mp hwb).2.1
  have ha_ne_b : a ≠ b := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) ha1 (h ▸ hb2)
  exact tree_no_five_cycle hT D.hr (Finset.mem_filter.mp hb2).2.2 (Finset.mem_filter.mp hwb).2.2
    (Finset.mem_filter.mp hwa).2.2.symm (Finset.mem_filter.mp ha1).2.2.symm
    hb_ne_r1.symm hw_ne_r1.symm hw_ne_r2.symm ha_ne_r2.symm ha_ne_b.symm

lemma leaves₁_disj (hT : T.IsTree) :
    ∀ a ∈ D.V₁, ∀ b ∈ D.V₁, a ≠ b → Disjoint (D.leaves₁ a) (D.leaves₁ b) := by
  classical
  intro a ha b hb hab
  rw [Finset.disjoint_left]
  intro w hwa hwb
  exact tree_no_four_cycle hT (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hwa).2.2
    (Finset.mem_filter.mp hwb).2.2.symm (Finset.mem_filter.mp hb).2.2.symm
    (Finset.mem_filter.mp hwa).2.1.symm hab

lemma leaves₂_disj (hT : T.IsTree) :
    ∀ a ∈ D.V₂, ∀ b ∈ D.V₂, a ≠ b → Disjoint (D.leaves₂ a) (D.leaves₂ b) := by
  simpa [swap_V₁, swap_leaves₁] using D.swap.leaves₁_disj hT

/-- Todo vértice de `Fin m` cae en exactamente una de las 5 piezas `{r₁, r₂}, V₁, V₂, W₁, W₂`. -/
lemma cover (hT : T.IsTree) (v : Fin m) :
    v = D.r₁ ∨ v = D.r₂ ∨ v ∈ D.V₁ ∨ v ∈ D.V₂ ∨ v ∈ D.W₁ ∨ v ∈ D.W₂ := by
  classical
  rcases D.hdist v with h1 | h2
  · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v D.r₁
    have hlen : p.length ≤ 2 := by omega
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w1 _ hvw rest =>
      cases rest with
      | nil =>
        by_cases hvr2 : v = D.r₂
        · exact Or.inr (Or.inl hvr2)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr2, hvw.symm⟩)))
      | cons hwr1 rest2 =>
        cases rest2 with
        | nil =>
          by_cases hvr1 : v = D.r₁
          · exact Or.inl hvr1
          · by_cases hw1r2 : w1 = D.r₂
            · subst hw1r2
              exact Or.inr (Or.inr (Or.inr (Or.inl
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr1, hvw.symm⟩))))
            · right; right; right; right; left
              rw [W₁, Finset.mem_biUnion]
              exact ⟨w1, Finset.mem_filter.mpr ⟨Finset.mem_univ w1, hw1r2, hwr1.symm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr1, hvw.symm⟩⟩
        | cons _ _ => simp at hlen
  · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v D.r₂
    have hlen : p.length ≤ 2 := by omega
    cases p with
    | nil => exact Or.inr (Or.inl rfl)
    | @cons _ w1 _ hvw rest =>
      cases rest with
      | nil =>
        by_cases hvr1 : v = D.r₁
        · exact Or.inl hvr1
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr1, hvw.symm⟩))))
      | cons hwr2 rest2 =>
        cases rest2 with
        | nil =>
          by_cases hvr2 : v = D.r₂
          · exact Or.inr (Or.inl hvr2)
          · by_cases hw1r1 : w1 = D.r₁
            · subst hw1r1
              exact Or.inr (Or.inr (Or.inl
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr2, hvw.symm⟩)))
            · right; right; right; right; right
              rw [W₂, Finset.mem_biUnion]
              exact ⟨w1, Finset.mem_filter.mpr ⟨Finset.mem_univ w1, hw1r1, hwr2.symm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr2, hvw.symm⟩⟩
        | cons _ _ => simp at hlen

/-- Conteo total de vértices: `2 + |V₁| + |V₂| + |W₁| + |W₂| = m`. -/
lemma card_total (hT : T.IsTree) :
    2 + D.V₁.card + D.V₂.card + D.W₁.card + D.W₂.card = m := by
  classical
  have hpart : ({D.r₁, D.r₂} : Finset (Fin m)) ∪ D.V₁ ∪ D.V₂ ∪ D.W₁ ∪ D.W₂ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases D.cover hT v with rfl | rfl | h1 | h2 | h3 | h4 <;> tauto
  have hd1 : Disjoint ({D.r₁, D.r₂} : Finset (Fin m)) D.V₁ := by
    rw [Finset.disjoint_left]; intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exact D.r₁_notMem_V₁; exact D.r₂_notMem_V₁
  have hd2 : Disjoint (({D.r₁, D.r₂} : Finset (Fin m)) ∪ D.V₁) D.V₂ := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, D.V₁_disj_V₂ hT⟩
    rw [Finset.disjoint_left]; intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exact D.r₁_notMem_V₂; exact D.r₂_notMem_V₂
  have hd3 : Disjoint (({D.r₁, D.r₂} : Finset (Fin m)) ∪ D.V₁ ∪ D.V₂) D.W₁ := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨?_, D.V₁_disj_W₁ hT⟩, D.V₂_disj_W₁ hT⟩
    rw [Finset.disjoint_left]; intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exact D.r₁_notMem_W₁; exact D.r₂_notMem_W₁ hT
  have hd4 : Disjoint (({D.r₁, D.r₂} : Finset (Fin m)) ∪ D.V₁ ∪ D.V₂ ∪ D.W₁) D.W₂ := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨⟨?_, D.V₁_disj_W₂ hT⟩, D.V₂_disj_W₂ hT⟩, D.W₁_disj_W₂ hT⟩
    rw [Finset.disjoint_left]; intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exact D.r₁_notMem_W₂ hT; exact D.r₂_notMem_W₂
  have hc := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_pair D.hr.ne, Finset.card_fin] at hc
  exact hc

lemma card_V₁'_le_W₁ (hT : T.IsTree) : D.V₁'.card ≤ D.W₁.card := by
  classical
  rw [D.W₁_eq_biUnion_V₁', Finset.card_biUnion (fun a ha b hb hab =>
    D.leaves₁_disj hT a (D.V₁'_subset_V₁ ha) b (D.V₁'_subset_V₁ hb) hab)]
  calc
    D.V₁'.card = ∑ _a ∈ D.V₁', 1 := by simp
    _ ≤ ∑ a ∈ D.V₁', (D.leaves₁ a).card :=
      Finset.sum_le_sum fun a ha => Finset.card_pos.mpr (Finset.mem_filter.mp ha).2

lemma card_V₂'_le_W₂ (hT : T.IsTree) : D.V₂'.card ≤ D.W₂.card := by
  simpa [swap_V₁', swap_W₁] using D.swap.card_V₁'_le_W₁ hT

/-- En `T`, toda arista `T.Adj x y` es una de: `{r₁, r₂}`, `{r₁, V₁}`, `{r₂, V₂}`,
    `{a ∈ V₁', leaves₁ a}`, o `{b ∈ V₂', leaves₂ b}`. -/
lemma adj_cases (hT : T.IsTree) {x y : Fin m} (hxy : T.Adj x y) :
    (x = D.r₁ ∧ y = D.r₂) ∨ (x = D.r₂ ∧ y = D.r₁) ∨
    (x = D.r₁ ∧ y ∈ D.V₁) ∨ (y = D.r₁ ∧ x ∈ D.V₁) ∨
    (x = D.r₂ ∧ y ∈ D.V₂) ∨ (y = D.r₂ ∧ x ∈ D.V₂) ∨
    (x ∈ D.V₁' ∧ y ∈ D.leaves₁ x) ∨ (y ∈ D.V₁' ∧ x ∈ D.leaves₁ y) ∨
    (x ∈ D.V₂' ∧ y ∈ D.leaves₂ x) ∨ (y ∈ D.V₂' ∧ x ∈ D.leaves₂ y) := by
  classical
  -- Helpers para descartar aristas prohibidas en cada bloque.
  have hNoW1_W1 : ∀ u ∈ D.W₁, ∀ v ∈ D.W₁, T.Adj u v → False := by
    intro u hu v hv huv
    rw [W₁, Finset.mem_biUnion] at hu hv
    obtain ⟨a, ha, hua⟩ := hu; obtain ⟨b, hb, hvb⟩ := hv
    have har1 : T.Adj D.r₁ a := (Finset.mem_filter.mp ha).2.2
    have hbr1 : T.Adj D.r₁ b := (Finset.mem_filter.mp hb).2.2
    have hau : T.Adj a u := (Finset.mem_filter.mp hua).2.2
    have hbv : T.Adj b v := (Finset.mem_filter.mp hvb).2.2
    by_cases hab : a = b
    · subst hab; exact tree_no_triangle hT hau huv hbv.symm
    · have hu_r1 : u ≠ D.r₁ := (Finset.mem_filter.mp hua).2.1
      have hv_r1 : v ≠ D.r₁ := (Finset.mem_filter.mp hvb).2.1
      have hu_b : u ≠ b := fun h => Finset.disjoint_left.mp (D.V₁_disj_W₁ hT) hb (h ▸ (Finset.mem_biUnion.mpr ⟨a, ha, hua⟩))
      have hv_a : v ≠ a := fun h => Finset.disjoint_left.mp (D.V₁_disj_W₁ hT) ha (h ▸ (Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩))
      exact tree_no_five_cycle hT har1 hau huv hbv.symm hbr1.symm
        hu_r1.symm hv_r1.symm hv_a.symm hab hu_b
  have hNoW2_W2 : ∀ u ∈ D.W₂, ∀ v ∈ D.W₂, T.Adj u v → False := by
    intro u hu v hv huv
    rw [W₂, Finset.mem_biUnion] at hu hv
    obtain ⟨a, ha, hua⟩ := hu; obtain ⟨b, hb, hvb⟩ := hv
    have har2 : T.Adj D.r₂ a := (Finset.mem_filter.mp ha).2.2
    have hbr2 : T.Adj D.r₂ b := (Finset.mem_filter.mp hb).2.2
    have hau : T.Adj a u := (Finset.mem_filter.mp hua).2.2
    have hbv : T.Adj b v := (Finset.mem_filter.mp hvb).2.2
    by_cases hab : a = b
    · subst hab; exact tree_no_triangle hT hau huv hbv.symm
    · have hu_r2 : u ≠ D.r₂ := (Finset.mem_filter.mp hua).2.1
      have hv_r2 : v ≠ D.r₂ := (Finset.mem_filter.mp hvb).2.1
      have hu_b : u ≠ b := fun h => Finset.disjoint_left.mp (D.V₂_disj_W₂ hT) hb (h ▸ (Finset.mem_biUnion.mpr ⟨a, ha, hua⟩))
      have hv_a : v ≠ a := fun h => Finset.disjoint_left.mp (D.V₂_disj_W₂ hT) ha (h ▸ (Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩))
      exact tree_no_five_cycle hT har2 hau huv hbv.symm hbr2.symm
        hu_r2.symm hv_r2.symm hv_a.symm hab hu_b
  have hNoW1_W2 : ∀ u ∈ D.W₁, ∀ v ∈ D.W₂, T.Adj u v → False := by
    intro u hu v hv huv
    have hu' := hu; have hv' := hv
    rw [W₁, Finset.mem_biUnion] at hu; rw [W₂, Finset.mem_biUnion] at hv
    obtain ⟨a, ha, hua⟩ := hu; obtain ⟨b, hb, hvb⟩ := hv
    have har1 : T.Adj D.r₁ a := (Finset.mem_filter.mp ha).2.2
    have hbr2 : T.Adj D.r₂ b := (Finset.mem_filter.mp hb).2.2
    have hau : T.Adj a u := (Finset.mem_filter.mp hua).2.2
    have hbv : T.Adj b v := (Finset.mem_filter.mp hvb).2.2
    have ha_r2 : a ≠ D.r₂ := (Finset.mem_filter.mp ha).2.1
    have hb_r1 : b ≠ D.r₁ := (Finset.mem_filter.mp hb).2.1
    have hu_r1 : u ≠ D.r₁ := (Finset.mem_filter.mp hua).2.1
    have hv_r2 : v ≠ D.r₂ := (Finset.mem_filter.mp hvb).2.1
    have hu_r2 : u ≠ D.r₂ := fun h => D.r₂_notMem_W₁ hT (h ▸ hu')
    have hv_r1 : v ≠ D.r₁ := fun h => D.r₁_notMem_W₂ hT (h ▸ hv')
    have ha_b : a ≠ b := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) ha (h ▸ hb)
    have hu_b : u ≠ b := fun h => Finset.disjoint_left.mp (D.V₂_disj_W₁ hT) hb (h ▸ hu')
    have hv_a : v ≠ a := fun h => Finset.disjoint_left.mp (D.V₁_disj_W₂ hT) ha (h ▸ hv')
    exact tree_no_six_cycle hT har1 hau huv hbv.symm hbr2.symm D.hr.symm
      hu_r1.symm hv_r1.symm hb_r1.symm hv_a.symm ha_b ha_r2 hu_b hu_r2 hv_r2
  have hNoV1_W2 : ∀ a ∈ D.V₁, ∀ v ∈ D.W₂, T.Adj a v → False := by
    intro a ha v hv hav
    have hv' := hv
    rw [W₂, Finset.mem_biUnion] at hv
    obtain ⟨b, hb, hvb⟩ := hv
    have har1 : T.Adj D.r₁ a := (Finset.mem_filter.mp ha).2.2
    have hbr2 : T.Adj D.r₂ b := (Finset.mem_filter.mp hb).2.2
    have hbv : T.Adj b v := (Finset.mem_filter.mp hvb).2.2
    have ha_r2 : a ≠ D.r₂ := (Finset.mem_filter.mp ha).2.1
    have hb_r1 : b ≠ D.r₁ := (Finset.mem_filter.mp hb).2.1
    have hv_r2 : v ≠ D.r₂ := (Finset.mem_filter.mp hvb).2.1
    have hv_r1 : v ≠ D.r₁ := fun h => D.r₁_notMem_W₂ hT (h ▸ hv')
    have ha_b : a ≠ b := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) ha (h ▸ hb)
    exact tree_no_five_cycle hT har1 hav hbv.symm hbr2.symm D.hr.symm
      hv_r1.symm hb_r1.symm ha_b ha_r2 hv_r2
  have hNoV2_W1 : ∀ b ∈ D.V₂, ∀ u ∈ D.W₁, T.Adj b u → False := by
    intro b hb u hu hbu
    have hu' := hu
    rw [W₁, Finset.mem_biUnion] at hu
    obtain ⟨a, ha, hua⟩ := hu
    have har1 : T.Adj D.r₁ a := (Finset.mem_filter.mp ha).2.2
    have hbr2 : T.Adj D.r₂ b := (Finset.mem_filter.mp hb).2.2
    have hau : T.Adj a u := (Finset.mem_filter.mp hua).2.2
    have ha_r2 : a ≠ D.r₂ := (Finset.mem_filter.mp ha).2.1
    have hb_r1 : b ≠ D.r₁ := (Finset.mem_filter.mp hb).2.1
    have hu_r1 : u ≠ D.r₁ := (Finset.mem_filter.mp hua).2.1
    have hu_r2 : u ≠ D.r₂ := fun h => D.r₂_notMem_W₁ hT (h ▸ hu')
    have ha_b : a ≠ b := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) ha (h ▸ hb)
    exact tree_no_five_cycle hT hbr2 hbu hau.symm har1.symm D.hr
      hu_r2.symm ha_r2.symm ha_b.symm hb_r1 hu_r1
  -- Ahora despachamos los 6 × 6 casos de `cover`.
  rcases D.cover hT x with rfl | rfl | hx1 | hx2 | hxW1 | hxW2 <;>
  rcases D.cover hT y with rfl | rfl | hy1 | hy2 | hyW1 | hyW2
  · exact absurd rfl hxy.ne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hy1⟩))
  · exact absurd (tree_no_triangle hT D.hr (Finset.mem_filter.mp hy2).2.2 hxy.symm) id
  · rw [W₁, Finset.mem_biUnion] at hyW1
    obtain ⟨a, ha, hya⟩ := hyW1
    exact absurd (tree_no_triangle hT (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hya).2.2 hxy.symm) id
  · rw [W₂, Finset.mem_biUnion] at hyW2
    obtain ⟨b, hb, hyb⟩ := hyW2
    exact absurd (tree_no_four_cycle hT D.hr (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hyb).2.2
      hxy.symm (Finset.mem_filter.mp hb).2.1.symm (Finset.mem_filter.mp hyb).2.1.symm) id
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd rfl hxy.ne
  · exact absurd (tree_no_triangle hT D.hr.symm (Finset.mem_filter.mp hy1).2.2 hxy.symm) id
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy2⟩))))
  · rw [W₁, Finset.mem_biUnion] at hyW1
    obtain ⟨a, ha, hya⟩ := hyW1
    exact absurd (tree_no_four_cycle hT D.hr.symm (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hya).2.2
      hxy.symm (Finset.mem_filter.mp ha).2.1.symm (Finset.mem_filter.mp hya).2.1.symm) id
  · rw [W₂, Finset.mem_biUnion] at hyW2
    obtain ⟨b, hb, hyb⟩ := hyW2
    exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hyb).2.2 hxy.symm) id
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx1⟩)))
  · exact absurd (tree_no_triangle hT D.hr.symm (Finset.mem_filter.mp hx1).2.2 hxy) id
  · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hx1).2.2 hxy (Finset.mem_filter.mp hy1).2.2.symm) id
  · exact absurd (tree_no_four_cycle hT D.hr (Finset.mem_filter.mp hy2).2.2 hxy.symm
      (Finset.mem_filter.mp hx1).2.2.symm (Finset.mem_filter.mp hy2).2.1.symm (Finset.mem_filter.mp hx1).2.1.symm) id
  · have hy_r1 : y ≠ D.r₁ := fun h => D.r₁_notMem_W₁ (h ▸ hyW1)
    have hmem : y ∈ D.leaves₁ x := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_r1, hxy⟩
    have hx' : x ∈ D.V₁' := Finset.mem_filter.mpr ⟨hx1, ⟨y, hmem⟩⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx', hmem⟩))))))
  · exact absurd (hNoV1_W2 x hx1 y hyW2 hxy) id
  · exact absurd (tree_no_triangle hT D.hr (Finset.mem_filter.mp hx2).2.2 hxy) id
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx2⟩)))))
  · exact absurd (tree_no_four_cycle hT D.hr (Finset.mem_filter.mp hx2).2.2 hxy
      (Finset.mem_filter.mp hy1).2.2.symm (Finset.mem_filter.mp hx2).2.1.symm (Finset.mem_filter.mp hy1).2.1.symm) id
  · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hx2).2.2 hxy (Finset.mem_filter.mp hy2).2.2.symm) id
  · exact absurd (hNoV2_W1 x hx2 y hyW1 hxy) id
  · have hy_r2 : y ≠ D.r₂ := fun h => D.r₂_notMem_W₂ (h ▸ hyW2)
    have hmem : y ∈ D.leaves₂ x := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_r2, hxy⟩
    have hx' : x ∈ D.V₂' := Finset.mem_filter.mpr ⟨hx2, ⟨y, hmem⟩⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx', hmem⟩))))))))
  · rw [W₁, Finset.mem_biUnion] at hxW1
    obtain ⟨a, ha, hxa⟩ := hxW1
    exact absurd (tree_no_triangle hT (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hxa).2.2 hxy) id
  · rw [W₁, Finset.mem_biUnion] at hxW1
    obtain ⟨a, ha, hxa⟩ := hxW1
    exact absurd (tree_no_four_cycle hT D.hr.symm (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hxa).2.2
      hxy (Finset.mem_filter.mp ha).2.1.symm (Finset.mem_filter.mp hxa).2.1.symm) id
  · have hx_r1 : x ≠ D.r₁ := fun h => D.r₁_notMem_W₁ (h ▸ hxW1)
    have hmem : x ∈ D.leaves₁ y := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_r1, hxy.symm⟩
    have hy' : y ∈ D.V₁' := Finset.mem_filter.mpr ⟨hy1, ⟨x, hmem⟩⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy', hmem⟩)))))))
  · exact absurd (hNoV2_W1 y hy2 x hxW1 hxy.symm) id
  · exact absurd (hNoW1_W1 x hxW1 y hyW1 hxy) id
  · exact absurd (hNoW1_W2 x hxW1 y hyW2 hxy) id
  · rw [W₂, Finset.mem_biUnion] at hxW2
    obtain ⟨b, hb, hxb⟩ := hxW2
    exact absurd (tree_no_four_cycle hT D.hr (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hxb).2.2
      hxy (Finset.mem_filter.mp hb).2.1.symm (Finset.mem_filter.mp hxb).2.1.symm) id
  · rw [W₂, Finset.mem_biUnion] at hxW2
    obtain ⟨b, hb, hxb⟩ := hxW2
    exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hxb).2.2 hxy) id
  · exact absurd (hNoV1_W2 y hy1 x hxW2 hxy.symm) id
  · have hx_r2 : x ≠ D.r₂ := fun h => D.r₂_notMem_W₂ (h ▸ hxW2)
    have hmem : x ∈ D.leaves₂ y := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_r2, hxy.symm⟩
    have hy' : y ∈ D.V₂' := Finset.mem_filter.mpr ⟨hy2, ⟨x, hmem⟩⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy', hmem⟩))))))))
  · exact absurd (hNoW1_W2 y hyW1 x hxW2 hxy.symm) id
  · exact absurd (hNoW2_W2 x hxW2 y hyW2 hxy) id

/-- Envoltorio de `extend_embedding_leaves` especializado para núcleos `K = {r₁, r₂} ∪ P₁ ∪ P₂ ∪ Q₁ ∪ Q₂`
    de una descomposición `Diam5Decomp`. -/
lemma extend_core {n : ℕ} (hT : T.IsTree) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P₁ P₂ : Finset (Fin m)) (P₁C P₂C : Finset (Fin m))
    (hP₁_sub : P₁ ⊆ D.V₁) (hV₁'_sub : D.V₁' ⊆ P₁)
    (hP₂_sub : P₂ ⊆ D.V₂) (hV₂'_sub : D.V₂' ⊆ P₂)
    (hP₁C_sub : P₁C ⊆ D.V₁') (hP₂C_sub : P₂C ⊆ D.V₂')
    (φ : Fin m → Fin n)
    (hφ_inj : ∀ x ∈ ({D.r₁, D.r₂} ∪ P₁ ∪ P₂ ∪ P₁C.biUnion D.leaves₁ ∪ P₂C.biUnion D.leaves₂),
      ∀ y ∈ ({D.r₁, D.r₂} ∪ P₁ ∪ P₂ ∪ P₁C.biUnion D.leaves₁ ∪ P₂C.biUnion D.leaves₂),
      φ x = φ y → x = y)
    (hφ_r : G.Adj (φ D.r₁) (φ D.r₂))
    (hφ_P₁ : ∀ a ∈ P₁, G.Adj (φ D.r₁) (φ a))
    (hφ_P₂ : ∀ b ∈ P₂, G.Adj (φ D.r₂) (φ b))
    (hφ_Q₁ : ∀ a ∈ P₁C, ∀ w ∈ D.leaves₁ a, G.Adj (φ a) (φ w))
    (hφ_Q₂ : ∀ b ∈ P₂C, ∀ w ∈ D.leaves₂ b, G.Adj (φ b) (φ w))
    (hdeg_r₁ : P₁ ≠ D.V₁ → m - 1 ≤ (G.neighborFinset (φ D.r₁)).card)
    (hdeg_r₂ : P₂ ≠ D.V₂ → m - 1 ≤ (G.neighborFinset (φ D.r₂)).card)
    (hdeg_V₁' : ∀ a ∈ D.V₁', a ∉ P₁C → m - 1 ≤ (G.neighborFinset (φ a)).card)
    (hdeg_V₂' : ∀ b ∈ D.V₂', b ∉ P₂C → m - 1 ≤ (G.neighborFinset (φ b)).card) :
    T.IsContained G := by
  classical
  let Q₁ : Finset (Fin m) := P₁C.biUnion D.leaves₁
  let Q₂ : Finset (Fin m) := P₂C.biUnion D.leaves₂
  let K : Finset (Fin m) := {D.r₁, D.r₂} ∪ P₁ ∪ P₂ ∪ Q₁ ∪ Q₂
  -- Padre único para cada vértice fuera de `K`.
  let parent : Fin m → Fin m := fun w =>
    if w ∈ D.V₁ then D.r₁
    else if w ∈ D.V₂ then D.r₂
    else if h1 : w ∈ D.W₁ then (Finset.mem_biUnion.mp (D.W₁_eq_biUnion_V₁' ▸ h1)).choose
    else if h2 : w ∈ D.W₂ then (Finset.mem_biUnion.mp (D.W₂_eq_biUnion_V₂' ▸ h2)).choose
    else D.r₁
  have hparent_W₁ : ∀ w (hw : w ∈ D.W₁),
      parent w ∈ D.V₁' ∧ w ∈ D.leaves₁ (parent w) := by
    intro w hw
    have h1 : w ∉ D.V₁ := fun h => Finset.disjoint_left.mp (D.V₁_disj_W₁ hT) h hw
    have h2 : w ∉ D.V₂ := fun h => Finset.disjoint_left.mp (D.V₂_disj_W₁ hT) h hw
    simp only [parent, h1, h2, hw, ↓reduceIte, ↓reduceDIte]
    exact (Finset.mem_biUnion.mp (D.W₁_eq_biUnion_V₁' ▸ hw)).choose_spec
  have hparent_W₂ : ∀ w (hw : w ∈ D.W₂),
      parent w ∈ D.V₂' ∧ w ∈ D.leaves₂ (parent w) := by
    intro w hw
    have h1 : w ∉ D.V₁ := fun h => Finset.disjoint_left.mp (D.V₁_disj_W₂ hT) h hw
    have h2 : w ∉ D.V₂ := fun h => Finset.disjoint_left.mp (D.V₂_disj_W₂ hT) h hw
    have h3 : w ∉ D.W₁ := fun h => Finset.disjoint_left.mp (D.W₁_disj_W₂ hT) h hw
    simp only [parent, h1, h2, h3, hw, ↓reduceIte, ↓reduceDIte]
    exact (Finset.mem_biUnion.mp (D.W₂_eq_biUnion_V₂' ▸ hw)).choose_spec
  -- Comprobamos que si `w ∉ K`, entonces `w ∈ (V₁\P₁) ∪ (V₂\P₂) ∪ (W₁\Q₁) ∪ (W₂\Q₂)`.
  have hK_r₁ : D.r₁ ∈ K := by simp [K]
  have hK_r₂ : D.r₂ ∈ K := by simp [K]
  have hK_P₁ : ∀ a ∈ P₁, a ∈ K := fun a ha => by simp [K, ha]
  have hK_P₂ : ∀ b ∈ P₂, b ∈ K := fun b hb => by simp [K, hb]
  refine extend_embedding_leaves T G K parent ?_ ?_ φ hφ_inj ?_ ?_
  · -- `parent w ∈ K` para `w ∉ K`.
    intro w hw
    rcases D.cover hT w with rfl | rfl | hw1 | hw2 | hwW1 | hwW2
    · exact absurd hK_r₁ hw
    · exact absurd hK_r₂ hw
    · simp only [parent, hw1, ↓reduceIte]; exact hK_r₁
    · have hnot1 : w ∉ D.V₁ := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) h hw2
      simp only [parent, hnot1, hw2, ↓reduceIte]; exact hK_r₂
    · exact hK_P₁ _ (hV₁'_sub (hparent_W₁ w hwW1).1)
    · exact hK_P₂ _ (hV₂'_sub (hparent_W₂ w hwW2).1)
  · -- Unicidad del vecino de `w ∉ K`.
    intro w hw z hwz
    rcases D.cover hT w with rfl | rfl | hw1 | hw2 | hwW1 | hwW2
    · exact absurd hK_r₁ hw
    · exact absurd hK_r₂ hw
    · -- `w ∈ V₁ \ P₁`, luego `w ∉ V₁'` (así que `leaves₁ w = ∅`).
      have hw_notV₁' : w ∉ D.V₁' := fun h => hw (hK_P₁ w (hV₁'_sub h))
      simp only [parent, hw1, ↓reduceIte]
      rcases D.adj_cases hT hwz with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, h2⟩ | ⟨hw', _⟩ | ⟨_, hw'⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
      · exact absurd (h ▸ hw1) D.r₁_notMem_V₁
      · exact absurd (h ▸ hw1) D.r₂_notMem_V₁
      · exact absurd (h ▸ hw1) D.r₁_notMem_V₁
      · rfl
      · exact absurd (h ▸ hw1) D.r₂_notMem_V₁
      · exact absurd h2 (Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) hw1)
      · exact absurd hw' hw_notV₁'
      · exfalso; exact Finset.disjoint_left.mp (D.V₁_disj_W₁ hT) hw1
          (by rw [W₁, Finset.mem_biUnion]; exact ⟨z, D.V₁'_subset_V₁ ‹_›, hw'⟩)
      · exact absurd (D.V₂'_subset_V₂ h2) (Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) hw1)
      · exfalso; exact Finset.disjoint_left.mp (D.V₁_disj_W₂ hT) hw1
          (by rw [W₂, Finset.mem_biUnion]; exact ⟨z, D.V₂'_subset_V₂ ‹_›, h2⟩)
    · -- `w ∈ V₂ \ P₂`, simétrico.
      have hw_notV₂' : w ∉ D.V₂' := fun h => hw (hK_P₂ w (hV₂'_sub h))
      have hnot1 : w ∉ D.V₁ := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) h hw2
      simp only [parent, hnot1, hw2, ↓reduceIte]
      rcases D.adj_cases hT hwz with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h1⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨hw', _⟩ | ⟨_, hw'⟩
      · exact absurd (h ▸ hw2) D.r₁_notMem_V₂
      · exact absurd (h ▸ hw2) D.r₂_notMem_V₂
      · exact absurd (h ▸ hw2) D.r₁_notMem_V₂
      · exact absurd h1 (Finset.disjoint_right.mp (D.V₁_disj_V₂ hT) hw2)
      · exact absurd (h ▸ hw2) D.r₂_notMem_V₂
      · rfl
      · exact absurd (D.V₁'_subset_V₁ h1) (Finset.disjoint_right.mp (D.V₁_disj_V₂ hT) hw2)
      · exfalso; exact Finset.disjoint_left.mp (D.V₂_disj_W₁ hT) hw2
          (by rw [W₁, Finset.mem_biUnion]; exact ⟨z, D.V₁'_subset_V₁ ‹_›, h1⟩)
      · exact absurd hw' hw_notV₂'
      · exfalso; exact Finset.disjoint_left.mp (D.V₂_disj_W₂ hT) hw2
          (by rw [W₂, Finset.mem_biUnion]; exact ⟨z, D.V₂'_subset_V₂ ‹_›, hw'⟩)
    · -- `w ∈ W₁ \ Q₁`: único vecino `parent w ∈ V₁'`.
      obtain ⟨hp1, hwp⟩ := hparent_W₁ w hwW1
      rcases D.adj_cases hT hwz with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1⟩ | ⟨h, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨hz', hwz'⟩ | ⟨h2, _⟩ | ⟨hz', hwz'⟩
      · exact absurd (h ▸ hwW1) D.r₁_notMem_W₁
      · exact absurd (h ▸ hwW1) (D.r₂_notMem_W₁ hT)
      · exact absurd (h ▸ hwW1) D.r₁_notMem_W₁
      · exact absurd h1 (Finset.disjoint_right.mp (D.V₁_disj_W₁ hT) hwW1)
      · exact absurd (h ▸ hwW1) (D.r₂_notMem_W₁ hT)
      · exact absurd h2 (Finset.disjoint_right.mp (D.V₂_disj_W₁ hT) hwW1)
      · exact absurd (D.V₁'_subset_V₁ h1) (Finset.disjoint_right.mp (D.V₁_disj_W₁ hT) hwW1)
      · by_contra hne
        exact Finset.disjoint_left.mp
          (D.leaves₁_disj hT z (D.V₁'_subset_V₁ hz') (parent w) (D.V₁'_subset_V₁ hp1) hne) hwz' hwp
      · exact absurd (D.V₂'_subset_V₂ h2) (Finset.disjoint_right.mp (D.V₂_disj_W₁ hT) hwW1)
      · exfalso; exact Finset.disjoint_left.mp (D.W₁_disj_W₂ hT) hwW1
          (by rw [W₂, Finset.mem_biUnion]; exact ⟨z, D.V₂'_subset_V₂ hz', hwz'⟩)
    · -- `w ∈ W₂ \ Q₂`: único vecino `parent w ∈ V₂'`.
      obtain ⟨hp2, hwp⟩ := hparent_W₂ w hwW2
      rcases D.adj_cases hT hwz with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1⟩ | ⟨h, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨hz', hwz'⟩ | ⟨h2, _⟩ | ⟨hz', hwz'⟩
      · exact absurd (h ▸ hwW2) (D.r₁_notMem_W₂ hT)
      · exact absurd (h ▸ hwW2) D.r₂_notMem_W₂
      · exact absurd (h ▸ hwW2) (D.r₁_notMem_W₂ hT)
      · exact absurd h1 (Finset.disjoint_right.mp (D.V₁_disj_W₂ hT) hwW2)
      · exact absurd (h ▸ hwW2) D.r₂_notMem_W₂
      · exact absurd h2 (Finset.disjoint_right.mp (D.V₂_disj_W₂ hT) hwW2)
      · exact absurd (D.V₁'_subset_V₁ h1) (Finset.disjoint_right.mp (D.V₁_disj_W₂ hT) hwW2)
      · exfalso; exact Finset.disjoint_right.mp (D.W₁_disj_W₂ hT) hwW2
          (by rw [W₁, Finset.mem_biUnion]; exact ⟨z, D.V₁'_subset_V₁ hz', hwz'⟩)
      · exact absurd (D.V₂'_subset_V₂ h2) (Finset.disjoint_right.mp (D.V₂_disj_W₂ hT) hwW2)
      · by_contra hne
        exact Finset.disjoint_left.mp
          (D.leaves₂_disj hT z (D.V₂'_subset_V₂ hz') (parent w) (D.V₂'_subset_V₂ hp2) hne) hwz' hwp
  · -- Preservación de aristas dentro de `K`.
    intro x hx y hy hxy
    -- Helpers para saber a qué bloque de `K` pertenece un elemento de `V₁`, `V₂`, `W₁`, `W₂`.
    have hV1_mem_P1 : ∀ v ∈ K, v ∈ D.V₁ → v ∈ P₁ := by
      intro v hvK hv1
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvK
      rcases hvK with ((((rfl | rfl) | hP1) | hP2) | hQ1) | hQ2
      · exact absurd hv1 D.r₁_notMem_V₁
      · exact absurd hv1 D.r₂_notMem_V₁
      · exact hP1
      · exact absurd (hP₂_sub hP2) (Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) hv1)
      · exfalso
        have hW : v ∈ D.W₁ := by
          rw [D.W₁_eq_biUnion_V₁']
          exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₁C_sub hQ1
        exact Finset.disjoint_left.mp (D.V₁_disj_W₁ hT) hv1 hW
      · exfalso
        have hW : v ∈ D.W₂ := by
          rw [D.W₂_eq_biUnion_V₂']
          exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₂C_sub hQ2
        exact Finset.disjoint_left.mp (D.V₁_disj_W₂ hT) hv1 hW
    have hV2_mem_P2 : ∀ v ∈ K, v ∈ D.V₂ → v ∈ P₂ := by
      intro v hvK hv2
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvK
      rcases hvK with ((((rfl | rfl) | hP1) | hP2) | hQ1) | hQ2
      · exact absurd hv2 D.r₁_notMem_V₂
      · exact absurd hv2 D.r₂_notMem_V₂
      · exact absurd (hP₁_sub hP1) (Finset.disjoint_right.mp (D.V₁_disj_V₂ hT) hv2)
      · exact hP2
      · exfalso
        have hW : v ∈ D.W₁ := by
          rw [D.W₁_eq_biUnion_V₁']
          exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₁C_sub hQ1
        exact Finset.disjoint_left.mp (D.V₂_disj_W₁ hT) hv2 hW
      · exfalso
        have hW : v ∈ D.W₂ := by
          rw [D.W₂_eq_biUnion_V₂']
          exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₂C_sub hQ2
        exact Finset.disjoint_left.mp (D.V₂_disj_W₂ hT) hv2 hW
    have hW1_parent_in_P1C : ∀ a ∈ D.V₁', ∀ w ∈ K, w ∈ D.leaves₁ a → a ∈ P₁C := by
      intro a ha' w hwK hwa
      have hwW1 : w ∈ D.W₁ := by rw [D.W₁_eq_biUnion_V₁']; exact Finset.mem_biUnion.mpr ⟨a, ha', hwa⟩
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with ((((rfl | rfl) | hP1) | hP2) | hQ1) | hQ2
      · exact absurd hwW1 D.r₁_notMem_W₁
      · exact absurd hwW1 (D.r₂_notMem_W₁ hT)
      · exact absurd (hP₁_sub hP1) (Finset.disjoint_right.mp (D.V₁_disj_W₁ hT) hwW1)
      · exact absurd (hP₂_sub hP2) (Finset.disjoint_right.mp (D.V₂_disj_W₁ hT) hwW1)
      · rw [Finset.mem_biUnion] at hQ1
        obtain ⟨a', ha'C, hwa'⟩ := hQ1
        by_cases heq : a = a'
        · exact heq ▸ ha'C
        · exfalso
          exact Finset.disjoint_left.mp
            (D.leaves₁_disj hT a (D.V₁'_subset_V₁ ha') a' (D.V₁'_subset_V₁ (hP₁C_sub ha'C)) heq) hwa hwa'
      · exfalso
        have hwW2 : w ∈ D.W₂ := by
          rw [D.W₂_eq_biUnion_V₂']
          exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₂C_sub hQ2
        exact Finset.disjoint_left.mp (D.W₁_disj_W₂ hT) hwW1 hwW2
    have hW2_parent_in_P2C : ∀ b ∈ D.V₂', ∀ w ∈ K, w ∈ D.leaves₂ b → b ∈ P₂C := by
      intro b hb' w hwK hwb
      have hwW2 : w ∈ D.W₂ := by rw [D.W₂_eq_biUnion_V₂']; exact Finset.mem_biUnion.mpr ⟨b, hb', hwb⟩
      simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with ((((rfl | rfl) | hP1) | hP2) | hQ1) | hQ2
      · exact absurd hwW2 (D.r₁_notMem_W₂ hT)
      · exact absurd hwW2 D.r₂_notMem_W₂
      · exact absurd (hP₁_sub hP1) (Finset.disjoint_right.mp (D.V₁_disj_W₂ hT) hwW2)
      · exact absurd (hP₂_sub hP2) (Finset.disjoint_right.mp (D.V₂_disj_W₂ hT) hwW2)
      · exfalso
        have hwW1 : w ∈ D.W₁ := by
          rw [D.W₁_eq_biUnion_V₁']
          exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₁C_sub hQ1
        exact Finset.disjoint_left.mp (D.W₁_disj_W₂ hT) hwW1 hwW2
      · rw [Finset.mem_biUnion] at hQ2
        obtain ⟨b', hb'C, hwb'⟩ := hQ2
        by_cases heq : b = b'
        · exact heq ▸ hb'C
        · exfalso
          exact Finset.disjoint_left.mp
            (D.leaves₂_disj hT b (D.V₂'_subset_V₂ hb') b' (D.V₂'_subset_V₂ (hP₂C_sub hb'C)) heq) hwb hwb'
    rcases D.adj_cases hT hxy with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hy1⟩ | ⟨rfl, hx1⟩ | ⟨rfl, hy2⟩ | ⟨rfl, hx2⟩ |
      ⟨hx', hyx⟩ | ⟨hy', hxy'⟩ | ⟨hx', hyx⟩ | ⟨hy', hxy'⟩
    · exact hφ_r
    · exact hφ_r.symm
    · exact hφ_P₁ y (hV1_mem_P1 y hy hy1)
    · exact (hφ_P₁ x (hV1_mem_P1 x hx hx1)).symm
    · exact hφ_P₂ y (hV2_mem_P2 y hy hy2)
    · exact (hφ_P₂ x (hV2_mem_P2 x hx hx2)).symm
    · exact hφ_Q₁ x (hW1_parent_in_P1C x hx' y hy hyx) y hyx
    · exact (hφ_Q₁ y (hW1_parent_in_P1C y hy' x hx hxy') x hxy').symm
    · exact hφ_Q₂ x (hW2_parent_in_P2C x hx' y hy hyx) y hyx
    · exact (hφ_Q₂ y (hW2_parent_in_P2C y hy' x hx hxy') x hxy').symm
  · -- Grados de `φ (parent w)` para todo `w ∉ K`.
    intro w hw
    rcases D.cover hT w with rfl | rfl | hw1 | hw2 | hwW1 | hwW2
    · exact absurd hK_r₁ hw
    · exact absurd hK_r₂ hw
    · suffices ∀ z, z = D.r₁ → m - 1 ≤ (G.neighborFinset (φ z)).card from
        this (parent w) (by simp [parent, hw1])
      rintro _ rfl
      exact hdeg_r₁ (fun heq => hw (hK_P₁ w (heq ▸ hw1)))
    · have hnot1 : w ∉ D.V₁ := fun h => Finset.disjoint_left.mp (D.V₁_disj_V₂ hT) h hw2
      suffices ∀ z, z = D.r₂ → m - 1 ≤ (G.neighborFinset (φ z)).card from
        this (parent w) (by simp [parent, hnot1, hw2])
      rintro _ rfl
      exact hdeg_r₂ (fun heq => hw (hK_P₂ w (heq ▸ hw2)))
    · obtain ⟨hp1, hwp⟩ := hparent_W₁ w hwW1
      have hp_notC : parent w ∉ P₁C := fun h =>
        hw (by simp only [K, Q₁, Finset.mem_union]; left; right; exact Finset.mem_biUnion.mpr ⟨parent w, h, hwp⟩)
      exact hdeg_V₁' (parent w) hp1 hp_notC
    · obtain ⟨hp2, hwp⟩ := hparent_W₂ w hwW2
      have hp_notC : parent w ∉ P₂C := fun h =>
        hw (by simp only [K, Q₂, Finset.mem_union]; right; exact Finset.mem_biUnion.mpr ⟨parent w, h, hwp⟩)
      exact hdeg_V₂' (parent w) hp2 hp_notC

end Diam5Decomp

/-! ### Parte 3: Inmersión secuencial genérica en un conjunto destino `L` -/

/-- Dada una lista de tareas `(u, S)` (padre ya colocado en `u : Fin n`, conjunto de hijos `S : Finset (Fin m)`
    con los `S` disjuntos dos a dos), si para cada tarea hay al menos `∑ S.card` vecinos de `u` en
    `L \ usedL`, entonces podemos mapear todos los hijos inyectivamente en `L \ usedL` preservando
    la adyacencia con sus padres. -/
lemma greedy_embed_jobs {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n))
    (jobs : List (Fin n × Finset (Fin m)))
    (hdisj : jobs.Pairwise (fun j₁ j₂ => Disjoint j₁.2 j₂.2))
    (usedL : Finset (Fin n))
    (hslack : ∀ j ∈ jobs, (jobs.map (fun x => x.2.card)).sum ≤ ((G.neighborFinset j.1 ∩ L) \ usedL).card)
    (fallback : Fin n) :
    ∃ img : Fin m → Fin n,
      (∀ j ∈ jobs, ∀ w ∈ j.2, G.Adj j.1 (img w)) ∧
      (∀ j ∈ jobs, ∀ w ∈ j.2, img w ∈ L ∧ img w ∉ usedL) ∧
      (∀ j₁ ∈ jobs, ∀ j₂ ∈ jobs, ∀ w₁ ∈ j₁.2, ∀ w₂ ∈ j₂.2, img w₁ = img w₂ → w₁ = w₂) := by
  classical
  induction jobs generalizing usedL with
  | nil =>
    exact ⟨fun _ => fallback, by simp, by simp, by simp⟩
  | cons job rest ih =>
    rw [List.pairwise_cons] at hdisj
    rcases hdisj with ⟨hjob_disj, hrest_disj⟩
    have hsum_cons : (List.map (fun x : Fin n × Finset (Fin m) => x.2.card) (job :: rest)).sum =
        job.2.card + (rest.map (fun x => x.2.card)).sum := by simp
    have hjob_avail : job.2.card ≤ ((G.neighborFinset job.1 ∩ L) \ usedL).card := by
      have := hslack job List.mem_cons_self
      omega
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hjob_avail
    have eB : job.2 ≃ B := Fintype.equivOfCardEq (by simp [hB_card])
    -- Comprobamos que `rest` mantiene el margen respecto a `usedL ∪ B`.
    have hrest_slack : ∀ j ∈ rest,
        (rest.map (fun x => x.2.card)).sum ≤ ((G.neighborFinset j.1 ∩ L) \ (usedL ∪ B)).card := by
      intro j hj
      have htot := hslack j (List.mem_cons_of_mem job hj)
      rw [hsum_cons] at htot
      have hsdiff_eq : (G.neighborFinset j.1 ∩ L) \ (usedL ∪ B) =
          ((G.neighborFinset j.1 ∩ L) \ usedL) \ B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
      rw [hsdiff_eq]
      have h1 := Finset.card_sdiff_add_card_inter ((G.neighborFinset j.1 ∩ L) \ usedL) B
      have h2 : (((G.neighborFinset j.1 ∩ L) \ usedL) ∩ B).card ≤ B.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨imgRest, hRest_adj, hRest_mem, hRest_inj⟩ := ih hrest_disj (usedL ∪ B) hrest_slack
    let img : Fin m → Fin n := fun w => if h : w ∈ job.2 then (eB ⟨w, h⟩).1 else imgRest w
    have hnot_job : ∀ j ∈ rest, ∀ w ∈ j.2, w ∉ job.2 := fun j hj w hw =>
      Finset.disjoint_right.mp (hjob_disj j hj) hw
    refine ⟨img, ?_, ?_, ?_⟩
    · intro j hj w hw
      rcases List.mem_cons.mp hj with rfl | hj_rest
      · simp only [img, dif_pos hw]
        exact (mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hB_sub (eB ⟨w, hw⟩).2)).1).1
      · simp only [img, dif_neg (hnot_job j hj_rest w hw)]
        exact hRest_adj j hj_rest w hw
    · intro j hj w hw
      rcases List.mem_cons.mp hj with rfl | hj_rest
      · simp only [img, dif_pos hw]
        have hmem := hB_sub (eB ⟨w, hw⟩).2
        exact ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hmem).1).2, (Finset.mem_sdiff.mp hmem).2⟩
      · simp only [img, dif_neg (hnot_job j hj_rest w hw)]
        have ⟨hL, hnot⟩ := hRest_mem j hj_rest w hw
        exact ⟨hL, fun hu => hnot (Finset.mem_union_left B hu)⟩
    · intro j₁ hj₁ j₂ hj₂ w₁ hw₁ w₂ hw₂ heq
      rcases List.mem_cons.mp hj₁ with rfl | hj₁_rest <;>
      rcases List.mem_cons.mp hj₂ with rfl | hj₂_rest
      · simp only [img, dif_pos hw₁, dif_pos hw₂] at heq
        exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
      · simp only [img, dif_pos hw₁, dif_neg (hnot_job j₂ hj₂_rest w₂ hw₂)] at heq
        exfalso
        exact (hRest_mem j₂ hj₂_rest w₂ hw₂).2 (Finset.mem_union_right usedL (heq ▸ (eB ⟨w₁, hw₁⟩).2))
      · simp only [img, dif_neg (hnot_job j₁ hj₁_rest w₁ hw₁), dif_pos hw₂] at heq
        exfalso
        exact (hRest_mem j₁ hj₁_rest w₁ hw₁).2 (Finset.mem_union_right usedL (heq.symm ▸ (eB ⟨w₂, hw₂⟩).2))
      · simp only [img, dif_neg (hnot_job j₁ hj₁_rest w₁ hw₁), dif_neg (hnot_job j₂ hj₂_rest w₂ hw₂)] at heq
        exact hRest_inj j₁ hj₁_rest j₂ hj₂_rest w₁ hw₁ w₂ hw₂ heq

end Erdos580.Diam5
