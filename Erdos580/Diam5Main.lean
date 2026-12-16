import Erdos580.Diam5Proof

/-!
# Teorema de Piguet–Stein (2008) y Erdős Problem #580 para diámetro ≤ 5

Formalización modular de los Pasos 1–7 de Piguet & Stein (`arXiv:0712.3382`, Sección 4):
* `piguet_stein_diam_le_five`: Conjetura de Loebl–Komlós–Sós para todo `n, k` y árboles de diámetro `≤ 5`.
* `erdos_580_diam_le_five`: Exactamente la hipótesis `H1` de `erdos-580.R1` en `lefttosolve.com`.
-/

open SimpleGraph

namespace Erdos580.Diam5

/-! ### Utilidades de doble conteo y cotas de vecindarios -/

/-- Número de pares ordenados `(u, v) ∈ U × W` adyacentes en `G`. -/
def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W : Finset (Fin n)) : ℕ :=
  ∑ u ∈ U, (G.neighborFinset u ∩ W).card

lemma edgeCount_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W : Finset (Fin n)) : edgeCount G U W = edgeCount G W U := by
  unfold edgeCount
  calc
    ∑ u ∈ U, (G.neighborFinset u ∩ W).card
        = ∑ u ∈ U, ∑ w ∈ W, if G.Adj u w then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext w; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    _ = ∑ w ∈ W, ∑ u ∈ U, if G.Adj u w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, (G.neighborFinset w ∩ U).card := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext u; simp [Finset.mem_inter, mem_neighborFinset, and_comm, adj_comm]

lemma edgeCount_union_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W₁ W₂ : Finset (Fin n)) (h : Disjoint W₁ W₂) :
    edgeCount G U (W₁ ∪ W₂) = edgeCount G U W₁ + edgeCount G U W₂ := by
  unfold edgeCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h

lemma edgeCount_union_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U₁ U₂ W : Finset (Fin n)) (h : Disjoint U₁ U₂) :
    edgeCount G (U₁ ∪ U₂) W = edgeCount G U₁ W + edgeCount G U₂ W := by
  unfold edgeCount
  exact Finset.sum_union h

/-- Si `z ∈ used` y `z ∉ N`, entonces `|N \ used| ≥ |N| + 1 - |used|`. -/
lemma card_sdiff_ge_of_mem_not_mem {α : Type*} [DecidableEq α]
    (N used : Finset α) {z : α} (hz_u : z ∈ used) (hz_N : z ∉ N) :
    N.card + 1 ≤ (N \ used).card + used.card := by
  have hsub : N ∩ used ⊆ used.erase z := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨fun h => hz_N (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hz_u] at h1
  have h2 := Finset.card_sdiff_add_card_inter N used
  have h3 : 1 ≤ used.card := Finset.card_pos.mpr ⟨z, hz_u⟩
  omega

/-- Cota elemental `|N| ≤ |N \ used| + |used|`. -/
lemma card_sdiff_ge_basic {α : Type*} [DecidableEq α] (N used : Finset α) :
    N.card ≤ (N \ used).card + used.card := by
  have h1 := Finset.card_sdiff_add_card_inter N used
  have h2 : (N ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-! ### Estado compartido de Piguet–Stein (`PSState`) -/

/-- Contexto de un contraejemplo minimal en aristas para Piguet–Stein (Sección 4). -/
structure PSState (n m k : ℕ) where
  hn : 1 ≤ n
  hm2 : 2 ≤ m
  hmk : m ≤ k + 1
  G : SimpleGraph (Fin n)
  [instDec : DecidableRel G.Adj]
  T : SimpleGraph (Fin m)
  hT : T.IsTree
  D : Diam5Decomp T
  hRQ : ((D.V₂.card + D.W₁.card : ℕ) : ℚ) < (k : ℚ) / 2
  hL_ge : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => k ≤ (G.neighborFinset v).card)).card : ℚ)
  hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < k → (G.neighborFinset y).card < k → ¬ G.Adj x y
  hnot : ¬ T.IsContained G

attribute [instance] PSState.instDec

namespace PSState

variable {n m k : ℕ} (P : PSState n m k)

def L : Finset (Fin n) := Finset.univ.filter (fun v => k ≤ (P.G.neighborFinset v).card)
def S : Finset (Fin n) := P.Lᶜ
def A : Finset (Fin n) := P.L.filter (fun v => ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 2)
def B : Finset (Fin n) := P.L.filter (fun v => (k : ℚ) / 2 ≤ ((P.G.neighborFinset v ∩ P.L).card : ℚ))
def C : Finset (Fin n) := P.S.filter (fun v => (k : ℚ) / 2 ≤ ((P.G.neighborFinset v ∩ P.L).card : ℚ))
def Dset : Finset (Fin n) := P.S.filter (fun v => ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 2)
def N : Finset (Fin n) := P.L.filter (fun v => (P.G.neighborFinset v ∩ P.B).Nonempty)
def X : Finset (Fin n) := P.L.filter (fun v => (k : ℚ) / 2 ≤ ((P.G.neighborFinset v ∩ (P.C ∪ P.L)).card : ℚ))
def Ntilde : Finset (Fin n) := P.L.filter (fun v => (P.G.neighborFinset v ∩ (P.B ∪ P.C)).Nonempty)

lemma hk_pos (P : PSState n m k) : 1 ≤ k := by have := P.hm2; have := P.hmk; omega
lemma hk_q (P : PSState n m k) : (0 : ℚ) < (k : ℚ) := by have := P.hk_pos; exact_mod_cast (by omega : 0 < k)

lemma hL_deg_k {v : Fin n} (hv : v ∈ P.L) : k ≤ (P.G.neighborFinset v).card :=
  (Finset.mem_filter.mp hv).2

lemma hL_deg {v : Fin n} (hv : v ∈ P.L) : m - 1 ≤ (P.G.neighborFinset v).card := by
  have := P.hL_deg_k hv; have := P.hmk; omega

lemma hS_deg_lt {v : Fin n} (hv : v ∈ P.S) : (P.G.neighborFinset v).card < k := by
  have hnotL : v ∉ P.L := Finset.mem_compl.mp hv
  unfold L at hnotL
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotL
  exact hnotL

lemma hS_le_L : P.S.card ≤ P.L.card := by
  have hsum : P.S.card + P.L.card = n := by simp [S, Finset.card_compl_add_card]
  have hsum_q : (P.S.card : ℚ) + (P.L.card : ℚ) = (n : ℚ) := by exact_mod_cast hsum
  have hge : (n : ℚ) / 2 ≤ (P.L.card : ℚ) := P.hL_ge
  have : (P.S.card : ℚ) ≤ (P.L.card : ℚ) := by linarith
  exact_mod_cast this

lemma hA_sub_L : P.A ⊆ P.L := Finset.filter_subset _ _
lemma hB_sub_L : P.B ⊆ P.L := Finset.filter_subset _ _
lemma hC_sub_S : P.C ⊆ P.S := Finset.filter_subset _ _
lemma hD_sub_S : P.Dset ⊆ P.S := Finset.filter_subset _ _

lemma hAB_disj : Disjoint P.A P.B := by
  rw [Finset.disjoint_left]; intro v hvA hvB
  have h1 := (Finset.mem_filter.mp hvA).2
  have h2 := (Finset.mem_filter.mp hvB).2
  linarith

lemma hAB_union : P.A ∪ P.B = P.L := by
  ext v; simp only [Finset.mem_union, A, B, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hlt : ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 2
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, le_of_not_gt hlt⟩

lemma hCD_disj : Disjoint P.C P.Dset := by
  rw [Finset.disjoint_left]; intro v hvC hvD
  have h1 := (Finset.mem_filter.mp hvC).2
  have h2 := (Finset.mem_filter.mp hvD).2
  linarith

lemma hCD_union : P.C ∪ P.Dset = P.S := by
  ext v; simp only [Finset.mem_union, C, Dset, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hlt : ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 2
    · exact Or.inr ⟨h, hlt⟩
    · exact Or.inl ⟨h, le_of_not_gt hlt⟩

lemma hCL_disj : Disjoint P.C P.L :=
  Finset.disjoint_of_subset_left P.hC_sub_S disjoint_compl_left

lemma hDL_disj : Disjoint P.Dset P.L :=
  Finset.disjoint_of_subset_left P.hD_sub_S disjoint_compl_left

lemma hCL_compl : (P.C ∪ P.L)ᶜ = P.Dset := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_union]
  constructor
  · intro h
    have hvS : v ∈ P.S := Finset.mem_compl.mpr (fun hL => h (Or.inr hL))
    have hv_notC : v ∉ P.C := fun hC => h (Or.inl hC)
    rw [← P.hCD_union, Finset.mem_union] at hvS
    exact hvS.resolve_left hv_notC
  · intro hvD
    rintro (hvC | hvL)
    · exact Finset.disjoint_left.mp P.hCD_disj hvC hvD
    · exact Finset.disjoint_left.mp P.hDL_disj hvD hvL

lemma hP'Q : ((P.D.V₁'.card + P.D.V₂.card : ℕ) : ℚ) < (k : ℚ) / 2 := by
  have h1 := P.D.card_V₁'_le_W₁ P.hT
  have hle : ((P.D.V₁'.card + P.D.V₂.card : ℕ) : ℚ) ≤ ((P.D.V₂.card + P.D.W₁.card : ℕ) : ℚ) := by
    exact_mod_cast (by omega : P.D.V₁'.card + P.D.V₂.card ≤ P.D.V₂.card + P.D.W₁.card)
  exact lt_of_le_of_lt hle P.hRQ

/-! ### Paso 1 (`eq:B`): `B` es independiente -/

lemma step1_B_indep : ∀ u ∈ P.B, ∀ v ∈ P.B, ¬ P.G.Adj u v := by
  classical
  intro u hu v hv huv
  let usedL : Finset (Fin n) := {u, v}
  have hused_card : usedL.card = 2 := Finset.card_pair huv.ne
  let jobs : List (Fin n × Finset (Fin m)) := [(u, P.D.V₁'), (v, P.D.V₂)]
  have hjobs_disj : jobs.Pairwise (fun j₁ j₂ => Disjoint j₁.2 j₂.2) := by
    simp only [jobs, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true,
      List.not_mem_nil, false_implies, implies_true]
    exact Finset.disjoint_of_subset_left P.D.V₁'_subset_V₁ (P.D.V₁_disj_V₂ P.hT)
  have htot : (jobs.map (fun x => x.2.card)).sum = P.D.V₁'.card + P.D.V₂.card := by simp [jobs]
  have hP'Q_q := P.hP'Q
  have hslack : ∀ j ∈ jobs, (jobs.map (fun x => x.2.card)).sum ≤ ((P.G.neighborFinset j.1 ∩ P.L) \ usedL).card := by
    intro j hj
    rw [htot]
    simp only [jobs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · dsimp only
      have hle : P.D.V₁'.card + P.D.V₂.card + 1 ≤ (P.G.neighborFinset u ∩ P.L).card :=
        nat_le_of_lt_add_one_of_le (by push_cast at hP'Q_q ⊢; linarith) (Finset.mem_filter.mp hu).2
      have hu_u : u ∈ usedL := by simp [usedL]
      have hu_notN : u ∉ P.G.neighborFinset u ∩ P.L := by simp [mem_neighborFinset]
      have hsd := card_sdiff_ge_of_mem_not_mem (P.G.neighborFinset u ∩ P.L) usedL hu_u hu_notN
      omega
    · dsimp only
      have hle : P.D.V₁'.card + P.D.V₂.card + 1 ≤ (P.G.neighborFinset v ∩ P.L).card :=
        nat_le_of_lt_add_one_of_le (by push_cast at hP'Q_q ⊢; linarith) (Finset.mem_filter.mp hv).2
      have hv_u : v ∈ usedL := by simp [usedL]
      have hv_notN : v ∉ P.G.neighborFinset v ∩ P.L := by simp [mem_neighborFinset]
      have hsd := card_sdiff_ge_of_mem_not_mem (P.G.neighborFinset v ∩ P.L) usedL hv_u hv_notN
      omega
  obtain ⟨img, himg_adj, himg_mem, himg_inj⟩ :=
    greedy_embed_jobs P.G P.L jobs hjobs_disj usedL hslack u
  let φ : Fin m → Fin n := fun x =>
    if x = P.D.r₁ then u else if x = P.D.r₂ then v else img x
  have hφ_r1 : φ P.D.r₁ = u := by simp [φ]
  have hφ_r2 : φ P.D.r₂ = v := by simp [φ, P.D.hr.ne.symm]
  have hφ_V1' : ∀ a ∈ P.D.V₁', φ a = img a := fun a ha => by
    have h1 : a ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₁ (h ▸ P.D.V₁'_subset_V₁ ha)
    have h2 : a ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₁ (h ▸ P.D.V₁'_subset_V₁ ha)
    simp [φ, h1, h2]
  have hφ_V2 : ∀ b ∈ P.D.V₂, φ b = img b := fun b hb => by
    have h1 : b ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₂ (h ▸ hb)
    have h2 : b ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₂ (h ▸ hb)
    simp [φ, h1, h2]
  have hj1 : (u, P.D.V₁') ∈ jobs := by simp [jobs]
  have hj2 : (v, P.D.V₂) ∈ jobs := by simp [jobs]
  have hcont : P.T.IsContained P.G :=
    P.D.extend_core P.hT P.G P.D.V₁' P.D.V₂ ∅ ∅ P.D.V₁'_subset_V₁ le_rfl le_rfl P.D.V₂'_subset_V₂
      (Finset.empty_subset _) (Finset.empty_subset _) φ
      (by
        intro x hx y hy hxy
        simp only [Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with ((rfl | rfl) | hx1) | hx2 <;>
        rcases hy with ((rfl | rfl) | hy1) | hy2
        · rfl
        · rw [hφ_r1, hφ_r2] at hxy; exact absurd hxy huv.ne
        · rw [hφ_r1, hφ_V1' y hy1] at hxy
          exact absurd (hxy ▸ (by simp [usedL] : u ∈ usedL)) (himg_mem _ hj1 y hy1).2
        · rw [hφ_r1, hφ_V2 y hy2] at hxy
          exact absurd (hxy ▸ (by simp [usedL] : u ∈ usedL)) (himg_mem _ hj2 y hy2).2
        · rw [hφ_r2, hφ_r1] at hxy; exact absurd hxy huv.ne.symm
        · rfl
        · rw [hφ_r2, hφ_V1' y hy1] at hxy
          exact absurd (hxy ▸ (by simp [usedL] : v ∈ usedL)) (himg_mem _ hj1 y hy1).2
        · rw [hφ_r2, hφ_V2 y hy2] at hxy
          exact absurd (hxy ▸ (by simp [usedL] : v ∈ usedL)) (himg_mem _ hj2 y hy2).2
        · rw [hφ_V1' x hx1, hφ_r1] at hxy
          exact absurd (hxy.symm ▸ (by simp [usedL] : u ∈ usedL)) (himg_mem _ hj1 x hx1).2
        · rw [hφ_V1' x hx1, hφ_r2] at hxy
          exact absurd (hxy.symm ▸ (by simp [usedL] : v ∈ usedL)) (himg_mem _ hj1 x hx1).2
        · rw [hφ_V1' x hx1, hφ_V1' y hy1] at hxy
          exact himg_inj _ hj1 _ hj1 x hx1 y hy1 hxy
        · rw [hφ_V1' x hx1, hφ_V2 y hy2] at hxy
          exact himg_inj _ hj1 _ hj2 x hx1 y hy2 hxy
        · rw [hφ_V2 x hx2, hφ_r1] at hxy
          exact absurd (hxy.symm ▸ (by simp [usedL] : u ∈ usedL)) (himg_mem _ hj2 x hx2).2
        · rw [hφ_V2 x hx2, hφ_r2] at hxy
          exact absurd (hxy.symm ▸ (by simp [usedL] : v ∈ usedL)) (himg_mem _ hj2 x hx2).2
        · rw [hφ_V2 x hx2, hφ_V1' y hy1] at hxy
          exact himg_inj _ hj2 _ hj1 x hx2 y hy1 hxy
        · rw [hφ_V2 x hx2, hφ_V2 y hy2] at hxy
          exact himg_inj _ hj2 _ hj2 x hx2 y hy2 hxy)
      (by rw [hφ_r1, hφ_r2]; exact huv)
      (fun a ha => by rw [hφ_r1, hφ_V1' a ha]; exact himg_adj _ hj1 a ha)
      (fun b hb => by rw [hφ_r2, hφ_V2 b hb]; exact himg_adj _ hj2 b hb)
      (by simp) (by simp)
      (fun _ => by rw [hφ_r1]; exact P.hL_deg (P.hB_sub_L hu))
      (fun h => absurd rfl h)
      (fun a ha _ => by rw [hφ_V1' a ha]; exact P.hL_deg (himg_mem _ hj1 a ha).1)
      (fun b hb _ => by rw [hφ_V2 b (P.D.V₂'_subset_V₂ hb)]; exact P.hL_deg (himg_mem _ hj2 b (P.D.V₂'_subset_V₂ hb)).1)
  exact P.hnot hcont

/-! ### Paso 2 (`eq:deg_B>k/4` y `eq:N`): `N ⊆ A`, `deg_B(v) < k/4`, `2|B| ≤ |N|` -/

lemma hN_sub_A : P.N ⊆ P.A := by
  intro v hv
  have hvL : v ∈ P.L := (Finset.mem_filter.mp hv).1
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
  have hv_notB : v ∉ P.B := fun hvB =>
    P.step1_B_indep v hvB u (Finset.mem_inter.mp hu).2
      ((mem_neighborFinset P.G v u).mp (Finset.mem_inter.mp hu).1)
  rw [← P.hAB_union, Finset.mem_union] at hvL
  exact hvL.resolve_right hv_notB

lemma step2_side (D' : Diam5Decomp P.T)
    (h1' : (D'.V₁'.card : ℚ) < (k : ℚ) / 4)
    (h2' : (D'.V₂'.card : ℚ) < (k : ℚ) / 2)
    {v : Fin n} (hv : v ∈ P.N) :
    ((P.G.neighborFinset v ∩ P.B).card : ℚ) < (k : ℚ) / 4 := by
  classical
  by_contra hge
  push Not at hge
  have hvL : v ∈ P.L := (Finset.mem_filter.mp hv).1
  have hv_notB : v ∉ P.B := Finset.disjoint_left.mp P.hAB_disj (P.hN_sub_A hv)
  have hcard_B : D'.V₁'.card + 1 ≤ (P.G.neighborFinset v ∩ P.B).card :=
    nat_le_of_lt_add_one_of_le (by push_cast; linarith) hge
  obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hcard_B
  obtain ⟨u, huS1⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  have huB : u ∈ P.B := (Finset.mem_inter.mp (hS1_sub huS1)).2
  have hvu : P.G.Adj v u := (mem_neighborFinset P.G v u).mp (Finset.mem_inter.mp (hS1_sub huS1)).1
  let S1' : Finset (Fin n) := S1.erase u
  have hS1'_card : S1'.card = D'.V₁'.card := by rw [Finset.card_erase_of_mem huS1, hS1_card]; omega
  have e1 : D'.V₁' ≃ S1' := Fintype.equivOfCardEq (by simp [hS1'_card])
  have hNu_erase : D'.V₂'.card ≤ ((P.G.neighborFinset u ∩ P.L).erase v).card := by
    have hle : D'.V₂'.card + 1 ≤ (P.G.neighborFinset u ∩ P.L).card :=
      nat_le_of_lt_add_one_of_le (by push_cast; linarith) (Finset.mem_filter.mp huB).2
    have hv_in : v ∈ P.G.neighborFinset u ∩ P.L :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset P.G u v).mpr hvu.symm, hvL⟩
    rw [Finset.card_erase_of_mem hv_in]; omega
  obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hNu_erase
  have e2 : D'.V₂' ≃ S2 := Fintype.equivOfCardEq (by simp [hS2_card])
  have hv_notS1' : v ∉ S1' := fun h => hv_notB (Finset.mem_inter.mp (hS1_sub (Finset.erase_subset u S1 h))).2
  have hu_notS1' : u ∉ S1' := Finset.notMem_erase u S1
  have hv_notS2 : v ∉ S2 := fun h => (Finset.mem_erase.mp (hS2_sub h)).1 rfl
  have hu_notS2 : u ∉ S2 := fun h =>
    ((mem_neighborFinset P.G u u).mp (Finset.mem_inter.mp (Finset.erase_subset v _ (hS2_sub h))).1).ne rfl
  have hS1'_disj_S2 : Disjoint S1' S2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzB : z ∈ P.B := (Finset.mem_inter.mp (hS1_sub (Finset.erase_subset u S1 hz1))).2
    have huz : P.G.Adj u z := (mem_neighborFinset P.G u z).mp (Finset.mem_inter.mp (Finset.erase_subset v _ (hS2_sub hz2))).1
    exact P.step1_B_indep u huB z hzB huz
  let φ : Fin m → Fin n := fun x =>
    if x = D'.r₁ then v
    else if x = D'.r₂ then u
    else if h1 : x ∈ D'.V₁' then (e1 ⟨x, h1⟩).1
    else if h2 : x ∈ D'.V₂' then (e2 ⟨x, h2⟩).1
    else v
  have hφ_r1 : φ D'.r₁ = v := by simp [φ]
  have hφ_r2 : φ D'.r₂ = u := by simp [φ, D'.hr.ne.symm]
  have hφ_V1' : ∀ a (ha : a ∈ D'.V₁'), φ a = (e1 ⟨a, ha⟩).1 := fun a ha => by
    have h1 : a ≠ D'.r₁ := fun h => D'.r₁_notMem_V₁ (h ▸ D'.V₁'_subset_V₁ ha)
    have h2 : a ≠ D'.r₂ := fun h => D'.r₂_notMem_V₁ (h ▸ D'.V₁'_subset_V₁ ha)
    simp [φ, h1, h2, ha]
  have hφ_V2' : ∀ b (hb : b ∈ D'.V₂'), φ b = (e2 ⟨b, hb⟩).1 := fun b hb => by
    have h1 : b ≠ D'.r₁ := fun h => D'.r₁_notMem_V₂ (h ▸ D'.V₂'_subset_V₂ hb)
    have h2 : b ≠ D'.r₂ := fun h => D'.r₂_notMem_V₂ (h ▸ D'.V₂'_subset_V₂ hb)
    have h3 : b ∉ D'.V₁' := fun h => Finset.disjoint_left.mp (D'.V₁_disj_V₂ P.hT) (D'.V₁'_subset_V₁ h) (D'.V₂'_subset_V₂ hb)
    simp [φ, h1, h2, h3, hb]
  have hcont : P.T.IsContained P.G :=
    D'.extend_core P.hT P.G D'.V₁' D'.V₂' ∅ ∅ D'.V₁'_subset_V₁ le_rfl D'.V₂'_subset_V₂ le_rfl
      (Finset.empty_subset _) (Finset.empty_subset _) φ
      (by
        intro x hx y hy hxy
        simp only [Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with ((rfl | rfl) | hx1) | hx2 <;>
        rcases hy with ((rfl | rfl) | hy1) | hy2
        · rfl
        · rw [hφ_r1, hφ_r2] at hxy; exact absurd hxy hvu.ne
        · rw [hφ_r1, hφ_V1' y hy1] at hxy; exact absurd (hxy ▸ (e1 ⟨y, hy1⟩).2) hv_notS1'
        · rw [hφ_r1, hφ_V2' y hy2] at hxy; exact absurd (hxy ▸ (e2 ⟨y, hy2⟩).2) hv_notS2
        · rw [hφ_r2, hφ_r1] at hxy; exact absurd hxy hvu.ne.symm
        · rfl
        · rw [hφ_r2, hφ_V1' y hy1] at hxy; exact absurd (hxy ▸ (e1 ⟨y, hy1⟩).2) hu_notS1'
        · rw [hφ_r2, hφ_V2' y hy2] at hxy; exact absurd (hxy ▸ (e2 ⟨y, hy2⟩).2) hu_notS2
        · rw [hφ_V1' x hx1, hφ_r1] at hxy; exact absurd (hxy.symm ▸ (e1 ⟨x, hx1⟩).2) hv_notS1'
        · rw [hφ_V1' x hx1, hφ_r2] at hxy; exact absurd (hxy.symm ▸ (e1 ⟨x, hx1⟩).2) hu_notS1'
        · rw [hφ_V1' x hx1, hφ_V1' y hy1] at hxy
          exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
        · rw [hφ_V1' x hx1, hφ_V2' y hy2] at hxy
          exact absurd (hxy ▸ (e2 ⟨y, hy2⟩).2) (Finset.disjoint_left.mp hS1'_disj_S2 (e1 ⟨x, hx1⟩).2)
        · rw [hφ_V2' x hx2, hφ_r1] at hxy; exact absurd (hxy.symm ▸ (e2 ⟨x, hx2⟩).2) hv_notS2
        · rw [hφ_V2' x hx2, hφ_r2] at hxy; exact absurd (hxy.symm ▸ (e2 ⟨x, hx2⟩).2) hu_notS2
        · rw [hφ_V2' x hx2, hφ_V1' y hy1] at hxy
          exact absurd (hxy.symm ▸ (e2 ⟨x, hx2⟩).2) (Finset.disjoint_left.mp hS1'_disj_S2 (e1 ⟨y, hy1⟩).2)
        · rw [hφ_V2' x hx2, hφ_V2' y hy2] at hxy
          exact congrArg Subtype.val (e2.injective (Subtype.ext hxy)))
      (by rw [hφ_r1, hφ_r2]; exact hvu)
      (fun a ha => by
        rw [hφ_r1, hφ_V1' a ha]
        exact (mem_neighborFinset P.G v _).mp (Finset.mem_inter.mp (hS1_sub (Finset.erase_subset u S1 (e1 ⟨a, ha⟩).2))).1)
      (fun b hb => by
        rw [hφ_r2, hφ_V2' b hb]
        exact (mem_neighborFinset P.G u _).mp (Finset.mem_inter.mp (Finset.erase_subset v _ (hS2_sub (e2 ⟨b, hb⟩).2))).1)
      (by simp) (by simp)
      (fun _ => by rw [hφ_r1]; exact P.hL_deg hvL)
      (fun _ => by rw [hφ_r2]; exact P.hL_deg (P.hB_sub_L huB))
      (fun a ha _ => by
        rw [hφ_V1' a ha]
        exact P.hL_deg (P.hB_sub_L (Finset.mem_inter.mp (hS1_sub (Finset.erase_subset u S1 (e1 ⟨a, ha⟩).2))).2))
      (fun b hb _ => by
        rw [hφ_V2' b hb]
        exact P.hL_deg (Finset.mem_inter.mp (Finset.erase_subset v _ (hS2_sub (e2 ⟨b, hb⟩).2))).2)
  exact P.hnot hcont

lemma step2_deg_B_lt : ∀ v ∈ P.N, ((P.G.neighborFinset v ∩ P.B).card : ℚ) < (k : ℚ) / 4 := by
  have hsum' : (P.D.V₁'.card : ℚ) + (P.D.V₂'.card : ℚ) < (k : ℚ) / 2 := by
    have hV2 : P.D.V₂'.card ≤ P.D.V₂.card := Finset.card_le_card P.D.V₂'_subset_V₂
    have h1 := P.hP'Q
    have h2 : ((P.D.V₁'.card + P.D.V₂'.card : ℕ) : ℚ) ≤ ((P.D.V₁'.card + P.D.V₂.card : ℕ) : ℚ) := by
      exact_mod_cast (by omega : P.D.V₁'.card + P.D.V₂'.card ≤ P.D.V₁'.card + P.D.V₂.card)
    push_cast at h1 h2; linarith
  by_cases h1 : (P.D.V₁'.card : ℚ) < (k : ℚ) / 4
  · exact fun v hv => P.step2_side P.D h1 (by linarith) hv
  · have h2 : (P.D.V₂'.card : ℚ) < (k : ℚ) / 4 := by linarith
    exact fun v hv => P.step2_side P.D.swap (by simpa [P.D.swap_V₁'] using h2)
      (by simpa [P.D.swap_V₂'] using (by linarith : (P.D.V₁'.card : ℚ) < (k : ℚ) / 2)) hv

lemma step2_card_N : 2 * P.B.card ≤ P.N.card := by
  have hB_nbr_N : ∀ u ∈ P.B, P.G.neighborFinset u ∩ P.L = P.G.neighborFinset u ∩ P.N := by
    intro u hu; ext v
    simp only [Finset.mem_inter, N, Finset.mem_filter]
    constructor
    · rintro ⟨huv, hvL⟩
      exact ⟨huv, hvL, ⟨u, Finset.mem_inter.mpr ⟨(mem_neighborFinset P.G v u).mpr ((mem_neighborFinset P.G u v).mp huv).symm, hu⟩⟩⟩
    · rintro ⟨huv, hvL, _⟩; exact ⟨huv, hvL⟩
  have hlow : (P.B.card : ℚ) * ((k : ℚ) / 2) ≤ (edgeCount P.G P.B P.N : ℚ) := by
    unfold edgeCount; push_cast
    calc
      (P.B.card : ℚ) * ((k : ℚ) / 2) = ∑ _u ∈ P.B, ((k : ℚ) / 2) := by simp
      _ ≤ ∑ u ∈ P.B, ((P.G.neighborFinset u ∩ P.N).card : ℚ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← hB_nbr_N u hu]; exact (Finset.mem_filter.mp hu).2
  have hhigh : (edgeCount P.G P.N P.B : ℚ) ≤ (P.N.card : ℚ) * ((k : ℚ) / 4) := by
    unfold edgeCount; push_cast
    calc
      ∑ v ∈ P.N, ((P.G.neighborFinset v ∩ P.B).card : ℚ)
          ≤ ∑ _v ∈ P.N, ((k : ℚ) / 4) := Finset.sum_le_sum fun v hv => le_of_lt (P.step2_deg_B_lt v hv)
      _ = (P.N.card : ℚ) * ((k : ℚ) / 4) := by simp
  have hcomm : (edgeCount P.G P.B P.N : ℚ) = (edgeCount P.G P.N P.B : ℚ) := by
    exact_mod_cast edgeCount_comm P.G P.B P.N
  have hk_q := P.hk_q
  have h2 : (2 * P.B.card : ℚ) ≤ (P.N.card : ℚ) := by nlinarith
  exact_mod_cast h2

/-! ### Helper unificado para Paso 3 y Paso 5a (`embed_V1'CL_V2L`) -/

lemma embed_V1'CL_V2L (u v : Fin n)
    (hu : u ∈ P.L)
    (hv_case : v ∈ P.C ∨ (v ∈ P.B ∧ ∀ x ∈ P.B, ∀ y ∈ P.C, ¬ P.G.Adj x y))
    (huv : P.G.Adj u v)
    (hdeg_u : P.D.V₁'.card + 1 ≤ (P.G.neighborFinset u ∩ (P.C ∪ P.L)).card) :
    False := by
  classical
  have hv_in_CL : v ∈ P.C ∪ P.L := by
    rcases hv_case with hvC | ⟨hvB, _⟩
    · exact Finset.mem_union_left P.L hvC
    · exact Finset.mem_union_right P.C (P.hB_sub_L hvB)
  have hv_in_NuCL : v ∈ P.G.neighborFinset u ∩ (P.C ∪ P.L) :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset P.G u v).mpr huv, hv_in_CL⟩
  have hcard_S1 : P.D.V₁'.card ≤ ((P.G.neighborFinset u ∩ (P.C ∪ P.L)).erase v).card := by
    rw [Finset.card_erase_of_mem hv_in_NuCL]; omega
  obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hcard_S1
  have e1 : P.D.V₁' ≃ S1 := Fintype.equivOfCardEq (by simp [hS1_card])
  let φ₁ : Fin m → Fin n := fun a => if h : a ∈ P.D.V₁' then (e1 ⟨a, h⟩).1 else u
  let V₁C : Finset (Fin m) := P.D.V₁'.filter (fun a => φ₁ a ∈ P.C)
  let V₁L : Finset (Fin m) := P.D.V₁'.filter (fun a => φ₁ a ∈ P.L)
  have hV1C_sub : V₁C ⊆ P.D.V₁' := Finset.filter_subset _ _
  have hV1L_sub : V₁L ⊆ P.D.V₁' := Finset.filter_subset _ _
  have hV1_split : ∀ a ∈ P.D.V₁', a ∈ V₁C ∨ a ∈ V₁L := by
    intro a ha
    have hmem := (Finset.mem_inter.mp (Finset.erase_subset v _ (hS1_sub (e1 ⟨a, ha⟩).2))).2
    rw [Finset.mem_union] at hmem
    simp only [V₁C, V₁L, Finset.mem_filter, φ₁, dif_pos ha]
    rcases hmem with hC | hL; exact Or.inl ⟨ha, hC⟩; exact Or.inr ⟨ha, hL⟩
  have hV1CL_disj : Disjoint V₁C V₁L := by
    rw [Finset.disjoint_left]; intro a haC haL
    exact Finset.disjoint_left.mp P.hCL_disj (Finset.mem_filter.mp haC).2 (Finset.mem_filter.mp haL).2
  let baseL : Finset (Fin n) := if v ∈ P.C then {u} else {u, v}
  let imgV1L : Finset (Fin n) := V₁L.image φ₁
  let usedL : Finset (Fin n) := baseL ∪ imgV1L
  have hu_not_S1 : u ∉ S1 := fun h =>
    ((mem_neighborFinset P.G u u).mp (Finset.mem_inter.mp (Finset.erase_subset v _ (hS1_sub h))).1).ne rfl
  have hv_not_S1 : v ∉ S1 := fun h => (Finset.mem_erase.mp (hS1_sub h)).1 rfl
  have husedL_card : usedL.card ≤ (if v ∈ P.C then 1 else 2) + V₁L.card := by
    have h1 : usedL.card ≤ baseL.card + imgV1L.card := Finset.card_union_le _ _
    have h2 : imgV1L.card ≤ V₁L.card := Finset.card_image_le
    have h3 : baseL.card ≤ if v ∈ P.C then 1 else 2 := by
      by_cases hvC : v ∈ P.C
      · simp [baseL, hvC]
      · simp [baseL, hvC, Finset.card_pair huv.ne]
    omega
  have hW1_budget : V₁L.card + (V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum ≤ P.D.W₁.card := by
    have hsum_V1C : (V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum = ∑ a ∈ V₁C, (P.D.leaves₁ a).card := by simp
    have hV1L_le : V₁L.card ≤ ∑ a ∈ V₁L, (P.D.leaves₁ a).card := by
      calc V₁L.card = ∑ _a ∈ V₁L, 1 := by simp
      _ ≤ ∑ a ∈ V₁L, (P.D.leaves₁ a).card :=
        Finset.sum_le_sum fun a ha => Finset.card_pos.mpr (Finset.mem_filter.mp (hV1L_sub ha)).2
    have hW1_eq : P.D.W₁.card = ∑ a ∈ P.D.V₁', (P.D.leaves₁ a).card := by
      rw [P.D.W₁_eq_biUnion_V₁', Finset.card_biUnion (fun a ha b hb hab =>
        P.D.leaves₁_disj P.hT a (P.D.V₁'_subset_V₁ ha) b (P.D.V₁'_subset_V₁ hb) hab)]
    have hunion_eq : V₁C ∪ V₁L = P.D.V₁' := by
      ext a; simp only [Finset.mem_union]
      constructor
      · rintro (h | h); exact hV1C_sub h; exact hV1L_sub h
      · exact hV1_split a
    rw [hsum_V1C, hW1_eq, ← hunion_eq, Finset.sum_union hV1CL_disj]; omega
  let jobs : List (Fin n × Finset (Fin m)) :=
    (V₁C.toList.map (fun a => (φ₁ a, P.D.leaves₁ a))) ++ [(v, P.D.V₂)]
  have hjobs_disj : jobs.Pairwise (fun j₁ j₂ => Disjoint j₁.2 j₂.2) := by
    rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList V₁C).imp_of_mem fun {a b} ha hb hab =>
        P.D.leaves₁_disj P.hT a (P.D.V₁'_subset_V₁ (hV1C_sub (Finset.mem_toList.mp ha)))
          b (P.D.V₁'_subset_V₁ (hV1C_sub (Finset.mem_toList.mp hb))) hab
    · intro j₁ hj₁ j₂ hj₂
      simp only [List.mem_map, Finset.mem_toList] at hj₁
      simp only [List.mem_singleton] at hj₂
      obtain ⟨a, ha, rfl⟩ := hj₁; subst hj₂
      have hsub : P.D.leaves₁ a ⊆ P.D.W₁ := by
        rw [P.D.W₁_eq_biUnion_V₁']; exact Finset.subset_biUnion_of_mem P.D.leaves₁ (hV1C_sub ha)
      exact Finset.disjoint_of_subset_left hsub (P.D.V₂_disj_W₁ P.hT).symm
  have htot_eq : (jobs.map (fun x => x.2.card)).sum =
      (V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum + P.D.V₂.card := by
    simp [jobs, Function.comp_def]
  have hRQ_q := P.hRQ
  have hslack : ∀ j ∈ jobs, (jobs.map (fun x => x.2.card)).sum ≤ ((P.G.neighborFinset j.1 ∩ P.L) \ usedL).card := by
    intro j hj
    rw [htot_eq]
    have hdeg_parent : (k : ℚ) / 2 ≤ ((P.G.neighborFinset j.1 ∩ P.L).card : ℚ) := by
      simp only [jobs, List.mem_append, List.mem_map, Finset.mem_toList, List.mem_singleton] at hj
      rcases hj with ⟨a, ha, rfl⟩ | rfl
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
      · rcases hv_case with hvC | ⟨hvB, _⟩
        · exact (Finset.mem_filter.mp hvC).2
        · exact (Finset.mem_filter.mp hvB).2
    have hbound : 1 + V₁L.card + ((V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum + P.D.V₂.card) ≤
        (P.G.neighborFinset j.1 ∩ P.L).card := by
      have hlt : ((1 + V₁L.card + ((V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum + P.D.V₂.card) : ℕ) : ℚ) <
          (k : ℚ) / 2 + 1 := by
        have hle : V₁L.card + (V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum + P.D.V₂.card ≤
            P.D.V₂.card + P.D.W₁.card := by omega
        have hle_q : ((V₁L.card + (V₁C.toList.map (fun a => (P.D.leaves₁ a).card)).sum + P.D.V₂.card : ℕ) : ℚ) ≤
            ((P.D.V₂.card + P.D.W₁.card : ℕ) : ℚ) := by exact_mod_cast hle
        push_cast at hle_q hRQ_q ⊢; linarith
      exact nat_le_of_lt_add_one_of_le hlt hdeg_parent
    by_cases hvC : v ∈ P.C
    · have hsd := card_sdiff_ge_basic (P.G.neighborFinset j.1 ∩ P.L) usedL
      simp only [hvC, ↓reduceIte] at husedL_card; omega
    · have hvB : v ∈ P.B ∧ ∀ x ∈ P.B, ∀ y ∈ P.C, ¬ P.G.Adj x y := hv_case.resolve_left hvC
      have hv_used : v ∈ usedL := by simp [usedL, baseL, hvC]
      have hv_notN : v ∉ P.G.neighborFinset j.1 ∩ P.L := by
        intro hmem
        have hadj : P.G.Adj j.1 v := (mem_neighborFinset P.G j.1 v).mp (Finset.mem_inter.mp hmem).1
        simp only [jobs, List.mem_append, List.mem_map, Finset.mem_toList, List.mem_singleton] at hj
        rcases hj with ⟨a, ha, rfl⟩ | rfl
        · exact hvB.2 v hvB.1 (φ₁ a) (Finset.mem_filter.mp ha).2 hadj.symm
        · exact hadj.ne rfl
      have hsd := card_sdiff_ge_of_mem_not_mem (P.G.neighborFinset j.1 ∩ P.L) usedL hv_used hv_notN
      simp only [hvC, ↓reduceIte] at husedL_card; omega
  obtain ⟨img, himg_adj, himg_mem, himg_inj⟩ :=
    greedy_embed_jobs P.G P.L jobs hjobs_disj usedL hslack u
  let Q₁ : Finset (Fin m) := V₁C.biUnion P.D.leaves₁
  let φ : Fin m → Fin n := fun x =>
    if x = P.D.r₁ then u else if x = P.D.r₂ then v else if x ∈ P.D.V₁' then φ₁ x else img x
  have hφ_r1 : φ P.D.r₁ = u := by simp [φ]
  have hφ_r2 : φ P.D.r₂ = v := by simp [φ, P.D.hr.ne.symm]
  have hφ_V1' : ∀ a ∈ P.D.V₁', φ a = φ₁ a := fun a ha => by
    have h1 : a ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₁ (h ▸ P.D.V₁'_subset_V₁ ha)
    have h2 : a ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₁ (h ▸ P.D.V₁'_subset_V₁ ha)
    simp [φ, h1, h2, ha]
  have hφ_V2 : ∀ b ∈ P.D.V₂, φ b = img b := fun b hb => by
    have h1 : b ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₂ (h ▸ hb)
    have h2 : b ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₂ (h ▸ hb)
    have h3 : b ∉ P.D.V₁' := fun h => Finset.disjoint_left.mp (P.D.V₁_disj_V₂ P.hT) (P.D.V₁'_subset_V₁ h) hb
    simp [φ, h1, h2, h3]
  have hφ_Q1 : ∀ w ∈ Q₁, φ w = img w := fun w hw => by
    have hwW1 : w ∈ P.D.W₁ := by rw [P.D.W₁_eq_biUnion_V₁']; exact Finset.biUnion_subset_biUnion_of_subset_left _ hV1C_sub hw
    have h1 : w ≠ P.D.r₁ := fun h => P.D.r₁_notMem_W₁ (h ▸ hwW1)
    have h2 : w ≠ P.D.r₂ := fun h => P.D.r₂_notMem_W₁ P.hT (h ▸ hwW1)
    have h3 : w ∉ P.D.V₁' := fun h => Finset.disjoint_left.mp (P.D.V₁_disj_W₁ P.hT) (P.D.V₁'_subset_V₁ h) hwW1
    simp [φ, h1, h2, h3]
  have hmem_V2 : (v, P.D.V₂) ∈ jobs := by simp [jobs]
  have hmem_leaf : ∀ a ∈ V₁C, (φ₁ a, P.D.leaves₁ a) ∈ jobs := fun a ha => by
    simp only [jobs, List.mem_append, List.mem_map, Finset.mem_toList]; exact Or.inl ⟨a, ha, rfl⟩
  have himg_disj_all : ∀ j ∈ jobs, ∀ w ∈ j.2,
      img w ≠ u ∧ img w ≠ v ∧ ∀ a ∈ P.D.V₁', img w ≠ φ₁ a := by
    intro j hj w hw
    have ⟨hwL, hw_not_used⟩ := himg_mem j hj w hw
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hu_in : u ∈ usedL := by by_cases hvC : v ∈ P.C <;> simp [usedL, baseL, hvC]
      exact hw_not_used (h ▸ hu_in)
    · intro h
      by_cases hvC : v ∈ P.C
      · exact Finset.disjoint_left.mp P.hCL_disj (h ▸ hvC) hwL
      · exact hw_not_used (h ▸ (by simp [usedL, baseL, hvC]))
    · intro a ha h
      rcases hV1_split a ha with haC | haL
      · exact Finset.disjoint_left.mp P.hCL_disj (h ▸ (Finset.mem_filter.mp haC).2) hwL
      · exact hw_not_used (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem φ₁ haL))
  have hcont : P.T.IsContained P.G :=
    P.D.extend_core P.hT P.G P.D.V₁' P.D.V₂ V₁C ∅ P.D.V₁'_subset_V₁ le_rfl le_rfl P.D.V₂'_subset_V₂
      hV1C_sub (Finset.empty_subset _) φ
      (by
        intro x hx y hy hxy
        simp only [Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with (((rfl | rfl) | hx1) | hx2) | hxQ <;>
        rcases hy with (((rfl | rfl) | hy1) | hy2) | hyQ
        · rfl
        · rw [hφ_r1, hφ_r2] at hxy; exact absurd hxy huv.ne
        · rw [hφ_r1, hφ_V1' y hy1] at hxy; simp only [φ₁, dif_pos hy1] at hxy
          exact absurd (hxy ▸ (e1 ⟨y, hy1⟩).2) hu_not_S1
        · rw [hφ_r1, hφ_V2 y hy2] at hxy; exact absurd hxy.symm (himg_disj_all _ hmem_V2 y hy2).1
        · rw [hφ_r1, hφ_Q1 y hyQ] at hxy
          obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp hyQ
          exact absurd hxy.symm (himg_disj_all _ (hmem_leaf a haC) y hya).1
        · rw [hφ_r2, hφ_r1] at hxy; exact absurd hxy huv.ne.symm
        · rfl
        · rw [hφ_r2, hφ_V1' y hy1] at hxy; simp only [φ₁, dif_pos hy1] at hxy
          exact absurd (hxy ▸ (e1 ⟨y, hy1⟩).2) hv_not_S1
        · rw [hφ_r2, hφ_V2 y hy2] at hxy; exact absurd hxy.symm (himg_disj_all _ hmem_V2 y hy2).2.1
        · rw [hφ_r2, hφ_Q1 y hyQ] at hxy
          obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp hyQ
          exact absurd hxy.symm (himg_disj_all _ (hmem_leaf a haC) y hya).2.1
        · rw [hφ_V1' x hx1, hφ_r1] at hxy; simp only [φ₁, dif_pos hx1] at hxy
          exact absurd (hxy.symm ▸ (e1 ⟨x, hx1⟩).2) hu_not_S1
        · rw [hφ_V1' x hx1, hφ_r2] at hxy; simp only [φ₁, dif_pos hx1] at hxy
          exact absurd (hxy.symm ▸ (e1 ⟨x, hx1⟩).2) hv_not_S1
        · rw [hφ_V1' x hx1, hφ_V1' y hy1] at hxy; simp only [φ₁, dif_pos hx1, dif_pos hy1] at hxy
          exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
        · rw [hφ_V1' x hx1, hφ_V2 y hy2] at hxy
          exact absurd hxy.symm ((himg_disj_all _ hmem_V2 y hy2).2.2 x hx1)
        · rw [hφ_V1' x hx1, hφ_Q1 y hyQ] at hxy
          obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp hyQ
          exact absurd hxy.symm ((himg_disj_all _ (hmem_leaf a haC) y hya).2.2 x hx1)
        · rw [hφ_V2 x hx2, hφ_r1] at hxy; exact absurd hxy (himg_disj_all _ hmem_V2 x hx2).1
        · rw [hφ_V2 x hx2, hφ_r2] at hxy; exact absurd hxy (himg_disj_all _ hmem_V2 x hx2).2.1
        · rw [hφ_V2 x hx2, hφ_V1' y hy1] at hxy
          exact absurd hxy ((himg_disj_all _ hmem_V2 x hx2).2.2 y hy1)
        · rw [hφ_V2 x hx2, hφ_V2 y hy2] at hxy
          exact himg_inj _ hmem_V2 _ hmem_V2 x hx2 y hy2 hxy
        · rw [hφ_V2 x hx2, hφ_Q1 y hyQ] at hxy
          obtain ⟨a, haC, hya⟩ := Finset.mem_biUnion.mp hyQ
          exact himg_inj _ hmem_V2 _ (hmem_leaf a haC) x hx2 y hya hxy
        · rw [hφ_Q1 x hxQ, hφ_r1] at hxy
          obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxQ
          exact absurd hxy (himg_disj_all _ (hmem_leaf a haC) x hxa).1
        · rw [hφ_Q1 x hxQ, hφ_r2] at hxy
          obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxQ
          exact absurd hxy (himg_disj_all _ (hmem_leaf a haC) x hxa).2.1
        · rw [hφ_Q1 x hxQ, hφ_V1' y hy1] at hxy
          obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxQ
          exact absurd hxy ((himg_disj_all _ (hmem_leaf a haC) x hxa).2.2 y hy1)
        · rw [hφ_Q1 x hxQ, hφ_V2 y hy2] at hxy
          obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxQ
          exact himg_inj _ (hmem_leaf a haC) _ hmem_V2 x hxa y hy2 hxy
        · rw [hφ_Q1 x hxQ, hφ_Q1 y hyQ] at hxy
          obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxQ
          obtain ⟨b, hbC, hyb⟩ := Finset.mem_biUnion.mp hyQ
          exact himg_inj _ (hmem_leaf a haC) _ (hmem_leaf b hbC) x hxa y hyb hxy)
      (by rw [hφ_r1, hφ_r2]; exact huv)
      (fun a ha => by
        rw [hφ_r1, hφ_V1' a ha]; simp only [φ₁, dif_pos ha]
        exact (mem_neighborFinset P.G u _).mp (Finset.mem_inter.mp (Finset.erase_subset v _ (hS1_sub (e1 ⟨a, ha⟩).2))).1)
      (fun b hb => by rw [hφ_r2, hφ_V2 b hb]; exact himg_adj _ hmem_V2 b hb)
      (fun a ha w hw => by
        have hwQ : w ∈ Q₁ := Finset.mem_biUnion.mpr ⟨a, ha, hw⟩
        rw [hφ_V1' a (hV1C_sub ha), hφ_Q1 w hwQ]
        exact himg_adj _ (hmem_leaf a ha) w hw)
      (by simp)
      (fun _ => by rw [hφ_r1]; exact P.hL_deg hu)
      (fun h => absurd rfl h)
      (fun a ha ha_notC => by
        have haL : a ∈ V₁L := (hV1_split a ha).resolve_left ha_notC
        rw [hφ_V1' a ha]; exact P.hL_deg (Finset.mem_filter.mp haL).2)
      (fun b hb _ => by
        rw [hφ_V2 b (P.D.V₂'_subset_V₂ hb)]
        exact P.hL_deg (himg_mem _ hmem_V2 b (P.D.V₂'_subset_V₂ hb)).1)
  exact P.hnot hcont

/-! ### Paso 3 (`eq:X-C_edge`, `eq:X=B`, `eq:BC`): `e(X, C) = 0`, `X = B`, `e(B, C) = 0` -/

lemma step3_no_XC_edge : ∀ u ∈ P.X, ∀ v ∈ P.C, ¬ P.G.Adj u v := by
  intro u hu v hv huv
  have h1 := P.hP'Q
  have hV1'_lt : (P.D.V₁'.card : ℚ) < (k : ℚ) / 2 := by
    have hle : (P.D.V₁'.card : ℚ) ≤ ((P.D.V₁'.card + P.D.V₂.card : ℕ) : ℚ) := by
      exact_mod_cast (by omega : P.D.V₁'.card ≤ P.D.V₁'.card + P.D.V₂.card)
    linarith
  have hle : P.D.V₁'.card + 1 ≤ (P.G.neighborFinset u ∩ (P.C ∪ P.L)).card :=
    nat_le_of_lt_add_one_of_le (by push_cast; linarith) (Finset.mem_filter.mp hu).2
  exact P.embed_V1'CL_V2L u v (Finset.mem_filter.mp hu).1 (Or.inl hv) huv hle

lemma step3_X_eq_B : P.X = P.B := by
  ext u
  simp only [X, B, Finset.mem_filter]
  constructor
  · rintro ⟨huL, hdeg⟩
    refine ⟨huL, ?_⟩
    have heq : P.G.neighborFinset u ∩ (P.C ∪ P.L) = P.G.neighborFinset u ∩ P.L := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨huv, hvC | hvL⟩
        · exact absurd ((mem_neighborFinset P.G u v).mp huv)
            (P.step3_no_XC_edge u (Finset.mem_filter.mpr ⟨huL, hdeg⟩) v hvC)
        · exact ⟨huv, hvL⟩
      · rintro ⟨huv, hvL⟩; exact ⟨huv, Or.inr hvL⟩
    rwa [← heq]
  · rintro ⟨huL, hdeg⟩
    refine ⟨huL, le_trans hdeg ?_⟩
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right)

lemma step3_no_BC_edge : ∀ x ∈ P.B, ∀ y ∈ P.C, ¬ P.G.Adj x y :=
  fun x hx => P.step3_no_XC_edge x (P.step3_X_eq_B ▸ hx)

lemma hA_deg_CL {v : Fin n} (hv : v ∈ P.A) :
    ((P.G.neighborFinset v ∩ (P.C ∪ P.L)).card : ℚ) < (k : ℚ) / 2 := by
  have hv_notX : v ∉ P.X := by rw [P.step3_X_eq_B]; exact Finset.disjoint_left.mp P.hAB_disj hv
  by_contra hge
  push Not at hge
  exact hv_notX (Finset.mem_filter.mpr ⟨P.hA_sub_L hv, hge⟩)

/-! ### Paso 4 (`eq:D`, `eq:config-1`): `Dset ≠ ∅` y existe `w ∈ N` con `deg_{C ∪ L}(w) ≥ k / 4` -/

lemma step4_D_nonempty : P.Dset.Nonempty := by
  have hS_ne : P.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hL_univ : P.L = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hvL; exact Finset.notMem_empty v (hemp ▸ Finset.mem_compl.mpr hvL)
    have hB_univ : P.B = Finset.univ := by
      ext v; simp only [B, hL_univ, Finset.mem_filter, Finset.mem_univ, Finset.inter_univ, true_and, iff_true]
      have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by
        exact_mod_cast P.hL_deg_k (by rw [hL_univ]; exact Finset.mem_univ v)
      have := P.hk_q; linarith
    have hL_ne : P.L.Nonempty := by
      have hn_q : (0 : ℚ) < (n : ℚ) := by have := P.hn; exact_mod_cast (by omega : 0 < n)
      have hge : (n : ℚ) / 2 ≤ (P.L.card : ℚ) := P.hL_ge
      have hpos : (0 : ℚ) < (P.L.card : ℚ) := by linarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨u, huL⟩ := hL_ne
    have hdeg_pos : 0 < (P.G.neighborFinset u).card := by have := P.hL_deg_k huL; have := P.hk_pos; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg_pos
    exact P.step1_B_indep u (hB_univ ▸ Finset.mem_univ u) v (hB_univ ▸ Finset.mem_univ v) ((mem_neighborFinset P.G u v).mp hv)
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hC_ne : P.C.Nonempty := by rw [← P.hCD_union, hemp, Finset.union_empty] at hS_ne; exact hS_ne
  obtain ⟨v, hvC⟩ := hC_ne
  have hpos : 0 < (P.G.neighborFinset v ∩ P.L).card := by
    have h1 := (Finset.mem_filter.mp hvC).2; have := P.hk_q
    have : (0 : ℚ) < ((P.G.neighborFinset v ∩ P.L).card : ℚ) := by linarith
    exact_mod_cast this
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have huL : u ∈ P.L := (Finset.mem_inter.mp hu).2
  have hvu : P.G.Adj v u := (mem_neighborFinset P.G v u).mp (Finset.mem_inter.mp hu).1
  have hu_notB : u ∉ P.B := fun huB => P.step3_no_BC_edge u huB v hvC hvu.symm
  have huA : u ∈ P.A := by rw [← P.hAB_union, Finset.mem_union] at huL; exact huL.resolve_right hu_notB
  have hCL_lt := P.hA_deg_CL huA
  have hCL_univ : P.C ∪ P.L = Finset.univ := by
    ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hzL : z ∈ P.L
    · exact Or.inr hzL
    · have hzS : z ∈ P.S := Finset.mem_compl.mpr hzL
      rw [← P.hCD_union, hemp, Finset.union_empty] at hzS; exact Or.inl hzS
  rw [hCL_univ, Finset.inter_univ] at hCL_lt
  have hdk : (k : ℚ) ≤ ((P.G.neighborFinset u).card : ℚ) := by exact_mod_cast P.hL_deg_k huL
  have := P.hk_q; linarith

lemma step4_exists_w : ∃ w ∈ P.N, (k : ℚ) / 4 ≤ ((P.G.neighborFinset w ∩ (P.C ∪ P.L)).card : ℚ) := by
  by_contra hnone
  push Not at hnone
  have hsplit_D : ∀ v : Fin n,
      (P.G.neighborFinset v ∩ (P.C ∪ P.L)).card + (P.G.neighborFinset v ∩ P.Dset).card =
      (P.G.neighborFinset v).card := by
    intro v
    rw [← P.hCL_compl, ← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hA_minus_N : ((P.A \ P.N).card : ℚ) * ((k : ℚ) / 2) ≤ (edgeCount P.G (P.A \ P.N) P.Dset : ℚ) := by
    unfold edgeCount; push_cast
    calc
      ((P.A \ P.N).card : ℚ) * ((k : ℚ) / 2) = ∑ _v ∈ P.A \ P.N, ((k : ℚ) / 2) := by simp
      _ ≤ ∑ v ∈ P.A \ P.N, ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvA : v ∈ P.A := (Finset.mem_sdiff.mp hv).1
          have hs : ((P.G.neighborFinset v ∩ (P.C ∪ P.L)).card : ℚ) + ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) =
              ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast hsplit_D v
          have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (P.hA_sub_L hvA)
          have hlt := P.hA_deg_CL hvA; linarith
  have hN_D : (P.N.card : ℚ) * (3 * (k : ℚ) / 4) ≤ (edgeCount P.G P.N P.Dset : ℚ) := by
    unfold edgeCount; push_cast
    calc
      (P.N.card : ℚ) * (3 * (k : ℚ) / 4) = ∑ _v ∈ P.N, (3 * (k : ℚ) / 4) := by simp
      _ ≤ ∑ v ∈ P.N, ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hs : ((P.G.neighborFinset v ∩ (P.C ∪ P.L)).card : ℚ) + ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) =
              ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast hsplit_D v
          have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (P.hA_sub_L (P.hN_sub_A hv))
          have hlt := hnone v hv; linarith
  have he_AD : (edgeCount P.G P.A P.Dset : ℚ) =
      (edgeCount P.G (P.A \ P.N) P.Dset : ℚ) + (edgeCount P.G P.N P.Dset : ℚ) := by
    have hA_eq : (P.A \ P.N) ∪ P.N = P.A := Finset.sdiff_union_of_subset P.hN_sub_A
    have h1 := edgeCount_union_left P.G (P.A \ P.N) P.N P.Dset Finset.sdiff_disjoint
    rw [hA_eq] at h1
    exact_mod_cast h1
  have he_DA_lt : (edgeCount P.G P.Dset P.A : ℚ) < (P.Dset.card : ℚ) * ((k : ℚ) / 2) := by
    unfold edgeCount; push_cast
    calc
      ∑ v ∈ P.Dset, ((P.G.neighborFinset v ∩ P.A).card : ℚ)
          < ∑ _v ∈ P.Dset, ((k : ℚ) / 2) := by
            refine Finset.sum_lt_sum_of_nonempty P.step4_D_nonempty fun v hv => ?_
            have hle : ((P.G.neighborFinset v ∩ P.A).card : ℚ) ≤ ((P.G.neighborFinset v ∩ P.L).card : ℚ) := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left P.hA_sub_L)
            exact lt_of_le_of_lt hle (Finset.mem_filter.mp hv).2
      _ = (P.Dset.card : ℚ) * ((k : ℚ) / 2) := by simp
  have hcomm : (edgeCount P.G P.A P.Dset : ℚ) = (edgeCount P.G P.Dset P.A : ℚ) := by
    exact_mod_cast edgeCount_comm P.G P.A P.Dset
  have hcard_AN : ((P.A \ P.N).card : ℚ) + (P.N.card : ℚ) = (P.A.card : ℚ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card P.hN_sub_A
  have h2B : (2 * P.B.card : ℚ) ≤ (P.N.card : ℚ) := by exact_mod_cast P.step2_card_N
  have hL_card : (P.A.card : ℚ) + (P.B.card : ℚ) = (P.L.card : ℚ) := by
    have := Finset.card_union_of_disjoint P.hAB_disj; rw [P.hAB_union] at this; exact_mod_cast this.symm
  have hD_le_S : (P.Dset.card : ℚ) ≤ (P.S.card : ℚ) := by exact_mod_cast Finset.card_le_card P.hD_sub_S
  have hS_le_L_q : (P.S.card : ℚ) ≤ (P.L.card : ℚ) := by exact_mod_cast P.hS_le_L
  have hk_q := P.hk_q
  nlinarith

/-! ### Paso 5 (`eq:B-C`, `eq:V2`, `eq:P'US`, `eq:QP`): `|V₂| < k/4` y `|V₁| + |V₂| < k/2` -/

lemma step5_V₁'_ge : (k : ℚ) / 4 ≤ (P.D.V₁'.card : ℚ) := by
  obtain ⟨w, hwN, hw_deg⟩ := P.step4_exists_w
  obtain ⟨u, hu_wB⟩ := (Finset.mem_filter.mp hwN).2
  by_contra hlt
  push Not at hlt
  have hle : P.D.V₁'.card + 1 ≤ (P.G.neighborFinset w ∩ (P.C ∪ P.L)).card :=
    nat_le_of_lt_add_one_of_le (by push_cast; linarith) hw_deg
  exact P.embed_V1'CL_V2L w u (Finset.mem_filter.mp hwN).1
    (Or.inr ⟨(Finset.mem_inter.mp hu_wB).2, P.step3_no_BC_edge⟩)
    ((mem_neighborFinset P.G w u).mp (Finset.mem_inter.mp hu_wB).1) hle

lemma step5_V₂_lt : (P.D.V₂.card : ℚ) < (k : ℚ) / 4 := by
  have h1 : (P.D.V₁'.card : ℚ) ≤ (P.D.W₁.card : ℚ) := by exact_mod_cast P.D.card_V₁'_le_W₁ P.hT
  have h2 := P.hRQ; push_cast at h2
  have h3 := P.step5_V₁'_ge
  linarith

lemma step5_P'US : (k : ℚ) / 2 ≤ ((P.D.V₁'.card + P.D.W₂.card : ℕ) : ℚ) := by
  classical
  obtain ⟨w, hwN, hw_deg⟩ := P.step4_exists_w
  have hwL : w ∈ P.L := (Finset.mem_filter.mp hwN).1
  obtain ⟨u, hu_wB⟩ := (Finset.mem_filter.mp hwN).2
  have huB : u ∈ P.B := (Finset.mem_inter.mp hu_wB).2
  have hwu : P.G.Adj w u := (mem_neighborFinset P.G w u).mp (Finset.mem_inter.mp hu_wB).1
  by_contra hlt
  push Not at hlt
  have hV₂_lt := P.step5_V₂_lt
  have hu_in_CL : u ∈ P.G.neighborFinset w ∩ (P.C ∪ P.L) :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset P.G w u).mpr hwu, Finset.mem_union_right P.C (P.hB_sub_L huB)⟩
  have hcard_S2 : P.D.V₂.card ≤ ((P.G.neighborFinset w ∩ (P.C ∪ P.L)).erase u).card := by
    have hle : P.D.V₂.card + 1 ≤ (P.G.neighborFinset w ∩ (P.C ∪ P.L)).card :=
      nat_le_of_lt_add_one_of_le (by push_cast; linarith) hw_deg
    rw [Finset.card_erase_of_mem hu_in_CL]; omega
  obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hcard_S2
  let SC : Finset (Fin n) := S2 ∩ P.C
  let SL : Finset (Fin n) := S2 ∩ P.L
  have hSC_disj_SL : Disjoint SC SL :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right P.hCL_disj
  have hSC_union_SL : SC ∪ SL = S2 := by
    ext z; simp only [SC, SL, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hCL := (Finset.mem_inter.mp (Finset.erase_subset u _ (hS2_sub h))).2
      rw [Finset.mem_union] at hCL
      rcases hCL with hC | hL; exact Or.inl ⟨h, hC⟩; exact Or.inr ⟨h, hL⟩
  have hSC_SL_card : SC.card + SL.card = P.D.V₂.card := by
    rw [← Finset.card_union_of_disjoint hSC_disj_SL, hSC_union_SL, hS2_card]
  have hex_part : ∃ V₂C V₂L : Finset (Fin m),
      V₂C ⊆ P.D.V₂ ∧ V₂L ⊆ P.D.V₂ ∧ Disjoint V₂C V₂L ∧ V₂C ∪ V₂L = P.D.V₂ ∧
      V₂C.card = SC.card ∧ V₂L.card = SL.card ∧
      (V₂C ∩ P.D.V₂' = ∅ ∨ V₂L ⊆ P.D.V₂') := by
    by_cases hle : SC.card ≤ (P.D.V₂ \ P.D.V₂').card
    · obtain ⟨V₂C, hV₂C_sub, hV₂C_card⟩ := Finset.exists_subset_card_eq hle
      refine ⟨V₂C, P.D.V₂ \ V₂C, Finset.Subset.trans hV₂C_sub Finset.sdiff_subset, Finset.sdiff_subset,
        Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.Subset.trans hV₂C_sub Finset.sdiff_subset),
        hV₂C_card, ?_, Or.inl ?_⟩
      · rw [Finset.card_sdiff_of_subset (Finset.Subset.trans hV₂C_sub Finset.sdiff_subset), hV₂C_card]; omega
      · ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hz; exact (Finset.mem_sdiff.mp (hV₂C_sub hz)).2
    · have hgt : (P.D.V₂ \ P.D.V₂').card < SC.card := lt_of_not_ge hle
      have hrem : SC.card - (P.D.V₂ \ P.D.V₂').card ≤ P.D.V₂'.card := by
        have := Finset.card_sdiff_add_card_eq_card P.D.V₂'_subset_V₂; omega
      obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hrem
      let V₂C : Finset (Fin m) := (P.D.V₂ \ P.D.V₂') ∪ Z
      let V₂L : Finset (Fin m) := P.D.V₂' \ Z
      have hdisj_Z : Disjoint (P.D.V₂ \ P.D.V₂') Z :=
        Finset.disjoint_of_subset_right hZ_sub Finset.sdiff_disjoint
      refine ⟨V₂C, V₂L, ?_, Finset.Subset.trans Finset.sdiff_subset P.D.V₂'_subset_V₂, ?_, ?_, ?_, ?_, Or.inr Finset.sdiff_subset⟩
      · exact Finset.union_subset Finset.sdiff_subset (Finset.Subset.trans hZ_sub P.D.V₂'_subset_V₂)
      · rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint, Finset.disjoint_sdiff⟩
      · ext z; simp only [V₂C, V₂L, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ((⟨h, _⟩ | hZ) | ⟨h', _⟩)
          · exact h
          · exact P.D.V₂'_subset_V₂ (hZ_sub hZ)
          · exact P.D.V₂'_subset_V₂ h'
        · intro hz
          by_cases hz' : z ∈ P.D.V₂'
          · by_cases hzZ : z ∈ Z; exact Or.inl (Or.inr hzZ); exact Or.inr ⟨hz', hzZ⟩
          · exact Or.inl (Or.inl ⟨hz, hz'⟩)
      · rw [Finset.card_union_of_disjoint hdisj_Z, hZ_card]; omega
      · have := Finset.card_sdiff_add_card_eq_card P.D.V₂'_subset_V₂
        rw [Finset.card_sdiff_of_subset hZ_sub, hZ_card]; omega
  obtain ⟨V₂C, V₂L, hV₂C_sub, hV₂L_sub, hV₂_disj, hV₂_union, hV₂C_card, hV₂L_card, hopt⟩ := hex_part
  have eC : V₂C ≃ SC := Fintype.equivOfCardEq (by simp [hV₂C_card])
  have eL : V₂L ≃ SL := Fintype.equivOfCardEq (by simp [hV₂L_card])
  let φ₂ : Fin m → Fin n := fun b =>
    if h1 : b ∈ V₂C then (eC ⟨b, h1⟩).1
    else if h2 : b ∈ V₂L then (eL ⟨b, h2⟩).1
    else w
  let P₂C : Finset (Fin m) := V₂C ∩ P.D.V₂'
  have hP₂C_sub : P₂C ⊆ P.D.V₂' := Finset.inter_subset_right
  have hP₂C_sub_C : P₂C ⊆ V₂C := Finset.inter_subset_left
  let W₂C : Finset (Fin m) := P₂C.biUnion P.D.leaves₂
  have hbudget_q : ((V₂L.card + W₂C.card + P.D.V₁'.card : ℕ) : ℚ) < (k : ℚ) / 2 := by
    have hW₂C_eq : W₂C.card = ∑ b ∈ P₂C, (P.D.leaves₂ b).card :=
      Finset.card_biUnion (fun a ha b hb hab =>
        P.D.leaves₂_disj P.hT a (P.D.V₂'_subset_V₂ (hP₂C_sub ha)) b (P.D.V₂'_subset_V₂ (hP₂C_sub hb)) hab)
    rcases hopt with hemp | hL_sub_V₂'
    · have hW0 : W₂C.card = 0 := by simp [W₂C, P₂C, hemp]
      have hle : V₂L.card + W₂C.card + P.D.V₁'.card ≤ P.D.V₁'.card + P.D.V₂.card := by
        have := Finset.card_le_card hV₂L_sub; omega
      have hle_q : ((V₂L.card + W₂C.card + P.D.V₁'.card : ℕ) : ℚ) ≤ ((P.D.V₁'.card + P.D.V₂.card : ℕ) : ℚ) := by
        exact_mod_cast hle
      exact lt_of_le_of_lt hle_q P.hP'Q
    · have hdisj_LP : Disjoint V₂L P₂C := Finset.disjoint_of_subset_right hP₂C_sub_C hV₂_disj.symm
      have hV₂L_le : V₂L.card ≤ ∑ b ∈ V₂L, (P.D.leaves₂ b).card := by
        calc V₂L.card = ∑ _b ∈ V₂L, 1 := by simp
        _ ≤ ∑ b ∈ V₂L, (P.D.leaves₂ b).card :=
          Finset.sum_le_sum fun b hb => Finset.card_pos.mpr (Finset.mem_filter.mp (hL_sub_V₂' hb)).2
      have hW₂_eq : P.D.W₂.card = ∑ b ∈ P.D.V₂', (P.D.leaves₂ b).card := by
        rw [P.D.W₂_eq_biUnion_V₂', Finset.card_biUnion (fun a ha b hb hab =>
          P.D.leaves₂_disj P.hT a (P.D.V₂'_subset_V₂ ha) b (P.D.V₂'_subset_V₂ hb) hab)]
      have hsub_union : V₂L ∪ P₂C ⊆ P.D.V₂' := Finset.union_subset hL_sub_V₂' hP₂C_sub
      have hsum_le : ∑ b ∈ V₂L ∪ P₂C, (P.D.leaves₂ b).card ≤ P.D.W₂.card := by
        rw [hW₂_eq]; exact Finset.sum_le_sum_of_subset hsub_union
      rw [Finset.sum_union hdisj_LP] at hsum_le
      have hle : V₂L.card + W₂C.card + P.D.V₁'.card ≤ P.D.V₁'.card + P.D.W₂.card := by omega
      have hle_q : ((V₂L.card + W₂C.card + P.D.V₁'.card : ℕ) : ℚ) ≤ ((P.D.V₁'.card + P.D.W₂.card : ℕ) : ℚ) := by
        exact_mod_cast hle
      exact lt_of_le_of_lt hle_q hlt
  let usedL : Finset (Fin n) := {w, u} ∪ SL
  have husedL_card : usedL.card ≤ 2 + V₂L.card := by
    have h1 : usedL.card ≤ ({w, u} : Finset (Fin n)).card + SL.card := Finset.card_union_le _ _
    have h2 : ({w, u} : Finset (Fin n)).card = 2 := Finset.card_pair hwu.ne
    omega
  let jobs : List (Fin n × Finset (Fin m)) :=
    (P₂C.toList.map (fun b => (φ₂ b, P.D.leaves₂ b))) ++ [(u, P.D.V₁')]
  have hjobs_disj : jobs.Pairwise (fun j₁ j₂ => Disjoint j₁.2 j₂.2) := by
    rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList P₂C).imp_of_mem fun {a b} ha hb hab =>
        P.D.leaves₂_disj P.hT a (P.D.V₂'_subset_V₂ (hP₂C_sub (Finset.mem_toList.mp ha)))
          b (P.D.V₂'_subset_V₂ (hP₂C_sub (Finset.mem_toList.mp hb))) hab
    · intro j₁ hj₁ j₂ hj₂
      simp only [List.mem_map, Finset.mem_toList] at hj₁
      simp only [List.mem_singleton] at hj₂
      obtain ⟨b, hb, rfl⟩ := hj₁; subst hj₂
      have hsub : P.D.leaves₂ b ⊆ P.D.W₂ := by
        rw [P.D.W₂_eq_biUnion_V₂']; exact Finset.subset_biUnion_of_mem P.D.leaves₂ (hP₂C_sub hb)
      exact Disjoint.mono hsub P.D.V₁'_subset_V₁ (P.D.V₁_disj_W₂ P.hT).symm
  have htot_eq : (jobs.map (fun x => x.2.card)).sum = W₂C.card + P.D.V₁'.card := by
    have hW₂C_eq : W₂C.card = ∑ b ∈ P₂C, (P.D.leaves₂ b).card :=
      Finset.card_biUnion (fun a ha b hb hab =>
        P.D.leaves₂_disj P.hT a (P.D.V₂'_subset_V₂ (hP₂C_sub ha)) b (P.D.V₂'_subset_V₂ (hP₂C_sub hb)) hab)
    have hsum : (P₂C.toList.map (fun b => (P.D.leaves₂ b).card)).sum = ∑ b ∈ P₂C, (P.D.leaves₂ b).card := by simp
    simp [jobs, Function.comp_def, hsum, hW₂C_eq]
  have hslack : ∀ j ∈ jobs, (jobs.map (fun x => x.2.card)).sum ≤ ((P.G.neighborFinset j.1 ∩ P.L) \ usedL).card := by
    intro j hj
    rw [htot_eq]
    have hdeg_p : (k : ℚ) / 2 ≤ ((P.G.neighborFinset j.1 ∩ P.L).card : ℚ) := by
      simp only [jobs, List.mem_append, List.mem_map, Finset.mem_toList, List.mem_singleton] at hj
      rcases hj with ⟨b, hb, rfl⟩ | rfl
      · have hbC : b ∈ V₂C := hP₂C_sub_C hb
        suffices ∀ z, z = (eC ⟨b, hbC⟩).1 → (k : ℚ) / 2 ≤ ((P.G.neighborFinset z ∩ P.L).card : ℚ) from
          this (φ₂ b) (by simp [φ₂, hbC])
        rintro _ rfl
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (eC ⟨b, hbC⟩).2).2).2
      · exact (Finset.mem_filter.mp huB).2
    have hbound : 1 + V₂L.card + (W₂C.card + P.D.V₁'.card) ≤ (P.G.neighborFinset j.1 ∩ P.L).card :=
      nat_le_of_lt_add_one_of_le (by push_cast at hbudget_q ⊢; linarith) hdeg_p
    have hu_used : u ∈ usedL := by simp [usedL]
    have hu_notN : u ∉ P.G.neighborFinset j.1 ∩ P.L := by
      intro hmem
      have hadj : P.G.Adj j.1 u := (mem_neighborFinset P.G j.1 u).mp (Finset.mem_inter.mp hmem).1
      simp only [jobs, List.mem_append, List.mem_map, Finset.mem_toList, List.mem_singleton] at hj
      rcases hj with ⟨b, hb, rfl⟩ | rfl
      · have hbC : b ∈ V₂C := hP₂C_sub_C hb
        have hφ2_eq : φ₂ b = (eC ⟨b, hbC⟩).1 := by simp [φ₂, hbC]
        rw [hφ2_eq] at hadj
        exact P.step3_no_BC_edge u huB _ (Finset.mem_inter.mp (eC ⟨b, hbC⟩).2).2 hadj.symm
      · exact hadj.ne rfl
    have hsd := card_sdiff_ge_of_mem_not_mem (P.G.neighborFinset j.1 ∩ P.L) usedL hu_used hu_notN
    omega
  obtain ⟨img, himg_adj, himg_mem, himg_inj⟩ :=
    greedy_embed_jobs P.G P.L jobs hjobs_disj usedL hslack w
  have hw_not_S2 : w ∉ S2 := fun h =>
    ((mem_neighborFinset P.G w w).mp (Finset.mem_inter.mp (Finset.erase_subset u _ (hS2_sub h))).1).ne rfl
  have hu_not_S2 : u ∉ S2 := fun h => (Finset.mem_erase.mp (hS2_sub h)).1 rfl
  let φ : Fin m → Fin n := fun x =>
    if x = P.D.r₁ then u else if x = P.D.r₂ then w else if x ∈ P.D.V₂ then φ₂ x else img x
  have hφ_r1 : φ P.D.r₁ = u := by simp [φ]
  have hφ_r2 : φ P.D.r₂ = w := by simp [φ, P.D.hr.ne.symm]
  have hφ_V2 : ∀ b ∈ P.D.V₂, φ b = φ₂ b := fun b hb => by
    have h1 : b ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₂ (h ▸ hb)
    have h2 : b ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₂ (h ▸ hb)
    simp [φ, h1, h2, hb]
  have hφ_V1' : ∀ a ∈ P.D.V₁', φ a = img a := fun a ha => by
    have h1 : a ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₁ (h ▸ P.D.V₁'_subset_V₁ ha)
    have h2 : a ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₁ (h ▸ P.D.V₁'_subset_V₁ ha)
    have h3 : a ∉ P.D.V₂ := fun h => Finset.disjoint_left.mp (P.D.V₁_disj_V₂ P.hT) (P.D.V₁'_subset_V₁ ha) h
    simp [φ, h1, h2, h3]
  have hφ_W2C : ∀ z ∈ W₂C, φ z = img z := fun z hz => by
    have hzW2 : z ∈ P.D.W₂ := by rw [P.D.W₂_eq_biUnion_V₂']; exact Finset.biUnion_subset_biUnion_of_subset_left _ hP₂C_sub hz
    have h1 : z ≠ P.D.r₁ := fun h => P.D.r₁_notMem_W₂ P.hT (h ▸ hzW2)
    have h2 : z ≠ P.D.r₂ := fun h => P.D.r₂_notMem_W₂ (h ▸ hzW2)
    have h3 : z ∉ P.D.V₂ := fun h => Finset.disjoint_left.mp (P.D.V₂_disj_W₂ P.hT) h hzW2
    simp [φ, h1, h2, h3]
  have hφ₂_in_S2 : ∀ b ∈ P.D.V₂, φ₂ b ∈ S2 := by
    intro b hb; rw [← hV₂_union, Finset.mem_union] at hb
    rcases hb with hbC | hbL
    · simp only [φ₂, dif_pos hbC]; exact (Finset.mem_inter.mp (eC ⟨b, hbC⟩).2).1
    · have hnotC : b ∉ V₂C := fun h => Finset.disjoint_left.mp hV₂_disj h hbL
      simp only [φ₂, dif_neg hnotC, dif_pos hbL]; exact (Finset.mem_inter.mp (eL ⟨b, hbL⟩).2).1
  have hφ₂_inj : ∀ x ∈ P.D.V₂, ∀ y ∈ P.D.V₂, φ₂ x = φ₂ y → x = y := by
    intro x hx y hy hxy
    rw [← hV₂_union, Finset.mem_union] at hx hy
    rcases hx with hxC | hxL <;> rcases hy with hyC | hyL
    · simp only [φ₂, dif_pos hxC, dif_pos hyC] at hxy
      exact congrArg Subtype.val (eC.injective (Subtype.ext hxy))
    · have hny : y ∉ V₂C := fun h => Finset.disjoint_left.mp hV₂_disj h hyL
      simp only [φ₂, dif_pos hxC, dif_neg hny, dif_pos hyL] at hxy
      exact absurd (hxy ▸ (eL ⟨y, hyL⟩).2) (Finset.disjoint_left.mp hSC_disj_SL (eC ⟨x, hxC⟩).2)
    · have hnx : x ∉ V₂C := fun h => Finset.disjoint_left.mp hV₂_disj h hxL
      simp only [φ₂, dif_neg hnx, dif_pos hxL, dif_pos hyC] at hxy
      exact absurd (hxy.symm ▸ (eL ⟨x, hxL⟩).2) (Finset.disjoint_left.mp hSC_disj_SL (eC ⟨y, hyC⟩).2)
    · have hnx : x ∉ V₂C := fun h => Finset.disjoint_left.mp hV₂_disj h hxL
      have hny : y ∉ V₂C := fun h => Finset.disjoint_left.mp hV₂_disj h hyL
      simp only [φ₂, dif_neg hnx, dif_pos hxL, dif_neg hny, dif_pos hyL] at hxy
      exact congrArg Subtype.val (eL.injective (Subtype.ext hxy))
  have hmem_V1' : (u, P.D.V₁') ∈ jobs := by simp [jobs]
  have hmem_leaf2 : ∀ b ∈ P₂C, (φ₂ b, P.D.leaves₂ b) ∈ jobs := fun b hb => by
    simp only [jobs, List.mem_append, List.mem_map, Finset.mem_toList]; exact Or.inl ⟨b, hb, rfl⟩
  have himg_disj_all : ∀ j ∈ jobs, ∀ z ∈ j.2,
      img z ≠ u ∧ img z ≠ w ∧ ∀ b ∈ P.D.V₂, img z ≠ φ₂ b := by
    intro j hj z hz
    have ⟨hzL, hz_not_used⟩ := himg_mem j hj z hz
    refine ⟨fun h => hz_not_used (h ▸ (by simp [usedL])),
            fun h => hz_not_used (h ▸ (by simp [usedL])), ?_⟩
    intro b hb h
    rw [← hV₂_union, Finset.mem_union] at hb
    rcases hb with hbC | hbL
    · simp only [φ₂, dif_pos hbC] at h
      exact Finset.disjoint_left.mp P.hCL_disj (h ▸ (Finset.mem_inter.mp (eC ⟨b, hbC⟩).2).2) hzL
    · have hnotC : b ∉ V₂C := fun h' => Finset.disjoint_left.mp hV₂_disj h' hbL
      simp only [φ₂, dif_neg hnotC, dif_pos hbL] at h
      exact hz_not_used (Finset.mem_union_right _ (h ▸ (eL ⟨b, hbL⟩).2))
  have hcont : P.T.IsContained P.G :=
    P.D.extend_core P.hT P.G P.D.V₁' P.D.V₂ ∅ P₂C P.D.V₁'_subset_V₁ le_rfl le_rfl P.D.V₂'_subset_V₂
      (Finset.empty_subset _) hP₂C_sub φ
      (by
        intro x hx y hy hxy
        simp only [Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with (((rfl | rfl) | hx1) | hx2) | hxQ <;>
        rcases hy with (((rfl | rfl) | hy1) | hy2) | hyQ
        · rfl
        · rw [hφ_r1, hφ_r2] at hxy; exact absurd hxy hwu.ne.symm
        · rw [hφ_r1, hφ_V1' y hy1] at hxy; exact absurd hxy.symm (himg_disj_all _ hmem_V1' y hy1).1
        · rw [hφ_r1, hφ_V2 y hy2] at hxy; exact absurd (hxy ▸ hφ₂_in_S2 y hy2) hu_not_S2
        · rw [hφ_r1, hφ_W2C y hyQ] at hxy
          obtain ⟨b, hbC, hyb⟩ := Finset.mem_biUnion.mp hyQ
          exact absurd hxy.symm (himg_disj_all _ (hmem_leaf2 b hbC) y hyb).1
        · rw [hφ_r2, hφ_r1] at hxy; exact absurd hxy hwu.ne
        · rfl
        · rw [hφ_r2, hφ_V1' y hy1] at hxy; exact absurd hxy.symm (himg_disj_all _ hmem_V1' y hy1).2.1
        · rw [hφ_r2, hφ_V2 y hy2] at hxy; exact absurd (hxy ▸ hφ₂_in_S2 y hy2) hw_not_S2
        · rw [hφ_r2, hφ_W2C y hyQ] at hxy
          obtain ⟨b, hbC, hyb⟩ := Finset.mem_biUnion.mp hyQ
          exact absurd hxy.symm (himg_disj_all _ (hmem_leaf2 b hbC) y hyb).2.1
        · rw [hφ_V1' x hx1, hφ_r1] at hxy; exact absurd hxy (himg_disj_all _ hmem_V1' x hx1).1
        · rw [hφ_V1' x hx1, hφ_r2] at hxy; exact absurd hxy (himg_disj_all _ hmem_V1' x hx1).2.1
        · rw [hφ_V1' x hx1, hφ_V1' y hy1] at hxy
          exact himg_inj _ hmem_V1' _ hmem_V1' x hx1 y hy1 hxy
        · rw [hφ_V1' x hx1, hφ_V2 y hy2] at hxy
          exact absurd hxy ((himg_disj_all _ hmem_V1' x hx1).2.2 y hy2)
        · rw [hφ_V1' x hx1, hφ_W2C y hyQ] at hxy
          obtain ⟨b, hbC, hyb⟩ := Finset.mem_biUnion.mp hyQ
          exact himg_inj _ hmem_V1' _ (hmem_leaf2 b hbC) x hx1 y hyb hxy
        · rw [hφ_V2 x hx2, hφ_r1] at hxy; exact absurd (hxy.symm ▸ hφ₂_in_S2 x hx2) hu_not_S2
        · rw [hφ_V2 x hx2, hφ_r2] at hxy; exact absurd (hxy.symm ▸ hφ₂_in_S2 x hx2) hw_not_S2
        · rw [hφ_V2 x hx2, hφ_V1' y hy1] at hxy
          exact absurd hxy.symm ((himg_disj_all _ hmem_V1' y hy1).2.2 x hx2)
        · rw [hφ_V2 x hx2, hφ_V2 y hy2] at hxy; exact hφ₂_inj x hx2 y hy2 hxy
        · rw [hφ_V2 x hx2, hφ_W2C y hyQ] at hxy
          obtain ⟨b, hbC, hyb⟩ := Finset.mem_biUnion.mp hyQ
          exact absurd hxy.symm ((himg_disj_all _ (hmem_leaf2 b hbC) y hyb).2.2 x hx2)
        · rw [hφ_W2C x hxQ, hφ_r1] at hxy
          obtain ⟨b, hbC, hxb⟩ := Finset.mem_biUnion.mp hxQ
          exact absurd hxy (himg_disj_all _ (hmem_leaf2 b hbC) x hxb).1
        · rw [hφ_W2C x hxQ, hφ_r2] at hxy
          obtain ⟨b, hbC, hxb⟩ := Finset.mem_biUnion.mp hxQ
          exact absurd hxy (himg_disj_all _ (hmem_leaf2 b hbC) x hxb).2.1
        · rw [hφ_W2C x hxQ, hφ_V1' y hy1] at hxy
          obtain ⟨b, hbC, hxb⟩ := Finset.mem_biUnion.mp hxQ
          exact himg_inj _ (hmem_leaf2 b hbC) _ hmem_V1' x hxb y hy1 hxy
        · rw [hφ_W2C x hxQ, hφ_V2 y hy2] at hxy
          obtain ⟨b, hbC, hxb⟩ := Finset.mem_biUnion.mp hxQ
          exact absurd hxy ((himg_disj_all _ (hmem_leaf2 b hbC) x hxb).2.2 y hy2)
        · rw [hφ_W2C x hxQ, hφ_W2C y hyQ] at hxy
          obtain ⟨a, haC, hxa⟩ := Finset.mem_biUnion.mp hxQ
          obtain ⟨b, hbC, hyb⟩ := Finset.mem_biUnion.mp hyQ
          exact himg_inj _ (hmem_leaf2 a haC) _ (hmem_leaf2 b hbC) x hxa y hyb hxy)
      (by rw [hφ_r1, hφ_r2]; exact hwu.symm)
      (fun a ha => by rw [hφ_r1, hφ_V1' a ha]; exact himg_adj _ hmem_V1' a ha)
      (fun b hb => by
        rw [hφ_r2, hφ_V2 b hb]
        exact (mem_neighborFinset P.G w _).mp (Finset.mem_inter.mp (Finset.erase_subset u _ (hS2_sub (hφ₂_in_S2 b hb)))).1)
      (by simp)
      (fun b hb z hz => by
        have hzQ : z ∈ W₂C := Finset.mem_biUnion.mpr ⟨b, hb, hz⟩
        rw [hφ_V2 b (P.D.V₂'_subset_V₂ (hP₂C_sub hb)), hφ_W2C z hzQ]
        exact himg_adj _ (hmem_leaf2 b hb) z hz)
      (fun _ => by rw [hφ_r1]; exact P.hL_deg (P.hB_sub_L huB))
      (fun h => absurd rfl h)
      (fun a ha _ => by rw [hφ_V1' a ha]; exact P.hL_deg (himg_mem _ hmem_V1' a ha).1)
      (fun b hb hb_notC => by
        have hb_notV2C : b ∉ V₂C := fun h => hb_notC (Finset.mem_inter.mpr ⟨h, hb⟩)
        have hbL : b ∈ V₂L := by
          have hb2 := P.D.V₂'_subset_V₂ hb
          rw [← hV₂_union, Finset.mem_union] at hb2
          exact hb2.resolve_left hb_notV2C
        have hφ_eq : φ b = (eL ⟨b, hbL⟩).1 := by
          rw [hφ_V2 b (P.D.V₂'_subset_V₂ hb)]
          simp [φ₂, hb_notV2C, hbL]
        rw [hφ_eq]
        exact P.hL_deg (Finset.mem_inter.mp (eL ⟨b, hbL⟩).2).2)
  exact P.hnot hcont

lemma step5_QP : ((P.D.V₁.card + P.D.V₂.card : ℕ) : ℚ) < (k : ℚ) / 2 := by
  have htot := P.D.card_total P.hT
  have h1 := P.D.card_V₁'_le_W₁ P.hT
  have hmk := P.hmk
  have hP'US := P.step5_P'US
  have hle : P.D.V₁.card + P.D.V₂.card + P.D.V₁'.card + P.D.W₂.card + 1 ≤ k := by omega
  have hsum_q : ((P.D.V₁.card + P.D.V₂.card + P.D.V₁'.card + P.D.W₂.card + 1 : ℕ) : ℚ) ≤ (k : ℚ) := by
    exact_mod_cast hle
  push_cast at hP'US hsum_q ⊢
  linarith

/-! ### Paso 6 (`eq:no-vertex`): `Ntilde ⊆ A` y `deg_L(v) < k / 4` para todo `v ∈ Ntilde` -/

lemma hNtilde_sub_A : P.Ntilde ⊆ P.A := by
  intro v hv
  have hvL : v ∈ P.L := (Finset.mem_filter.mp hv).1
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hv).2
  have hvz : P.G.Adj v z := (mem_neighborFinset P.G v z).mp (Finset.mem_inter.mp hz).1
  have hv_notB : v ∉ P.B := fun hvB => by
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hzB | hzC
    · exact P.step1_B_indep v hvB z hzB hvz
    · exact P.step3_no_BC_edge v hvB z hzC hvz
  rw [← P.hAB_union, Finset.mem_union] at hvL
  exact hvL.resolve_right hv_notB

lemma step6_deg_L_lt_Ntilde : ∀ v ∈ P.Ntilde, ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 4 := by
  classical
  intro v hv
  by_contra hge
  push Not at hge
  have hvL : v ∈ P.L := (Finset.mem_filter.mp hv).1
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hv).2
  have hvz : P.G.Adj v z := (mem_neighborFinset P.G v z).mp (Finset.mem_inter.mp hz).1
  have hz_BC : z ∈ P.B ∪ P.C := (Finset.mem_inter.mp hz).2
  have hz_degL : (k : ℚ) / 2 ≤ ((P.G.neighborFinset z ∩ P.L).card : ℚ) := by
    rcases Finset.mem_union.mp hz_BC with hzB | hzC
    · exact (Finset.mem_filter.mp hzB).2
    · exact (Finset.mem_filter.mp hzC).2
  have hV₂_lt := P.step5_V₂_lt
  have hQP := P.step5_QP
  have hcard_S2 : P.D.V₂.card ≤ ((P.G.neighborFinset v ∩ P.L).erase z).card := by
    have hle : P.D.V₂.card + 1 ≤ (P.G.neighborFinset v ∩ P.L).card :=
      nat_le_of_lt_add_one_of_le (by push_cast; linarith) hge
    by_cases hz_in : z ∈ P.G.neighborFinset v ∩ P.L
    · rw [Finset.card_erase_of_mem hz_in]; omega
    · rw [Finset.erase_eq_of_notMem hz_in]; omega
  obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hcard_S2
  have e2 : P.D.V₂ ≃ S2 := Fintype.equivOfCardEq (by simp [hS2_card])
  let used1 : Finset (Fin n) := {v, z} ∪ S2
  have hused1_card : used1.card ≤ 2 + P.D.V₂.card := by
    have h1 : used1.card ≤ ({v, z} : Finset (Fin n)).card + S2.card := Finset.card_union_le _ _
    have h2 : ({v, z} : Finset (Fin n)).card = 2 := Finset.card_pair hvz.ne
    omega
  have hcard_S1 : P.D.V₁.card ≤ ((P.G.neighborFinset z ∩ P.L) \ used1).card := by
    have hle : 1 + P.D.V₂.card + P.D.V₁.card ≤ (P.G.neighborFinset z ∩ P.L).card :=
      nat_le_of_lt_add_one_of_le (by push_cast at hQP ⊢; linarith) hz_degL
    have hz_u : z ∈ used1 := by simp [used1]
    have hz_notN : z ∉ P.G.neighborFinset z ∩ P.L := by simp [mem_neighborFinset]
    have hsd := card_sdiff_ge_of_mem_not_mem (P.G.neighborFinset z ∩ P.L) used1 hz_u hz_notN
    omega
  obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hcard_S1
  have e1 : P.D.V₁ ≃ S1 := Fintype.equivOfCardEq (by simp [hS1_card])
  have hv_notS2 : v ∉ S2 := fun h =>
    ((mem_neighborFinset P.G v v).mp (Finset.mem_inter.mp (Finset.erase_subset z _ (hS2_sub h))).1).ne rfl
  have hz_notS2 : z ∉ S2 := fun h => (Finset.mem_erase.mp (hS2_sub h)).1 rfl
  have hv_notS1 : v ∉ S1 := fun h => (Finset.mem_sdiff.mp (hS1_sub h)).2 (by simp [used1])
  have hz_notS1 : z ∉ S1 := fun h => (Finset.mem_sdiff.mp (hS1_sub h)).2 (by simp [used1])
  have hS1_disj_S2 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (hS1_sub hx1)).2 (Finset.mem_union_right _ hx2)
  let φ : Fin m → Fin n := fun x =>
    if x = P.D.r₁ then z
    else if x = P.D.r₂ then v
    else if h1 : x ∈ P.D.V₁ then (e1 ⟨x, h1⟩).1
    else if h2 : x ∈ P.D.V₂ then (e2 ⟨x, h2⟩).1
    else v
  have hφ_r1 : φ P.D.r₁ = z := by simp [φ]
  have hφ_r2 : φ P.D.r₂ = v := by simp [φ, P.D.hr.ne.symm]
  have hφ_V1 : ∀ a (ha : a ∈ P.D.V₁), φ a = (e1 ⟨a, ha⟩).1 := fun a ha => by
    have h1 : a ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₁ (h ▸ ha)
    have h2 : a ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₁ (h ▸ ha)
    simp [φ, h1, h2, ha]
  have hφ_V2 : ∀ b (hb : b ∈ P.D.V₂), φ b = (e2 ⟨b, hb⟩).1 := fun b hb => by
    have h1 : b ≠ P.D.r₁ := fun h => P.D.r₁_notMem_V₂ (h ▸ hb)
    have h2 : b ≠ P.D.r₂ := fun h => P.D.r₂_notMem_V₂ (h ▸ hb)
    have h3 : b ∉ P.D.V₁ := fun h => Finset.disjoint_left.mp (P.D.V₁_disj_V₂ P.hT) h hb
    simp [φ, h1, h2, h3, hb]
  have hcont : P.T.IsContained P.G :=
    P.D.extend_core P.hT P.G P.D.V₁ P.D.V₂ ∅ ∅ le_rfl P.D.V₁'_subset_V₁ le_rfl P.D.V₂'_subset_V₂
      (Finset.empty_subset _) (Finset.empty_subset _) φ
      (by
        intro x hx y hy hxy
        simp only [Finset.biUnion_empty, Finset.union_empty, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with ((rfl | rfl) | hx1) | hx2 <;>
        rcases hy with ((rfl | rfl) | hy1) | hy2
        · rfl
        · rw [hφ_r1, hφ_r2] at hxy; exact absurd hxy hvz.ne.symm
        · rw [hφ_r1, hφ_V1 y hy1] at hxy; exact absurd (hxy ▸ (e1 ⟨y, hy1⟩).2) hz_notS1
        · rw [hφ_r1, hφ_V2 y hy2] at hxy; exact absurd (hxy ▸ (e2 ⟨y, hy2⟩).2) hz_notS2
        · rw [hφ_r2, hφ_r1] at hxy; exact absurd hxy hvz.ne
        · rfl
        · rw [hφ_r2, hφ_V1 y hy1] at hxy; exact absurd (hxy ▸ (e1 ⟨y, hy1⟩).2) hv_notS1
        · rw [hφ_r2, hφ_V2 y hy2] at hxy; exact absurd (hxy ▸ (e2 ⟨y, hy2⟩).2) hv_notS2
        · rw [hφ_V1 x hx1, hφ_r1] at hxy; exact absurd (hxy.symm ▸ (e1 ⟨x, hx1⟩).2) hz_notS1
        · rw [hφ_V1 x hx1, hφ_r2] at hxy; exact absurd (hxy.symm ▸ (e1 ⟨x, hx1⟩).2) hv_notS1
        · rw [hφ_V1 x hx1, hφ_V1 y hy1] at hxy
          exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
        · rw [hφ_V1 x hx1, hφ_V2 y hy2] at hxy
          exact absurd (hxy ▸ (e2 ⟨y, hy2⟩).2) (Finset.disjoint_left.mp hS1_disj_S2 (e1 ⟨x, hx1⟩).2)
        · rw [hφ_V2 x hx2, hφ_r1] at hxy; exact absurd (hxy.symm ▸ (e2 ⟨x, hx2⟩).2) hz_notS2
        · rw [hφ_V2 x hx2, hφ_r2] at hxy; exact absurd (hxy.symm ▸ (e2 ⟨x, hx2⟩).2) hv_notS2
        · rw [hφ_V2 x hx2, hφ_V1 y hy1] at hxy
          exact absurd (hxy.symm ▸ (e2 ⟨x, hx2⟩).2) (Finset.disjoint_left.mp hS1_disj_S2 (e1 ⟨y, hy1⟩).2)
        · rw [hφ_V2 x hx2, hφ_V2 y hy2] at hxy
          exact congrArg Subtype.val (e2.injective (Subtype.ext hxy)))
      (by rw [hφ_r1, hφ_r2]; exact hvz.symm)
      (fun a ha => by
        rw [hφ_r1, hφ_V1 a ha]
        exact (mem_neighborFinset P.G z _).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hS1_sub (e1 ⟨a, ha⟩).2)).1).1)
      (fun b hb => by
        rw [hφ_r2, hφ_V2 b hb]
        exact (mem_neighborFinset P.G v _).mp (Finset.mem_inter.mp (Finset.erase_subset z _ (hS2_sub (e2 ⟨b, hb⟩).2))).1)
      (by simp) (by simp)
      (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun a ha _ => by
        rw [hφ_V1 a (P.D.V₁'_subset_V₁ ha)]
        exact P.hL_deg (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hS1_sub (e1 ⟨a, P.D.V₁'_subset_V₁ ha⟩).2)).1).2)
      (fun b hb _ => by
        rw [hφ_V2 b (P.D.V₂'_subset_V₂ hb)]
        exact P.hL_deg (Finset.mem_inter.mp (Finset.erase_subset z _ (hS2_sub (e2 ⟨b, P.D.V₂'_subset_V₂ hb⟩).2))).2)
  exact P.hnot hcont

/-! ### Paso 7: Contradicción final por doble conteo (`|L| < |S|`) -/

lemma step7_contradiction (P : PSState n m k) : False := by
  have hsplit_LS : ∀ v : Fin n,
      (P.G.neighborFinset v ∩ P.L).card + (P.G.neighborFinset v ∩ P.S).card = (P.G.neighborFinset v).card := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [S, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
  have hsplit_LCD : ∀ v : Fin n,
      (P.G.neighborFinset v ∩ P.L).card + (P.G.neighborFinset v ∩ P.C).card + (P.G.neighborFinset v ∩ P.Dset).card =
      (P.G.neighborFinset v).card := by
    intro v
    have h1 := hsplit_LS v
    have h2 : (P.G.neighborFinset v ∩ P.C).card + (P.G.neighborFinset v ∩ P.Dset).card = (P.G.neighborFinset v ∩ P.S).card := by
      rw [← P.hCD_union, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right P.hCD_disj
    omega
  have h1_ANt : ((P.A \ P.Ntilde).card : ℚ) * ((k : ℚ) / 2) ≤ (edgeCount P.G (P.A \ P.Ntilde) P.Dset : ℚ) := by
    unfold edgeCount; push_cast
    calc
      ((P.A \ P.Ntilde).card : ℚ) * ((k : ℚ) / 2) = ∑ _v ∈ P.A \ P.Ntilde, ((k : ℚ) / 2) := by simp
      _ ≤ ∑ v ∈ P.A \ P.Ntilde, ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvA : v ∈ P.A := (Finset.mem_sdiff.mp hv).1
          have hv_notNt : v ∉ P.Ntilde := (Finset.mem_sdiff.mp hv).2
          have hnoC : (P.G.neighborFinset v ∩ P.C).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro z hz
            exact hv_notNt (Finset.mem_filter.mpr ⟨P.hA_sub_L hvA, ⟨z, Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hz).1, Finset.mem_union_right P.B (Finset.mem_inter.mp hz).2⟩⟩⟩)
          have hs : ((P.G.neighborFinset v ∩ P.L).card : ℚ) + ((P.G.neighborFinset v ∩ P.C).card : ℚ) +
              ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) = ((P.G.neighborFinset v).card : ℚ) := by
            exact_mod_cast hsplit_LCD v
          have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (P.hA_sub_L hvA)
          have hL_lt : ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 2 := (Finset.mem_filter.mp hvA).2
          have hC0 : ((P.G.neighborFinset v ∩ P.C).card : ℚ) = 0 := by exact_mod_cast hnoC
          linarith
  have h1_Nt : (P.Ntilde.card : ℚ) * (3 * (k : ℚ) / 4) - (edgeCount P.G P.Ntilde P.C : ℚ) ≤
      (edgeCount P.G P.Ntilde P.Dset : ℚ) := by
    have hsum : (P.Ntilde.card : ℚ) * (3 * (k : ℚ) / 4) ≤
        (edgeCount P.G P.Ntilde P.Dset : ℚ) + (edgeCount P.G P.Ntilde P.C : ℚ) := by
      unfold edgeCount; push_cast; rw [← Finset.sum_add_distrib]
      calc
        (P.Ntilde.card : ℚ) * (3 * (k : ℚ) / 4) = ∑ _v ∈ P.Ntilde, (3 * (k : ℚ) / 4) := by simp
        _ ≤ ∑ v ∈ P.Ntilde, (((P.G.neighborFinset v ∩ P.Dset).card : ℚ) + ((P.G.neighborFinset v ∩ P.C).card : ℚ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hs : ((P.G.neighborFinset v ∩ P.L).card : ℚ) + ((P.G.neighborFinset v ∩ P.C).card : ℚ) +
                ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) = ((P.G.neighborFinset v).card : ℚ) := by
              exact_mod_cast hsplit_LCD v
            have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (Finset.mem_filter.mp hv).1
            have hlt := P.step6_deg_L_lt_Ntilde v hv
            linarith
    linarith
  have h1_B : (P.B.card : ℚ) * (k : ℚ) - (edgeCount P.G P.B P.Ntilde : ℚ) ≤ (edgeCount P.G P.B P.Dset : ℚ) := by
    have hsum : (P.B.card : ℚ) * (k : ℚ) ≤ (edgeCount P.G P.B P.Dset : ℚ) + (edgeCount P.G P.B P.Ntilde : ℚ) := by
      unfold edgeCount; push_cast; rw [← Finset.sum_add_distrib]
      calc
        (P.B.card : ℚ) * (k : ℚ) = ∑ _v ∈ P.B, (k : ℚ) := by simp
        _ ≤ ∑ v ∈ P.B, (((P.G.neighborFinset v ∩ P.Dset).card : ℚ) + ((P.G.neighborFinset v ∩ P.Ntilde).card : ℚ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hnoC : (P.G.neighborFinset v ∩ P.C).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro z hz; exact P.step3_no_BC_edge v hv z (Finset.mem_inter.mp hz).2 ((mem_neighborFinset P.G v z).mp (Finset.mem_inter.mp hz).1)
            have hL_eq_Nt : P.G.neighborFinset v ∩ P.L = P.G.neighborFinset v ∩ P.Ntilde := by
              ext z; simp only [Finset.mem_inter, Ntilde, Finset.mem_filter]
              constructor
              · rintro ⟨hvz, hzL⟩
                exact ⟨hvz, hzL, ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset P.G z v).mpr ((mem_neighborFinset P.G v z).mp hvz).symm, Finset.mem_union_left P.C hv⟩⟩⟩
              · rintro ⟨hvz, hzL, _⟩; exact ⟨hvz, hzL⟩
            have hs : ((P.G.neighborFinset v ∩ P.Ntilde).card : ℚ) + ((P.G.neighborFinset v ∩ P.C).card : ℚ) +
                ((P.G.neighborFinset v ∩ P.Dset).card : ℚ) = ((P.G.neighborFinset v).card : ℚ) := by
              rw [← hL_eq_Nt]; exact_mod_cast hsplit_LCD v
            have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (P.hB_sub_L hv)
            have hC0 : ((P.G.neighborFinset v ∩ P.C).card : ℚ) = 0 := by exact_mod_cast hnoC
            linarith
    linarith
  have he_LD_decomp : (edgeCount P.G P.L P.Dset : ℚ) =
      (edgeCount P.G (P.A \ P.Ntilde) P.Dset : ℚ) + (edgeCount P.G P.Ntilde P.Dset : ℚ) + (edgeCount P.G P.B P.Dset : ℚ) := by
    have hA_eq : (P.A \ P.Ntilde) ∪ P.Ntilde = P.A := Finset.sdiff_union_of_subset P.hNtilde_sub_A
    have h1 := edgeCount_union_left P.G P.A P.B P.Dset P.hAB_disj
    have h2 := edgeCount_union_left P.G (P.A \ P.Ntilde) P.Ntilde P.Dset Finset.sdiff_disjoint
    rw [P.hAB_union] at h1; rw [hA_eq] at h2
    have h3 : edgeCount P.G P.L P.Dset =
        edgeCount P.G (P.A \ P.Ntilde) P.Dset + edgeCount P.G P.Ntilde P.Dset + edgeCount P.G P.B P.Dset := by omega
    exact_mod_cast h3
  have he_DL_le : (edgeCount P.G P.Dset P.L : ℚ) ≤ (P.Dset.card : ℚ) * ((k : ℚ) / 2) := by
    unfold edgeCount; push_cast
    calc
      ∑ v ∈ P.Dset, ((P.G.neighborFinset v ∩ P.L).card : ℚ)
          ≤ ∑ _v ∈ P.Dset, ((k : ℚ) / 2) := Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
      _ = (P.Dset.card : ℚ) * ((k : ℚ) / 2) := by simp
  have he_Nt_BC : (edgeCount P.G P.Ntilde (P.B ∪ P.C) : ℚ) ≤ (P.Ntilde.card : ℚ) * ((k : ℚ) / 2) := by
    unfold edgeCount; push_cast
    calc
      ∑ v ∈ P.Ntilde, ((P.G.neighborFinset v ∩ (P.B ∪ P.C)).card : ℚ)
          ≤ ∑ _v ∈ P.Ntilde, ((k : ℚ) / 2) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hsub : P.B ∪ P.C ⊆ P.C ∪ P.L :=
              Finset.union_subset (Finset.Subset.trans P.hB_sub_L Finset.subset_union_right) Finset.subset_union_left
            have hle : ((P.G.neighborFinset v ∩ (P.B ∪ P.C)).card : ℚ) ≤ ((P.G.neighborFinset v ∩ (P.C ∪ P.L)).card : ℚ) := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hsub)
            exact le_of_lt (lt_of_le_of_lt hle (P.hA_deg_CL (P.hNtilde_sub_A hv)))
      _ = (P.Ntilde.card : ℚ) * ((k : ℚ) / 2) := by simp
  have he_Nt_BC_split : (edgeCount P.G P.Ntilde (P.B ∪ P.C) : ℚ) =
      (edgeCount P.G P.B P.Ntilde : ℚ) + (edgeCount P.G P.Ntilde P.C : ℚ) := by
    have hBC_disj : Disjoint P.B P.C := Finset.disjoint_of_subset_left P.hB_sub_L P.hCL_disj.symm
    rw [edgeCount_union_right P.G P.Ntilde P.B P.C hBC_disj, edgeCount_comm P.G P.Ntilde P.B]
    push_cast; rfl
  have hcard_ANt : ((P.A \ P.Ntilde).card : ℚ) + (P.Ntilde.card : ℚ) = (P.A.card : ℚ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card P.hNtilde_sub_A
  have hcard_L : (P.A.card : ℚ) + (P.B.card : ℚ) = (P.L.card : ℚ) := by
    have := Finset.card_union_of_disjoint P.hAB_disj; rw [P.hAB_union] at this; exact_mod_cast this.symm
  have hcard_S : (P.C.card : ℚ) + (P.Dset.card : ℚ) = (P.S.card : ℚ) := by
    have := Finset.card_union_of_disjoint P.hCD_disj; rw [P.hCD_union] at this; exact_mod_cast this.symm
  have hS_le_L_q : (P.S.card : ℚ) ≤ (P.L.card : ℚ) := by exact_mod_cast P.hS_le_L
  have hcomm_LD : (edgeCount P.G P.L P.Dset : ℚ) = (edgeCount P.G P.Dset P.L : ℚ) := by
    exact_mod_cast edgeCount_comm P.G P.L P.Dset
  have hBC_le_Nt : ((P.B.card : ℚ) + (P.C.card : ℚ)) * ((k : ℚ) / 2) ≤ (P.Ntilde.card : ℚ) * ((k : ℚ) / 4) := by
    nlinarith
  -- Doble conteo final de `e(A, S)`:
  have he_AS_low : (P.A.card : ℚ) * ((k : ℚ) / 2) + (P.Ntilde.card : ℚ) * ((k : ℚ) / 4) ≤
      (edgeCount P.G P.A P.S : ℚ) := by
    have h1 : ((P.A \ P.Ntilde).card : ℚ) * ((k : ℚ) / 2) ≤ (edgeCount P.G (P.A \ P.Ntilde) P.S : ℚ) := by
      unfold edgeCount; push_cast
      calc
        ((P.A \ P.Ntilde).card : ℚ) * ((k : ℚ) / 2) = ∑ _v ∈ P.A \ P.Ntilde, ((k : ℚ) / 2) := by simp
        _ ≤ ∑ v ∈ P.A \ P.Ntilde, ((P.G.neighborFinset v ∩ P.S).card : ℚ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvA : v ∈ P.A := (Finset.mem_sdiff.mp hv).1
            have hs_q : ((P.G.neighborFinset v ∩ P.L).card : ℚ) + ((P.G.neighborFinset v ∩ P.S).card : ℚ) =
                ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast hsplit_LS v
            have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (P.hA_sub_L hvA)
            have hlt : ((P.G.neighborFinset v ∩ P.L).card : ℚ) < (k : ℚ) / 2 := (Finset.mem_filter.mp hvA).2
            linarith
    have h2 : (P.Ntilde.card : ℚ) * (3 * (k : ℚ) / 4) ≤ (edgeCount P.G P.Ntilde P.S : ℚ) := by
      unfold edgeCount; push_cast
      calc
        (P.Ntilde.card : ℚ) * (3 * (k : ℚ) / 4) = ∑ _v ∈ P.Ntilde, (3 * (k : ℚ) / 4) := by simp
        _ ≤ ∑ v ∈ P.Ntilde, ((P.G.neighborFinset v ∩ P.S).card : ℚ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hs_q : ((P.G.neighborFinset v ∩ P.L).card : ℚ) + ((P.G.neighborFinset v ∩ P.S).card : ℚ) =
                ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast hsplit_LS v
            have hdk : (k : ℚ) ≤ ((P.G.neighborFinset v).card : ℚ) := by exact_mod_cast P.hL_deg_k (Finset.mem_filter.mp hv).1
            have hlt := P.step6_deg_L_lt_Ntilde v hv
            linarith
    have he_eq : (edgeCount P.G P.A P.S : ℚ) =
        (edgeCount P.G (P.A \ P.Ntilde) P.S : ℚ) + (edgeCount P.G P.Ntilde P.S : ℚ) := by
      have hA_eq : (P.A \ P.Ntilde) ∪ P.Ntilde = P.A := Finset.sdiff_union_of_subset P.hNtilde_sub_A
      have h := edgeCount_union_left P.G (P.A \ P.Ntilde) P.Ntilde P.S Finset.sdiff_disjoint
      rw [hA_eq] at h; exact_mod_cast h
    nlinarith
  have he_SA_high : (edgeCount P.G P.S P.A : ℚ) < (P.Dset.card : ℚ) * ((k : ℚ) / 2) + (P.C.card : ℚ) * (k : ℚ) := by
    have he_eq : (edgeCount P.G P.S P.A : ℚ) = (edgeCount P.G P.C P.A : ℚ) + (edgeCount P.G P.Dset P.A : ℚ) := by
      have h := edgeCount_union_left P.G P.C P.Dset P.A P.hCD_disj
      rw [P.hCD_union] at h; exact_mod_cast h
    have hCA : (edgeCount P.G P.C P.A : ℚ) ≤ (P.C.card : ℚ) * (k : ℚ) := by
      unfold edgeCount; push_cast
      calc
        ∑ v ∈ P.C, ((P.G.neighborFinset v ∩ P.A).card : ℚ)
            ≤ ∑ _v ∈ P.C, (k : ℚ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hle : (P.G.neighborFinset v ∩ P.A).card ≤ (P.G.neighborFinset v).card :=
                Finset.card_le_card Finset.inter_subset_left
              have hlt := P.hS_deg_lt (P.hC_sub_S hv)
              exact_mod_cast (by omega : (P.G.neighborFinset v ∩ P.A).card ≤ k)
        _ = (P.C.card : ℚ) * (k : ℚ) := by simp
    have hDA : (edgeCount P.G P.Dset P.A : ℚ) < (P.Dset.card : ℚ) * ((k : ℚ) / 2) := by
      unfold edgeCount; push_cast
      calc
        ∑ v ∈ P.Dset, ((P.G.neighborFinset v ∩ P.A).card : ℚ)
            < ∑ _v ∈ P.Dset, ((k : ℚ) / 2) := by
              refine Finset.sum_lt_sum_of_nonempty P.step4_D_nonempty fun v hv => ?_
              have hle : ((P.G.neighborFinset v ∩ P.A).card : ℚ) ≤ ((P.G.neighborFinset v ∩ P.L).card : ℚ) := by
                exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left P.hA_sub_L)
              exact lt_of_le_of_lt hle (Finset.mem_filter.mp hv).2
        _ = (P.Dset.card : ℚ) * ((k : ℚ) / 2) := by simp
    linarith
  have hcomm_AS : (edgeCount P.G P.A P.S : ℚ) = (edgeCount P.G P.S P.A : ℚ) := by
    exact_mod_cast edgeCount_comm P.G P.A P.S
  have hk_q := P.hk_q
  nlinarith

end PSState

/-! ### Teoremas principales: Piguet–Stein (2008) y Erdős Problem #580 (diámetro ≤ 5) -/

/-- **Teorema de Piguet y Stein (2008, *Electron. J. Combin.* 15, #R106):**
    Sean `n ≥ 1`, `k : ℕ`, y `G` un grafo simple en `n` vértices con al menos `n / 2` vértices de
    grado `≥ k`. Entonces `G` contiene todo árbol `T` de a lo sumo `k + 1` vértices (`≤ k` aristas)
    y diámetro `≤ 5`. -/
theorem piguet_stein_diam_le_five {n m k : ℕ} (hn : 1 ≤ n) (hmk : m ≤ k + 1)
    (G : SimpleGraph (Fin n))
    (hG : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℚ))
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (hdiam : ∀ u v : Fin m, T.dist u v ≤ 5) :
    T.IsContained G := by
  classical
  have hm_pos : 1 ≤ m := by
    obtain ⟨⟨_, hk⟩⟩ := hT.connected.nonempty; omega
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨Copy.mk ⟨fun _ => ⟨0, by omega⟩, ?_⟩ ?_⟩
    · intro x y hxy; exact absurd (Subsingleton.elim x y) hxy.ne
    · intro x y _; exact Subsingleton.elim x y
  have hm2 : 2 ≤ m := by omega
  by_contra hnot
  obtain ⟨G', hG'_deg, hG'_not, hS_indep⟩ := exists_edge_minimal_counterexample G T hG hnot
  obtain ⟨r₁, r₂, hr, hdist⟩ := tree_diam_le_five_edge hm2 T hT hdiam
  let D : Diam5Decomp T := ⟨r₁, r₂, hr, hdist⟩
  have hdeg_eq : ∀ z : Fin n, (G'.neighborFinset z).card = (G'.neighborSet z).ncard := by
    intro z
    rw [← Set.ncard_coe_finset (G'.neighborFinset z)]
    congr 1; ext x; simp
  have hL_ge' : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => k ≤ (G'.neighborFinset v).card)).card : ℚ) := by
    have hcard_eq : (Finset.univ.filter (fun v : Fin n => k ≤ (G'.neighborFinset v).card)).card =
        {v : Fin n | k ≤ (G'.neighborSet v).ncard}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext v; simp [hdeg_eq]
    rwa [hcard_eq]
  have hS_indep' : ∀ x y : Fin n, (G'.neighborFinset x).card < k → (G'.neighborFinset y).card < k → ¬ G'.Adj x y := by
    intro x y hx hy
    rw [hdeg_eq] at hx hy
    exact hS_indep x y hx hy
  have hsum : D.V₂.card + D.W₁.card + (D.V₁.card + D.W₂.card) < k := by
    have := D.card_total hT; omega
  have hsum_q : ((D.V₂.card + D.W₁.card : ℕ) : ℚ) + ((D.V₁.card + D.W₂.card : ℕ) : ℚ) < (k : ℚ) := by
    exact_mod_cast hsum
  by_cases hRQ : ((D.V₂.card + D.W₁.card : ℕ) : ℚ) < (k : ℚ) / 2
  · exact (PSState.mk hn hm2 hmk G' T hT D hRQ hL_ge' hS_indep' hG'_not).step7_contradiction
  · have hRQ_swap : ((D.swap.V₂.card + D.swap.W₁.card : ℕ) : ℚ) < (k : ℚ) / 2 := by
      rw [D.swap_V₂, D.swap_W₁]; linarith
    exact (PSState.mk hn hm2 hmk G' T hT D.swap hRQ_swap hL_ge' hS_indep' hG'_not).step7_contradiction

/-- **Corolario — Erdős Problem #580 para árboles de diámetro ≤ 5 (`OMA.R_erdos_580_R1.H1`):**
    Coincide exactamente con la hipótesis `H1` de la reducción `erdos-580.R1` de `lefttosolve.com`. -/
theorem erdos_580_diam_le_five :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → (∀ u v : Fin m, T.dist u v ≤ 5) → T.IsContained G := by
  intro n G hG m hm T hT hdiam
  have hm_pos : 1 ≤ m := by
    obtain ⟨⟨_, hk⟩⟩ := hT.connected.nonempty; omega
  have hn_pos : 1 ≤ n := by
    have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
    have h2 : (1 : ℚ) ≤ (n : ℚ) := by linarith
    exact_mod_cast h2
  let k : ℕ := (n + 1) / 2
  have hk_iff : ∀ d : ℕ, k ≤ d ↔ ((n : ℚ) / 2) ≤ (d : ℚ) := by
    intro d
    constructor
    · intro hd
      have h1 : n ≤ 2 * k := by omega
      have h2 : (n : ℚ) ≤ 2 * (d : ℚ) := by exact_mod_cast (by omega : n ≤ 2 * d)
      linarith
    · intro hd
      have h1 : n ≤ 2 * d := by
        have : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      omega
  have hmk : m ≤ k + 1 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hG' : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℚ) := by
    have heq : {v : Fin n | k ≤ (G.neighborSet v).ncard} =
        {v : Fin n | ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ)} := by
      ext v; exact hk_iff _
    rw [heq]
    exact hG
  exact piguet_stein_diam_le_five hn_pos hmk G hG' T hT hdiam

end Erdos580.Diam5
