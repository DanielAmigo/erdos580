import Erdos580.Quadratic

/-!
# Necessary conditions for a counterexample with a 13-vertex tree

Orient the bipartition to maximize first the number of leaves on the
false side, then its size. Apply peeling with all leaves of that side.
The numerical conditions below use only the two degree sums, the
Erdős–Sós bound on the internal tree, and the peeling bound.
-/

open SimpleGraph Erdos580.Quadratic
open scoped Classical
namespace Erdos580.Order13

/-- k is half the host order rounded down, r the number of leaves, b the
number of false leaves, p the size of the true side, e the number of
edges in the normalized high-degree set. -/
def Residual (k r b p e : ℕ) : Prop :=
  (k = 13 ∧ (
    (r = 3 ∧ b = 2 ∧ p = 6 ∧ 36 ≤ e ∧ e ≤ 52) ∨
    (r = 3 ∧ b = 3 ∧ p = 6 ∧ 40 ≤ e ∧ e ≤ 52) ∨
    (r = 4 ∧ b = 2 ∧ p = 6 ∧ 36 ≤ e ∧ e ≤ 45) ∨
    (r = 4 ∧ b = 3 ∧ p = 6 ∧ 40 ≤ e ∧ e ≤ 45) ∨
    (r = 4 ∧ b = 4 ∧ p = 5 ∧ e = 45) ∨
    (r = 4 ∧ b = 4 ∧ p = 6 ∧ 44 ≤ e ∧ e ≤ 45) ∨
    (r = 5 ∧ b = 3 ∧ p = 7 ∧ e = 39))) ∨
  (k = 14 ∧ (
    (r = 3 ∧ b = 2 ∧ p = 6 ∧ 45 ≤ e ∧ e ≤ 56) ∨
    (r = 3 ∧ b = 3 ∧ p = 6 ∧ 50 ≤ e ∧ e ≤ 56) ∨
    (r = 4 ∧ b = 2 ∧ p = 6 ∧ 45 ≤ e ∧ e ≤ 49))) ∨
  (k = 15 ∧ r = 3 ∧ p = 6 ∧ ((b = 2 ∧ 55 ≤ e ∧ e ≤ 60) ∨ (b = 3 ∧ e = 60)))

set_option maxHeartbeats 2000000 in
private lemma numerical {k r b p e : ℕ} (hk : 13 ≤ k) (hk' : k ≤ 15)
    (hr : 3 ≤ r) (hr' : r ≤ 5) (hb : b ≤ r) (hmajor : r ≤ 2*b)
    (htie : r = 2*b → p ≤ 13-p)
    (ha : 2*p ≤ 12+r-b) (hc : 2*(13-p) ≤ 12+b)
    (lo : k*(k-13+b+2)+(p-1)*(13-p-b-1) ≤ 2*e)
    (hi : 2*e ≤ (13-r-2)*k) : Residual k r b p e := by
  have shapes :
      (r = 3 ∧ b = 2 ∧ p = 6) ∨ (r = 3 ∧ b = 3 ∧ p = 6) ∨
      (r = 4 ∧ b = 2 ∧ p = 6) ∨ (r = 4 ∧ b = 3 ∧ p = 6) ∨
      (r = 4 ∧ b = 4 ∧ p = 5) ∨ (r = 4 ∧ b = 4 ∧ p = 6) ∨
      (r = 5 ∧ b = 3 ∧ p = 6) ∨ (r = 5 ∧ b = 3 ∧ p = 7) ∨
      (r = 5 ∧ b = 4 ∧ p = 5) ∨ (r = 5 ∧ b = 4 ∧ p = 6) ∨
      (r = 5 ∧ b = 5 ∧ p = 5) ∨ (r = 5 ∧ b = 5 ∧ p = 6) := by
    have : 2 ≤ b := by omega
    interval_cases r <;> interval_cases b <;> simp <;> omega
  have ks : k = 13 ∨ k = 14 ∨ k = 15 := by omega
  clear hk hk' hr hr' hb hmajor htie ha hc
  rcases shapes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals rcases ks with rfl|rfl|rfl <;> simp [Residual] at lo hi ⊢ <;> omega

noncomputable abbrev internal (T : SimpleGraph (Fin 13)) :=
  Finset.univ.filter (fun v => 2 ≤ T.degree v)

abbrev side (s : Fin 13 → Bool) (b : Bool) :=
  Finset.univ.filter (fun v => s v = b)

private lemma orient (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : Finset (Fin 13)) :
    ∃ s : Fin 13 → Bool, (∀ u v, T.Adj u v → s u ≠ s v) ∧
      D.card ≤ 2*(D.filter (fun x => s x = false)).card ∧
      (D.card = 2*(D.filter (fun x => s x = false)).card →
        (side s true).card ≤ (side s false).card) := by
  obtain ⟨s,hs⟩ := Infinite.tree_bipartition T hT
  have h := color_partition D s
  by_cases ht : D.card ≤ 2*(D.filter (fun x => s x = false)).card ∧
      (D.card = 2*(D.filter (fun x => s x = false)).card →
        (side s true).card ≤ (side s false).card)
  · exact ⟨s,hs,ht⟩
  refine ⟨fun x => !(s x),fun u v huv he => hs u v huv (by simpa using congrArg Bool.not he),?_⟩
  unfold side at ht ⊢
  simp only [Bool.not_eq_false', Bool.not_eq_true']
  omega

/-- A missing tree of order 13 forces one of twelve numerical cases
and a graph on k vertices avoiding its entire internal tree. -/
theorem residual_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hfree : ¬T.IsContained G) :
    ∃ (s : Fin 13 → Bool) (H : SimpleGraph (Fin (2*(n/2)))) (U : Finset (Fin (2*(n/2)))),
      (∀ u v, T.Adj u v → s u ≠ s v) ∧ U.card = n/2 ∧
      (∀ v ∈ U, (H.neighborFinset v).card = n/2) ∧
      (∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ H.Adj x y) ∧ ¬T.IsContained H ∧
      ¬(T.induce (internal T : Set _)).IsContained (H.induce (U : Set _)) ∧
      Residual (n/2) (internal T)ᶜ.card
        ((internal T)ᶜ.filter (fun x => s x = false)).card
        (side s true).card (H.induce (U : Set _)).edgeSet.ncard := by
  have hm : (13 : ℚ) ≤ (n : ℚ)/2 := by
    have hh : (26 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hg := Infinite.fc_hyp_to_numHighDegree G hG
  have hk : n/2 ≤ 15 := by
    by_contra! h
    apply hfree (erdos_580_fc_quadratic G hG (by omega) _ T hT)
    let k := n/2
    have h16 : 16 ≤ k := h
    change 8*k*13 < 4*k*(k+9)+77
    have hh : 0 ≤ (k-16)*(k-16) := Nat.zero_le _
    zify [h16] at hh ⊢
    nlinarith
  let K := internal T
  let D := Kᶜ
  have hsum : D.card + K.card = 13 := by
    simp [D]
  have hr : 3 ≤ D.card := by
    by_contra! h
    have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = D := by
      ext; simp [D,K]
    obtain ⟨p,hp,ha⟩ := Infinite.tree_two_leaves_is_path (by decide) T hT (by rw [heq];omega)
    exact hfree (Paths.erdos_580_all_paths G hg hm T hT p hp ha)
  have hr' : D.card ≤ 5 := by
    by_contra! h
    apply hfree (Infinite.erdos_580_many_leaves G hg hm T hT _)
    change 2*K.card ≤ 13-K.card+9
    omega
  obtain ⟨hl,_,⟨parent,hpar,hleaf⟩,htree⟩ := Infinite.tree_internal_core_props (by decide) T hT
  obtain ⟨s,hs,hmajor,htie⟩ := orient T hT D
  let A := side s true
  let B := side s false
  let R := D.filter (fun x => s x = false)
  change D.card ≤ 2*R.card at hmajor
  change D.card = 2*R.card → A.card ≤ B.card at htie
  have hab : A.card + B.card = 13 := by simpa [A,B,side] using color_partition Finset.univ s
  have bip : T.IsBipartiteWith (A : Set _) (B : Set _) := by
    constructor
    · rw [Set.disjoint_left]
      intro x hx hy
      exact (by decide : true ≠ false) ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    · intro u v huv
      have hh := hs u v huv
      cases hu : s u <;> cases hv : s v <;> simp [A,B,side,hu,hv] at hh ⊢
  have ha := color_part_bound T hT K rfl hl A
    (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := B) bip)
  have hb := color_part_bound T hT K rfl hl B
    (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' (s := A) (t := B) bip)
  have hbr : B \ K = R := by
    ext x; simp [B,side,R,D,and_comm]
  have har : A \ K = D.filter (fun x => s x = true) := by
    ext x; simp [A,side,D,and_comm]
  rw [hbr] at hb
  rw [har] at ha
  have hpart : (D.filter (fun x => s x = true)).card + R.card = D.card := color_partition D s
  have hsub : R ⊆ B := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  have hq := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨H0,hmk,hH0,hback⟩ := Bipartite.reduce_to_even G hg hm T
  obtain ⟨H,U,hH,hU,hi,hu⟩ := Bipartite.exists_normalized_host H0 hH0
  have hnH : ¬T.IsContained H := fun ⟨φ⟩ =>
    hfree (hback ⟨⟨⟨φ, fun hadj => hH (φ.toHom.map_adj hadj)⟩,φ.injective⟩⟩)
  have hcore := htree (show K.Nonempty from Finset.card_pos.mp (by omega))
  have upper := Bipartite.normalized_eL_upper_core hmk H U hU hu T hnH K
    (by omega) hcore parent hpar hleaf
  have lower := Bipartite.normalized_bipartite_peeling_lower hmk H U hU hu T hT hnH s hs R
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => hl x (Finset.mem_compl.mp (Finset.mem_filter.mp hx).1))
    (show 1 ≤ A.card by omega) (show 1 ≤ (B \ R).card by omega)
  change n/2 * (n/2 - 13 + R.card + 2) + (A.card-1)*((B \ R).card-1) ≤ _ at lower
  rw [show (B \ R).card = 13 - A.card - R.card by omega] at lower
  rw [show K.card = 13 - D.card by omega] at upper
  refine ⟨s,H,U,hs,hU,hu,hi,hnH,fun h => hnH ?_,?_⟩
  · exact Order25Spiders.embed_T_of_core_in_L hmk (by omega) H U hu T K parent hpar hleaf h
  · exact numerical (k := n/2) (r := D.card) (b := R.card) (p := A.card)
      (by omega) hk hr hr' (by omega) hmajor (by omega) (by omega) (by omega) lower upper

/-- For three leaves a counterexample must have three arms of length at least two. -/
theorem long_arms_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hfree : ¬T.IsContained G) (hr : (internal T)ᶜ.card = 3) :
    ∃ a b d : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ a+b+d = 12 ∧
      Nonempty (Spiders.SpiderDecomp T a b d) := by
  have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (internal T)ᶜ := by
    ext; simp [internal]
  obtain ⟨a,b,d,ha,hab,hbd,⟨D⟩⟩ := Spiders.tree_three_leaves_is_spider (by decide)
    T hT (by rw [heq,hr])
  have hsum := D.hm
  by_cases h : a = 1
  · subst a
    obtain ⟨p,i,hp,hstar⟩ := Spiders.spider_one_is_path_plus_star T hT D
    have hm : (13 : ℚ) ≤ (n : ℚ)/2 := by
      have hh : (26 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    exact (hfree (Paths.erdos_580_path_plus_star G
      (Infinite.fc_hyp_to_numHighDegree G hG) hm T hT p hp i hstar)).elim
  exact ⟨a,b,d,by omega,hab,hbd,by omega,⟨D⟩⟩

/-- Sufficient host order as a function of the number of leaves. -/
theorem erdos_580_fc_order13 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (h : 19 ≤ n/2 + (internal T)ᶜ.card ∨ (internal T)ᶜ.card ≤ 2) :
    T.IsContained G := by
  by_contra hf
  obtain ⟨_,_,_,_,_,_,_,_,_,hr⟩ := residual_of_missing G hG hn T hT hf
  rcases hr with ⟨hk,hr⟩ | ⟨hk,hr⟩ | ⟨hk,hr,_⟩
  · rcases hr with ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ <;> omega
  · rcases hr with ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨hr,_⟩ <;> omega
  · omega

/-- All tree orders up to 13 for hosts of order at least 32. -/
theorem erdos_580_fc_tree_le_13 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 32 ≤ n) (hm : m ≤ 13)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : T.IsContained G := by
  by_cases h : m ≤ 12
  · exact erdos_580_fc_tree_le_12 G hG (by omega) h T hT
  have he : m = 13 := by omega
  subst m
  exact erdos_580_fc_order13 G hG (by omega) T hT (by omega)

end Erdos580.Order13
