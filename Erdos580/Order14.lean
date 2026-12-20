import Erdos580.Order27

open SimpleGraph Erdos580.Quadratic Erdos580.HighCycle
open scoped Classical
namespace Erdos580.Order14

def Residual (k r b p e : ℕ) : Prop :=
  (k = 14 ∧ (
    (r = 3 ∧ b = 2 ∧ p = 7 ∧ 40 ≤ e ∧ e ≤ 63) ∨
    (r = 3 ∧ b = 3 ∧ p = 6 ∧ 45 ≤ e ∧ e ≤ 63) ∨
    (r = 4 ∧ b = 2 ∧ p = 7 ∧ 40 ≤ e ∧ e ≤ 56) ∨
    (r = 4 ∧ b = 3 ∧ p = 6 ∧ 45 ≤ e ∧ e ≤ 56) ∨
    (r = 4 ∧ b = 3 ∧ p = 7 ∧ 44 ≤ e ∧ e ≤ 56) ∨
    (r = 4 ∧ b = 4 ∧ p = 6 ∧ 50 ≤ e ∧ e ≤ 56) ∨
    (r = 5 ∧ b = 3 ∧ p = 6 ∧ 45 ≤ e ∧ e ≤ 49) ∨
    (r = 5 ∧ b = 3 ∧ p = 7 ∧ 44 ≤ e ∧ e ≤ 49) ∨
    (r = 5 ∧ b = 4 ∧ p = 7 ∧ 48 ≤ e ∧ e ≤ 49))) ∨
  (k = 15 ∧ (
    (r = 3 ∧ b = 2 ∧ p = 7 ∧ 50 ≤ e ∧ e ≤ 67) ∨
    (r = 3 ∧ b = 3 ∧ p = 6 ∧ 55 ≤ e ∧ e ≤ 67) ∨
    (r = 4 ∧ b = 2 ∧ p = 7 ∧ 50 ≤ e ∧ e ≤ 60) ∨
    (r = 4 ∧ b = 3 ∧ p = 6 ∧ 55 ≤ e ∧ e ≤ 60) ∨
    (r = 4 ∧ b = 3 ∧ p = 7 ∧ 54 ≤ e ∧ e ≤ 60) ∨
    (r = 4 ∧ b = 4 ∧ p = 6 ∧ 60 ≤ e ∧ e ≤ 60))) ∨
  (k = 16 ∧ (
    (r = 3 ∧ b = 2 ∧ p = 7 ∧ 60 ≤ e ∧ e ≤ 72) ∨
    (r = 3 ∧ b = 3 ∧ p = 6 ∧ 66 ≤ e ∧ e ≤ 72) ∨
    (r = 4 ∧ b = 2 ∧ p = 7 ∧ 60 ≤ e ∧ e ≤ 64))) ∨
  (k = 17 ∧ (
    (r = 3 ∧ b = 2 ∧ p = 7 ∧ 72 ≤ e ∧ e ≤ 76)))

set_option maxHeartbeats 2000000 in
private lemma numerical {k r b p e : ℕ} (hk : 14 ≤ k) (hk' : k ≤ 17)
    (hr : 3 ≤ r) (hr' : r ≤ 6) (hb : b ≤ r) (hmajor : r ≤ 2*b)
    (htie : r = 2*b → p ≤ 14-p)
    (ha : 2*p ≤ 13+r-b) (hc : 2*(14-p) ≤ 13+b)
    (lo : k*(k-14+b+2)+(p-1)*(14-p-b-1) ≤ 2*e)
    (hi : 2*e ≤ (14-r-2)*k) : Residual k r b p e := by
  have shapes :
      (r = 3 ∧ b = 2 ∧ p = 7) ∨
      (r = 3 ∧ b = 3 ∧ p = 6) ∨
      (r = 4 ∧ b = 2 ∧ p = 7) ∨
      (r = 4 ∧ b = 3 ∧ p = 6) ∨
      (r = 4 ∧ b = 3 ∧ p = 7) ∨
      (r = 4 ∧ b = 4 ∧ p = 6) ∨
      (r = 5 ∧ b = 3 ∧ p = 6) ∨
      (r = 5 ∧ b = 3 ∧ p = 7) ∨
      (r = 5 ∧ b = 4 ∧ p = 6) ∨
      (r = 5 ∧ b = 4 ∧ p = 7) ∨
      (r = 5 ∧ b = 5 ∧ p = 5) ∨
      (r = 5 ∧ b = 5 ∧ p = 6) ∨
      (r = 6 ∧ b = 3 ∧ p = 6) ∨
      (r = 6 ∧ b = 3 ∧ p = 7) ∨
      (r = 6 ∧ b = 4 ∧ p = 6) ∨
      (r = 6 ∧ b = 4 ∧ p = 7) ∨
      (r = 6 ∧ b = 5 ∧ p = 5) ∨
      (r = 6 ∧ b = 5 ∧ p = 6) ∨
      (r = 6 ∧ b = 5 ∧ p = 7) ∨
      (r = 6 ∧ b = 6 ∧ p = 5) ∨
      (r = 6 ∧ b = 6 ∧ p = 6) := by
    have : 2 ≤ b := by omega
    interval_cases r <;> interval_cases b <;> simp <;> omega
  have ks : k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by omega
  clear hk hk' hr hr' hb hmajor htie ha hc
  rcases shapes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals rcases ks with rfl|rfl|rfl|rfl <;> simp [Residual] at lo hi ⊢ <;> omega

noncomputable abbrev internal (T : SimpleGraph (Fin 14)) :=
  Finset.univ.filter (fun v => 2 ≤ T.degree v)

abbrev side (s : Fin 14 → Bool) (b : Bool) :=
  Finset.univ.filter (fun v => s v = b)

private lemma orient (T : SimpleGraph (Fin 14)) (hT : T.IsTree) (D : Finset (Fin 14)) :
    ∃ s : Fin 14 → Bool, (∀ u v, T.Adj u v → s u ≠ s v) ∧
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

/-- A missing tree of order 14 forces one of nineteen numerical cases
and a graph on k vertices avoiding its entire internal tree. -/
theorem residual_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hfree : ¬T.IsContained G) :
    ∃ (s : Fin 14 → Bool) (H : SimpleGraph (Fin (2*(n/2)))) (U : Finset (Fin (2*(n/2)))),
      (∀ u v, T.Adj u v → s u ≠ s v) ∧ U.card = n/2 ∧
      (∀ v ∈ U, (H.neighborFinset v).card = n/2) ∧
      (∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ H.Adj x y) ∧ ¬T.IsContained H ∧
      ¬(T.induce (internal T : Set _)).IsContained (H.induce (U : Set _)) ∧
      Residual (n/2) (internal T)ᶜ.card
        ((internal T)ᶜ.filter (fun x => s x = false)).card
        (side s true).card (H.induce (U : Set _)).edgeSet.ncard := by
  have hm : (14 : ℚ) ≤ (n : ℚ)/2 := by
    have hh : (28 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hg := Infinite.fc_hyp_to_numHighDegree G hG
  have hk : n/2 ≤ 17 := by
    by_contra! h
    apply hfree (erdos_580_fc_quadratic G hG (by omega) _ T hT)
    let k := n/2
    have h18 : 18 ≤ k := h
    change 8*k*14 < 4*k*(k+9)+96
    have hh : 0 ≤ (k-18)*(k-18) := Nat.zero_le _
    zify [h18] at hh ⊢
    nlinarith
  let K := internal T
  let D := Kᶜ
  have hsum : D.card + K.card = 14 := by
    simp [D]
  have hr : 3 ≤ D.card := by
    by_contra! h
    have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = D := by
      ext; simp [D,K]
    obtain ⟨p,hp,ha⟩ := Infinite.tree_two_leaves_is_path (by decide) T hT (by rw [heq];omega)
    exact hfree (Paths.erdos_580_all_paths G hg hm T hT p hp ha)
  have hr' : D.card ≤ 6 := by
    by_contra! h
    apply hfree (Infinite.erdos_580_many_leaves G hg hm T hT _)
    change 2*K.card ≤ 14-K.card+9
    omega
  obtain ⟨hl,_,⟨parent,hpar,hleaf⟩,htree⟩ := Infinite.tree_internal_core_props (by decide) T hT
  obtain ⟨s,hs,hmajor,htie⟩ := orient T hT D
  let A := side s true
  let B := side s false
  let R := D.filter (fun x => s x = false)
  change D.card ≤ 2*R.card at hmajor
  change D.card = 2*R.card → A.card ≤ B.card at htie
  have hab : A.card + B.card = 14 := by simpa [A,B,side] using color_partition Finset.univ s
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
  change n/2 * (n/2 - 14 + R.card + 2) + (A.card-1)*((B \ R).card-1) ≤ _ at lower
  rw [show (B \ R).card = 14 - A.card - R.card by omega] at lower
  rw [show K.card = 14 - D.card by omega] at upper
  refine ⟨s,H,U,hs,hU,hu,hi,hnH,fun h => hnH ?_,?_⟩
  · exact Order25Spiders.embed_T_of_core_in_L hmk (by omega) H U hu T K parent hpar hleaf h
  · exact numerical (k := n/2) (r := D.card) (b := R.card) (p := A.card)
      (by omega) hk hr hr' (by omega) hmajor (by omega) (by omega) (by omega) lower upper

/-- For three leaves a counterexample must have three arms of length at least two. -/
theorem long_arms_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hfree : ¬T.IsContained G) (hr : (internal T)ᶜ.card = 3) :
    ∃ a b d : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ a+b+d = 13 ∧
      Nonempty (Spiders.SpiderDecomp T a b d) := by
  have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (internal T)ᶜ := by
    ext; simp [internal]
  obtain ⟨a,b,d,ha,hab,hbd,⟨D⟩⟩ := Spiders.tree_three_leaves_is_spider (by decide)
    T hT (by rw [heq,hr])
  have hsum := D.hm
  by_cases h : a = 1
  · subst a
    obtain ⟨p,i,hp,hstar⟩ := Spiders.spider_one_is_path_plus_star T hT D
    have hm : (14 : ℚ) ≤ (n : ℚ)/2 := by
      have hh : (28 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    exact (hfree (Paths.erdos_580_path_plus_star G
      (Infinite.fc_hyp_to_numHighDegree G hG) hm T hT p hp i hstar)).elim
  exact ⟨a,b,d,by omega,hab,hbd,by omega,⟨D⟩⟩


private lemma rank_limit {k p q e a : ℕ} (h : Residual k 3 q p e)
    (ha : 2 ≤ a) (ha' : a ≤ 4) (he : 2*e ≤ k*(badRanks k a (10-a)).card) :
    k = 14 ∧ a = 4 ∧ 40 ≤ e ∧ e ≤ 42 := by
  have hk : 14 ≤ k ∧ k ≤ 17 := by unfold Residual at h; omega
  have hb : (badRanks k a (10-a)).card ≤ (if a = 4 then 6 else 5) := by
    obtain ⟨hl,hu⟩ := hk
    interval_cases k <;> interval_cases a <;> decide +kernel
  have := he.trans (Nat.mul_le_mul_left k hb)
  unfold Residual at h
  split at this <;> omega

/-- Only one shape and three edge counts survive the one-chord test. -/
theorem three_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hf : ¬T.IsContained G) (hr : (internal T)ᶜ.card = 3) :
    n/2 = 14 ∧ Nonempty (Spiders.SpiderDecomp T 4 4 5) ∧
    ∃ (H : SimpleGraph (Fin (2*(n/2)))) (U : Finset (Fin (2*(n/2)))),
      U.card = n/2 ∧ (∀ v ∈ U, (H.neighborFinset v).card = n/2) ∧
      (∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ H.Adj x y) ∧ ¬T.IsContained H ∧
      40 ≤ (H.induce (U : Set _)).edgeSet.ncard ∧
      (H.induce (U : Set _)).edgeSet.ncard ≤ 42 ∧
      ∀ v ∈ U, (H.neighborFinset v ∩ U).card ≤ 6 := by
  obtain ⟨a,b,d,ha,hab,hbd,hs,⟨D⟩⟩ := long_arms_of_missing G hG hn T hT hf hr
  obtain ⟨s,H,U,_,hU,hu,hi,hfree,_,res⟩ := residual_of_missing G hG hn T hT hf
  rw [hr] at res
  have bound : ∀ v ∈ U, (H.neighborFinset v ∩ U).card ≤ (badRanks (n/2) a (10-a)).card := by
    intro v hv
    by_contra! h
    apply hfree
    apply spider_of_rank H U hU hu T hT D (by omega) ha (by omega) (by omega) v hv
    rwa [show b+d-3 = 10-a by omega]
  have sum : Kopylov.inducedDoubleEdges H U ≤ ∑ _v ∈ U, (badRanks (n/2) a (10-a)).card :=
    Finset.sum_le_sum bound
  have hh : Kopylov.inducedDoubleEdges H U = 2*(H.induce (U : Set _)).edgeSet.ncard :=
    Bipartite.sum_internal_deg_eq_twice_edges H U
  rw [hh,Finset.sum_const,smul_eq_mul,hU] at sum
  obtain ⟨hk,rfl,hl,hh'⟩ := rank_limit res ha (by omega) sum
  have hb : b = 4 := by omega
  have hd : d = 5 := by omega
  subst b d
  refine ⟨hk,⟨D⟩,H,U,hU,hu,hi,hfree,hl,hh',fun v hv => (bound v hv).trans ?_⟩
  rw [hk]
  decide +kernel

/-- Full vertex statement through order 14 for hosts of order at least 34. -/
theorem erdos_580_fc_tree_le_14 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 34 ≤ n) (hm : m ≤ 14) (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    T.IsContained G := by
  by_cases h : m ≤ 13
  · exact Order27.erdos_580_fc_tree_le_13 G hG h (by omega) T hT
  have : m = 14 := by omega
  subst m
  by_contra hf
  obtain ⟨_,_,_,_,_,_,_,_,_,res⟩ := residual_of_missing G hG (by omega) T hT hf
  have hr : (internal T)ᶜ.card = 3 := by unfold Residual at res; omega
  have hk := (three_of_missing G hG (by omega) T hT hf hr).1
  omega

end Erdos580.Order14
