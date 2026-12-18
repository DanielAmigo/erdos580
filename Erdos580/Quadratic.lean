import Erdos580.Order26Spiders
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
A size bound independent of the number of internal vertices.
Write k = floor(n/2). For m ≥ 7 the sufficient inequality is
  8 k m < 4 k (k+9) + (m-2)(m-6).
Removing two same-color leaves leaves parts p and q. If the original
tree has r leaves, then |p-q| ≤ r-1. Thus the loss in their product
relative to r=3 is at most (r-3)(r+1)/4, absorbed by k(r-3).
-/
open SimpleGraph
open scoped Classical
namespace Erdos580.Quadratic

private lemma arithmetic {k m f r p q : ℕ} (hm : m ≤ k) (hf : 7 ≤ f)
    (hr : 3 ≤ r) (hs : f + r = m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hsum : p + q + 2 = m) (hd : q + 1 ≤ p + r) (hd' : p + 1 ≤ q + r)
    (h : 8*k*m < 4*k*(k+9) + (m-2)*(m-6) ∨ (k = 13 ∧ m = 12 ∧ 4 ≤ r)) :
    (f-2)*k < k*(k-m+2+2) + (p-1)*(q-1) := by
  have loss : 8*k*m + (r-3)*(r+1) < 4*k*(k+9) + (m-2)*(m-6) + (r-3)*(4*k) := by
    rcases h with h | ⟨rfl,rfl,hr4⟩
    · have hle : (r-3)*(r+1) ≤ (r-3)*(4*k) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (by omega : r = 4 ∨ r = 5) with rfl | rfl <;> decide

  have hpq : 1 ≤ r := by omega
  have hm6 : 6 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hf2 : 2 ≤ f := by omega
  zify [hr, hpq, hm6, hm2, hf2, hm, hp, hq] at loss hs hsum hd hd' ⊢
  have diff := mul_nonneg (show (0:ℤ) ≤ r-1+p-q by omega) (show (0:ℤ) ≤ r-1+q-p by omega)
  nlinarith only [loss,diff,congrArg (fun x : ℤ => x * k) hs,
    congrArg (fun x : ℤ => (x-4)^2) hsum]

lemma color_partition {m : ℕ} (S : Finset (Fin m)) (b : Fin m → Bool) :
    (S.filter (fun x => b x = true)).card + (S.filter (fun x => b x = false)).card = S.card := by
  have hd : Disjoint (S.filter (fun x => b x = true)) (S.filter (fun x => b x = false)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (by decide : true ≠ false) ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  cases h : b x <;> simp [h]

lemma color_part_bound {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (K : Finset (Fin m)) (hK : K = Finset.univ.filter (fun v => 2 ≤ T.degree v))
    (hl : ∀ x ∉ K, T.degree x = 1) (S : Finset (Fin m))
    (hs : ∑ x ∈ S, T.degree x = T.edgeFinset.card) :
    2*S.card+1 ≤ m + (S \ K).card := by
  have hb : ∑ x ∈ S, 2 ≤ ∑ x ∈ S, (T.degree x + if x ∈ K then 0 else 1) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases h : x ∈ K
    · have h2 := (Finset.mem_filter.mp (hK ▸ h : x ∈ Finset.univ.filter (fun v => 2 ≤ T.degree v))).2
      simp [h, h2]
    · simp [h, hl x h]
  rw [Finset.sum_add_distrib, hs] at hb
  have he : (∑ x ∈ S, if x ∈ K then 0 else 1 : ℕ) = (S \ K).card := by
    have hs' (x : Fin m) : (if x ∈ K then 0 else 1 : ℕ) = if x ∉ K then 1 else 0 := by
      by_cases hx : x ∈ K <;> simp [hx]
    simp_rw [hs']
    rw [← Finset.sum_filter]
    have heq : S.filter (fun x => x ∉ K) = S \ K := by ext; simp
    rw [heq]; simp
  rw [he, Finset.sum_const, smul_eq_mul] at hb
  have ht := hT.card_edgeFinset
  rw [Fintype.card_fin] at ht
  omega

/-- A sufficient size condition for every tree on m vertices. -/
private theorem size_or_thirteen {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ)) (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hsize : 8*(n/2)*m < 4*(n/2)*(n/2+9) + (m-2)*(m-6) ∨ (n/2 = 13 ∧ m = 12)) :
    T.IsContained G := by
  have hmk : m ≤ n / 2 := by
    have hh : ((2*m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
    have : 2*m ≤ n := by exact_mod_cast hh
    omega
  set K := Finset.univ.filter (fun v => 2 ≤ T.degree v)
  by_cases hf : K.card ≤ 6
  · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT hf
  have hk := Finset.card_le_univ K
  rw [Fintype.card_fin] at hk
  let L := Kᶜ
  have hsum : K.card + L.card = m := by
    have := Finset.card_compl_add_card K
    rw [Fintype.card_fin] at this
    unfold L; omega
  by_cases hr : L.card ≤ 2
  · have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = L := by
      ext; simp [L,K]
    obtain ⟨p,hp,ha⟩ := Infinite.tree_two_leaves_is_path (by omega) T hT (by rw [heq]; exact hr)
    exact Paths.erdos_580_all_paths G hG hm T hT p hp ha
  obtain ⟨hl,_,⟨parent,hpar,hleaf⟩,htree⟩ := Infinite.tree_internal_core_props (by omega) T hT
  obtain ⟨b,hb⟩ := Infinite.tree_bipartition T hT
  have hex : ∃ s : Fin m → Bool, (∀ u v, T.Adj u v → s u ≠ s v) ∧
      2 ≤ (L.filter (fun x => s x = false)).card := by
    have h := color_partition L b
    by_cases h2 : 2 ≤ (L.filter (fun x => b x = false)).card
    · exact ⟨b,hb,h2⟩
    refine ⟨fun x => !(b x), fun u v huv he => hb u v huv (by simpa using congrArg Bool.not he), ?_⟩
    simp only [Bool.not_eq_false']; omega
  obtain ⟨s,hs,h2⟩ := hex
  obtain ⟨R,hR,hR2⟩ := Finset.exists_subset_card_eq h2
  let A := Finset.univ.filter (fun x => s x = true)
  let B := Finset.univ.filter (fun x => s x = false)
  have hsub : R ⊆ B := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (hR hx)).2⟩
  have hrL : R ⊆ L := fun x hx => (Finset.mem_filter.mp (hR hx)).1
  have bip : T.IsBipartiteWith (A : Set _) (B : Set _) := by
    constructor
    · rw [Set.disjoint_left]
      intro x hx hy
      exact (by decide : true ≠ false) ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    · intro u v huv
      have hh := hs u v huv
      cases hu : s u <;> cases hv : s v <;> simp [A,B,hu,hv] at hh ⊢
  have ha := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (s := A) (t := B) bip
  have hb' := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' (s := A) (t := B) bip
  have ha' := color_part_bound T hT K rfl hl A ha
  have hb'' := color_part_bound T hT K rfl hl B hb'
  have hab : A.card + B.card = m := by simpa [A,B] using color_partition Finset.univ s
  have hq := Finset.card_sdiff_add_card_eq_card hsub
  have hbl : (B \ K).card ≤ L.card := Finset.card_le_card fun x hx =>
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hal : (A \ K).card ≤ (L \ R).card := by
    apply Finset.card_le_card
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,fun hxR => ?_⟩
    exact Set.disjoint_left.mp bip.disjoint (Finset.mem_sdiff.mp hx).1 (hsub hxR)
  rw [Finset.card_sdiff_of_subset hrL] at hal
  -- A nontrivial internal tree has an edge and hence an internal vertex on each side.
  have hcore : (T.induce (K : Set (Fin m))).IsTree := htree (show K.Nonempty from Finset.card_pos.mp (by omega))
  have hpos : 0 < (T.induce (K : Set (Fin m))).edgeFinset.card := by
    have hh := hcore.card_edgeFinset
    rw [show Fintype.card (K : Set (Fin m)) = K.card from Fintype.card_coe K] at hh
    omega
  have hboth : 1 ≤ A.card ∧ 1 ≤ (B \ R).card := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u.val v.val := SimpleGraph.mem_edgeFinset.mp he
      have hn (w : ↥(K : Set (Fin m))) : w.val ∉ R :=
        fun h => Finset.mem_compl.mp (hrL h) w.property
      rcases bip.mem_of_adj huv with ⟨hu,hv⟩|⟨hu,hv⟩
      · exact ⟨Finset.card_pos.mpr ⟨_,hu⟩, Finset.card_pos.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hv,hn v⟩⟩⟩
      · exact ⟨Finset.card_pos.mpr ⟨_,hv⟩, Finset.card_pos.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hu,hn u⟩⟩⟩
  have hpq : A.card + (B \ R).card + 2 = m := by omega
  have hd : (B \ R).card + 1 ≤ A.card + L.card := by omega
  have hd' : A.card + 1 ≤ (B \ R).card + L.card := by omega
  have hside : ∀ x ∈ R, s x = false := fun x hx => (Finset.mem_filter.mp (hR hx)).2
  have hdeg : ∀ x ∈ R, T.degree x = 1 := fun x hx => hl x (Finset.mem_compl.mp (hrL hx))
  by_cases hok : 8*(n/2)*m < 4*(n/2)*(n/2+9) + (m-2)*(m-6) ∨
      (n/2 = 13 ∧ m = 12 ∧ 4 ≤ L.card)
  · refine Infinite.erdos_580_bipartite_leaf_bound G hG hm T hT K (by omega) hcore parent hpar hleaf s hs R
      hside hdeg hboth.1 hboth.2 ?_
    rw [hR2]
    exact arithmetic hmk (by omega) (by omega) hsum hboth.1 hboth.2 hpq hd hd' hok
  -- In the additional case k=13, m=12, only three-leaf trees remain.
  obtain ⟨hk13,hm12⟩ := hsize.resolve_left (fun h => hok (Or.inl h))
  have hr3 : L.card = 3 := by omega
  have hthree : (Finset.univ.filter (fun v => T.degree v ≤ 1)).card = 3 := by
    have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = L := by ext; simp [L,K]
    rwa [heq]
  obtain ⟨a,b,d,ha,hab,hbd,⟨D⟩⟩ := Spiders.tree_three_leaves_is_spider (by omega) T hT hthree
  have h11 : a + b + d = 11 := by have := D.hm; omega
  by_cases h1 : a = 1
  · subst a
    obtain ⟨p,i,hp,hstar⟩ := Spiders.spider_one_is_path_plus_star T hT D
    exact Paths.erdos_580_path_plus_star G hG hm T hT p hp i hstar
  obtain ⟨H0,_,hH0,hback⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H,U,hH,hU,hi,hu⟩ := Bipartite.exists_normalized_host H0 hH0
  apply hback
  by_contra hn
  have hfree : ¬T.IsContained H := fun ⟨φ⟩ =>
    hn ⟨⟨⟨φ, fun hadj => hH (φ.toHom.map_adj hadj)⟩,φ.injective⟩⟩
  have upper := Bipartite.normalized_eL_upper_core hmk H U hU hu T hfree K
    (by omega) hcore parent hpar hleaf
  have lower := Bipartite.normalized_bipartite_peeling_lower hmk H U hU hu T hT hfree s hs R
    hside hdeg hboth.1 hboth.2
  have prod : 13 ≤ (A.card - 1) * ((B \ R).card - 1) := by
    rcases (by omega : A.card = 5 ∨ A.card = 6) with h | h
    · rw [h, show (B \ R).card = 5 by omega]; decide
    · rw [h, show (B \ R).card = 4 by omega]; decide
  have low : 78 ≤ 2*(H.induce (U : Set _)).edgeSet.ncard := by
    apply le_trans _ lower
    change 78 ≤ n/2 * (n/2 - m + R.card + 2) + (A.card-1)*((B \ R).card-1)
    have h65 : n/2 * (n/2 - m + R.card + 2) = 65 := by rw [hk13,hR2,hm12]
    omega
  have high : 2*(H.induce (U : Set _)).edgeSet.ncard ≤ 91 := by
    apply le_trans upper
    rw [show K.card = 9 by omega,hk13]
  exact hfree (spider_thirteen hk13 (by omega) hab hbd h11 hmk H U hU hi hu T hT D low high)

/-- A sufficient size condition for every tree on m vertices. -/
theorem erdos_580_quadratic {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ)) (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hsize : 8*(n/2)*m < 4*(n/2)*(n/2+9) + (m-2)*(m-6)) :
    T.IsContained G := size_or_thirteen G hG hm T hT (Or.inl hsize)

/-- The vertex form of #580 for all host sizes when the tree has at most 11 vertices. -/
theorem erdos_580_fc_tree_le_11 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (hm : 2*m ≤ n) (hm11 : m ≤ 11) (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    T.IsContained G := by
  by_cases hn : n ≤ 25
  · exact Order25.erdos_580_fc_le_25 n hn G hG m hm T hT
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have hh : ((2*m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at hh; linarith
  apply erdos_580_quadratic G (Infinite.fc_hyp_to_numHighDegree G hG) hmq T hT
  let k := n/2
  have hk : 13 ≤ k := by omega
  change 8*k*m < 4*k*(k+9)+(m-2)*(m-6)
  by_cases h : m = 11
  · subst m
    nlinarith [Nat.mul_le_mul_left k hk]
  · have hm10 : m ≤ 10 := by omega
    nlinarith [Nat.mul_le_mul_left k hk, Nat.mul_le_mul_left k hm10,
      Nat.zero_le ((m-2)*(m-6))]

/-- All trees of order at most 12 in every admissible host. -/
theorem erdos_580_fc_tree_le_12 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (hm : 2*m ≤ n) (hm12 : m ≤ 12)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : T.IsContained G := by
  by_cases hm11 : m ≤ 11
  · exact erdos_580_fc_tree_le_11 G hG hm hm11 T hT
  by_cases hs : n ≤ 25
  · exact Order25.erdos_580_fc_le_25 n hs G hG m hm T hT
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have hh : ((2*m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at hh; linarith
  apply size_or_thirteen G (Infinite.fc_hyp_to_numHighDegree G hG) hmq T hT
  by_cases hk13 : n/2 = 13
  · exact Or.inr ⟨hk13,by omega⟩
  left
  let k := n/2
  have hk : 14 ≤ k := by omega
  rw [show m = 12 by omega]
  change 8*k*12 < 4*k*(k+9)+60
  have hh : 0 ≤ (k-14)*(k-14) := Nat.zero_le _
  zify [hk] at hh ⊢
  nlinarith

/-- Integer formulation. The size inequality is sufficient for arbitrary m. -/
theorem erdos_580_fc_quadratic {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card)
    (hm : 2*m ≤ n)
    (hsize : 8*(n/2)*m < 4*(n/2)*(n/2+9) + (m-2)*(m-6))
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : T.IsContained G := by
  apply erdos_580_quadratic G (Infinite.fc_hyp_to_numHighDegree G hG) _ T hT hsize
  have hh : ((2*m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
  push_cast at hh; linarith

end Erdos580.Quadratic

