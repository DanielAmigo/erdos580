import Erdos580.Order26Bicore
import Erdos580.Order28Class

open SimpleGraph Erdos580.Bipartite Erdos580.Order13 Erdos580.Order28
open scoped Classical
namespace Erdos580.Order26

/-- Apply rectangular peeling only to vertices with enough neighbors to
restore the leaves. Charge each omitted vertex at most p-1 edges. -/
lemma eligible_bound (H : SimpleGraph Host) (U : Finset Host) (hu : U.card = 13)
    {p a b : ℕ} (ha : a ≤ 13) (hn : ¬HasBicore H U (eligible H U p) a b) :
    let d := (eligible H U p).card
    d < b ∨ cutEdges H U Uᶜ + a*b ≤ b*13 + a*d + (p-1)*(13-d) := by
  let E := eligible H U p
  by_cases hb : E.card < b
  · exact Or.inl hb
  right
  have hp := rectangular_peeling H U E a b (by omega) (by omega) hn
  rw [hu,cutEdges_symm] at hp
  have sub : E ⊆ Uᶜ := Finset.filter_subset _ _
  have hs : Uᶜ.card = 13 := by
    have := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at this
    omega
  have small : cutEdges H (Uᶜ \ E) U ≤ ∑ _v ∈ Uᶜ \ E, (p-1) := by
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hv
    have : ¬p ≤ (H.neighborFinset v ∩ U).card :=
      fun hdeg => h' (Finset.mem_filter.mpr ⟨h,hdeg⟩)
    omega
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub,hs,mul_comm _ (p-1)] at small
  have sum : cutEdges H (Uᶜ \ E) U + cutEdges H E U = cutEdges H Uᶜ U :=
    Finset.sum_sdiff sub
  rw [cutEdges_symm H U Uᶜ]
  change cutEdges H Uᶜ U + a*b ≤ b*13 + a*E.card + (p-1)*(13-E.card)
  omega

/-- Each column contributes at most five edges, one extra at degree six,
and at most seven more at degree seven or above. -/
lemma degree_layers (H : SimpleGraph Host) (U : Finset Host) (hu : U.card = 13) :
    cutEdges H U Uᶜ ≤ 65 + (eligible H U 6).card + 7*(eligible H U 7).card := by
  let d (v : Host) := (H.neighborFinset v ∩ U).card
  have h : cutEdges H Uᶜ U ≤ ∑ v ∈ Uᶜ,
      (5 + (if 6 ≤ d v then 1 else 0) + (if 7 ≤ d v then 7 else 0)) := by
    apply Finset.sum_le_sum
    intro v _
    have hi : d v ≤ 13 := (Finset.card_le_card Finset.inter_subset_right).trans hu.le
    change d v ≤ _
    split_ifs <;> omega
  have hs : Uᶜ.card = 13 := by
    have := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at this
    omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,hs,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ 7] at h
  rw [cutEdges_symm]
  exact h

theorem five_impossible (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 13)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hr : (internal T)ᶜ.card = 5)
    (hb : ((internal T)ᶜ.filter (fun v => s v = false)).card = 3)
    (hp : (side s true).card = 7)
    (he : (H.induce (U : Set _)).edgeSet.ncard = 39) : False := by
  have hcut := normalized_handshake H U hU hu
  have hcol := Quadratic.color_partition (internal T)ᶜ s
  have hab : (side s true).card + (side s false).card = 13 := by
    simpa [side] using Quadratic.color_partition Finset.univ s
  have ht := part_size T s true
  have hft := part_size T s false
  have ha : (part T s true).card = 4+1 := by omega
  have hc : (part T s false).card = 2+1 := by omega
  have h7 := eligible_bound H U hU (by decide : 4 ≤ 13)
    (no_core H U hu T hT hf s hs hp ha hc)
  let t (v : Fin 13) := !s v
  have ht' : ∀ u v, T.Adj u v → t u ≠ t v := by
    intro u v huv
    simpa [t] using hs u v huv
  have hp' : (side t true).card = 6 := by
    have hh : side t true = side s false := by ext; simp [side,t]
    rw [hh]; omega
  have ha' : (part T t true).card = 2+1 := by simpa [part,t] using hc
  have hc' : (part T t false).card = 4+1 := by simpa [part,t] using ha
  have h6 := eligible_bound H U hU (by decide : 2 ≤ 13)
    (no_core H U hu T hT hf t ht' hp' ha' hc')
  have upper (k : ℕ) : (eligible H U k).card ≤ 13 := by
    have h := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at h
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
  have := upper 6
  have := upper 7
  have := degree_layers H U hU
  omega

/-- Every admissible host contains every tree of order 13 with at least five leaves. -/
theorem erdos_580_fc_five_leaves {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : 5 ≤ (Finset.univ.filter (fun v => T.degree v ≤ 1)).card) :
    T.IsContained G := by
  by_cases h28 : 28 ≤ n
  · exact Order28.erdos_580_fc_tree_le_13 G hG h28 (by decide) T hT
  have hk : n/2 = 13 := by omega
  have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (internal T)ᶜ := by
    ext; simp [internal]
  rw [heq] at hr
  by_contra hf
  have hh := residual_of_missing G hG hn T hT hf
  rw [hk] at hh
  obtain ⟨s,H,U,hs,hU,hu,_,hfree,_,h⟩ := hh
  unfold Residual at h
  exact five_impossible H U hU hu T hT hfree s hs (by omega) (by omega) (by omega) (by omega)

end Erdos580.Order26
