import Erdos580.Order26Extra
import Erdos580.Order26Data
import Erdos580.Order26Four
import Erdos580.Order26Path

open SimpleGraph Erdos580.Bipartite Erdos580.Order13 Erdos580.Order28
open Erdos580.Order28Cover
open scoped Classical
namespace Erdos580.Order26

/-- All eight non-path patterns occur already at 39 edges on 13 vertices. -/
theorem all_patterns_13 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 13) (he : 39 ≤ G.edgeSet.ncard)
    (t : Pattern) (ht : t ∈ corePatterns) : t.graph.IsContained G := by
  have hp := path_nine_of_39 G hv he
  simp [corePatterns] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_S125
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_S134
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_S116
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_S233
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_S1124
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_D1
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_D2
  · exact Order26Cover.embed G hv he hp _ Order26Cover.cert_S1223

/-- With no column of size ten, the eligible-column bound rules out 37 and 38. -/
lemma low_columns (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 13)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (hn : ¬HasBicore H U (eligible H U 6) 3 4)
    (hl : ∀ y ∈ Uᶜ, (H.neighborFinset y ∩ U).card ≤ 9) :
    39 ≤ (H.induce (U : Set _)).edgeSet.ncard := by
  let d (y : Host) := (H.neighborFinset y ∩ U).card
  have hs : Uᶜ.card = 13 := by
    have := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at this
    omega
  have h : cutEdges H Uᶜ U ≤ ∑ y ∈ Uᶜ, (5 + if 6 ≤ d y then 4 else 0) := by
    apply Finset.sum_le_sum
    intro y hy
    have h9 : d y ≤ 9 := hl y hy
    change d y ≤ _
    split <;> omega
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,hs,cutEdges_symm] at h
  change cutEdges H U Uᶜ ≤ 13*5 + (eligible H U 6).card*4 at h
  have hd : (eligible H U 6).card ≤ 13 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hs.le
  have he := eligible_bound H U hU (by decide : 3 ≤ 13) hn
  have hh := normalized_handshake H U hU hu
  omega

set_option maxHeartbeats 1000000 in
/-- The balanced case of the normalized reduction is impossible. -/
theorem balanced_impossible (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 13)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hr : (internal T)ᶜ.card = 4)
    (hb : ((internal T)ᶜ.filter (fun v => s v = false)).card = 2)
    (hp : (side s true).card = 6)
    (hc : ¬(core T).IsContained (H.induce (U : Set _)))
    (he : 37 ≤ (H.induce (U : Set _)).edgeSet.ncard) : False := by
  obtain ⟨ht,hbip,h4,h5,hl,hr',hd⟩ := partition_of_coloring T hT hr s hs ⟨hb,hp⟩
  obtain ⟨a,b,x,y,L,R,h⟩ := Label.label _ _ _ hbip h4 h5 hr' hd
  obtain ⟨w,hw⟩ := Label.exhaustive a b x y
  have hall (v : ↥(internal T : Set _)) : v ∈ part T s true ∨ v ∈ part T s false := by
    cases hv : s v.val <;> simp [part,hv]
  obtain ⟨t,ht'⟩ := Label.sound ht hbip hall h hl w hw
  have result := targets _ t ht'
  by_cases high : ∃ v ∈ Uᶜ, 10 ≤ (H.neighborFinset v ∩ U).card
  · obtain ⟨v,hv,h10⟩ := high
    have hn := Finset.mem_compl.mp hv
    let W := insert v U
    have hw' : Fintype.card (W : Set Host) = 14 := by simp [W,hn,hU]
    have he' : 45 ≤ (H.induce (W : Set Host)).edgeSet.ncard := by
      unfold W
      rw [add_edges H U v hn]
      omega
    apply hf
    apply extra_vertex H U hu v (h10.trans (Finset.card_le_card Finset.inter_subset_left))
      T hT s hs hr hb
    rcases result with path|⟨p,hp',hcopy⟩
    · exact path.trans (path_nine _ hw' he')
    · exact hcopy.trans (all_patterns _ hw' he' p hp')
  · push Not at high
    have hn := no_core H U hu T hT hf s hs hp (a := 3) (b := 4) h4 h5
    have h39 := low_columns H U hU hu hn (fun v hv => Nat.le_of_lt_succ (high v hv))
    have hv : Fintype.card (U : Set Host) = 13 := by simp [hU]
    apply hc
    rcases result with path|⟨p,hp',hcopy⟩
    · exact path.trans (path_nine_of_39 _ hv h39)
    · exact hcopy.trans (all_patterns_13 _ hv h39 p hp')

theorem erdos_580_fc_balanced_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4)
    (t : Fin 13 → Bool) (ht : ∀ u v, T.Adj u v → t u ≠ t v)
    (hb : ((internal T)ᶜ.filter (fun v => t v = false)).card = 2) :
    T.IsContained G := by
  by_cases h28 : 28 ≤ n
  · exact Order28.erdos_580_fc_tree_le_13 G hG h28 (by decide) T hT
  by_contra hf
  obtain ⟨s,H,U,hs,hU,hu,_,hfree,hc,h⟩ := four_of_missing G hG (by omega) T hT hr hf
  let f (v : Fin 13) := s v == t v
  have he (u v) (huv : T.Adj u v) : f u = f v :=
    (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a == c) = (b == d)) _ _ _ _ (hs u v huv) (ht u v huv)
  have heq : (internal T)ᶜ.filter (fun v => s v = false) =
      (internal T)ᶜ.filter (fun v => t v = !(f 0)) := by
    ext v
    obtain ⟨p⟩ := hT.1 0 v
    rw [Label.constant_on_walk f he p]
    simp only [Finset.mem_filter,f]
    cases s v <;> cases t v <;> simp
  have h2 : ((internal T)ᶜ.filter (fun v => s v = false)).card = 2 := by
    have hcol := Quadratic.color_partition (internal T)ᶜ t
    rw [heq]
    cases hval : (!(f 0)) <;> omega
  unfold FourCases at h
  exact balanced_impossible H U hU hu T hT hfree s hs hr h2 (by omega) hc (by omega)

end Erdos580.Order26
