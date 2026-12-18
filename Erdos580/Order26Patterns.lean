import Erdos580.Order26Balanced
import Erdos580.Order26More

open SimpleGraph Erdos580.Order13 Erdos580.Order28
open Erdos580.Order28Cover Erdos580.Order26Cover
open scoped Classical
namespace Erdos580.Order26

def otherPatterns : List Pattern := [N0,N1,N2,N3,N5,N6,N7,N8,N9]

theorem other_patterns_13 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 13) (he : 39 ≤ G.edgeSet.ncard)
    (t : Pattern) (ht : t ∈ otherPatterns) : t.graph.IsContained G := by
  have hp := path_nine_of_39 G hv he
  simp [otherPatterns] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order26Cover.embed G hv he hp _ cert_N0
  · exact Order26Cover.embed G hv he hp _ cert_N1
  · exact Order26Cover.embed G hv he hp _ cert_N2
  · exact Order26Cover.embed G hv he hp _ cert_N3
  · exact Order26Cover.embed G hv he hp _ cert_N5
  · exact Order26Cover.embed G hv he hp _ cert_N6
  · exact Order26Cover.embed G hv he hp _ cert_N7
  · exact Order26Cover.embed G hv he hp _ cert_N8
  · exact Order26Cover.embed G hv he hp _ cert_N9

def Ordinary (T : SimpleGraph (Fin 13)) : Prop :=
  (core T).IsContained (pathGraph 9) ∨
    ∃ p ∈ corePatterns ++ otherPatterns, (core T).IsContained p.graph

/-- Sufficient conditions covering the nineteen non-path patterns and the path.
For the two higher thresholds, the given coloring puts all leaves on the false side. -/
def FourPattern (T : SimpleGraph (Fin 13)) : Prop :=
  Ordinary T ∨ ∃ t : Fin 13 → Bool, (∀ u v, T.Adj u v → t u ≠ t v) ∧
    ((internal T)ᶜ.filter (fun v => t v = false)).card = 4 ∧
    ((core T).IsContained N4.graph ∨
      ((side t true).card = 5 ∧ (core T).IsContained N10.graph))

private lemma same_color (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (s t : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (ht : ∀ u v, T.Adj u v → t u ≠ t v)
    (hr : (internal T)ᶜ.card = 4)
    (hb : 2 ≤ ((internal T)ᶜ.filter (fun v => s v = false)).card)
    (ht4 : ((internal T)ᶜ.filter (fun v => t v = false)).card = 4) : s = t := by
  let f (v : Fin 13) := s v == t v
  have he (u v) (huv : T.Adj u v) : f u = f v :=
    (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a == c) = (b == d)) _ _ _ _ (hs u v huv) (ht u v huv)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < ((internal T)ᶜ.filter (fun v => s v = false)).card by omega)
  obtain ⟨hw',hsw⟩ := Finset.mem_filter.mp hw
  have hall := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset (fun v => t v = false) (internal T)ᶜ) (by omega)
  have htw : t w = false := (Finset.mem_filter.mp (hall.symm ▸ hw' :
      w ∈ (internal T)ᶜ.filter (fun v => t v = false))).2
  funext v
  obtain ⟨p⟩ := hT.1 v w
  have hh := Label.constant_on_walk f he p
  simpa [f,hsw,htw] using hh

theorem erdos_580_fc_four_pattern {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) (hp : FourPattern T) :
    T.IsContained G := by
  by_cases h28 : 28 ≤ n
  · exact Order28.erdos_580_fc_tree_le_13 G hG h28 (by decide) T hT
  by_contra hf
  obtain ⟨s,H,U,hs,hU,hu,_,hfree,hc,h⟩ := four_of_missing G hG (by omega) T hT hr hf
  unfold FourCases at h
  by_cases h2 : ((internal T)ᶜ.filter (fun v => s v = false)).card = 2
  · exact balanced_impossible H U hU hu T hT hfree s hs hr h2 (by omega) hc (by omega)
  let F := H.induce (U : Set _)
  have hv : Fintype.card (U : Set Host) = 13 := by simp [hU]
  have he : 39 ≤ F.edgeSet.ncard := by unfold F; omega
  have hpath := path_nine_of_39 F hv he
  apply hc
  rcases hp with (path | ⟨p,hm,ht⟩) | ⟨t,ht,ht4,hcopy⟩
  · exact path.trans hpath
  · apply ht.trans
    rcases List.mem_append.mp hm with hm|hm
    · exact all_patterns_13 F hv he p hm
    · exact other_patterns_13 F hv he p hm
  · have eq := same_color T hT s t hs ht hr (by omega) ht4
    subst t
    rcases hcopy with h4|⟨h5,h10⟩
    · have h44 : 44 ≤ F.edgeSet.ncard := by unfold F; omega
      exact h4.trans (Order26Cover.embed F hv h44 hpath _ cert_N4)
    · have h45 : 45 ≤ F.edgeSet.ncard := by unfold F; omega
      exact h10.trans (Order26Cover.embed F hv h45 hpath _ cert_N10)

end Erdos580.Order26
