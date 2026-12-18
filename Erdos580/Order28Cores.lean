import Erdos580.Order28Data
import Erdos580.Order28Fork

open SimpleGraph Erdos580.Order28Cover
open scoped Classical
namespace Erdos580.Order28

/-- The eight non-path patterns. The path case is covered by path_nine. -/
def corePatterns : List Pattern := [S125, S134, S116, S233, S1124, D1, D2, S1223]

/-- Every graph of order 14 with at least 45 edges contains all eight patterns. -/
theorem all_patterns {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 14) (he : 45 ≤ G.edgeSet.ncard)
    (t : Pattern) (ht : t ∈ corePatterns) : t.graph.IsContained G := by
  simp [corePatterns] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_S125
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_S134
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_S116
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_S233
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_S1124
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_D1
  · exact pattern_of_covers G hv he (cycle_eight G hv he) _ cert_D2
  · exact fork_pattern G hv he

/-- The internal tree may embed into any one of the patterns, in any labeling. -/
theorem erdos_580_fc_pattern_core {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hp : ∃ t ∈ corePatterns, (T.induce (Order13.internal T : Set _)).IsContained t.graph) :
    T.IsContained G := by
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨_,H,L,_,hL,_,_,_,hnK,hr⟩ := hh
  have he : 45 ≤ (H.induce (L : Set _)).edgeSet.ncard := by
    rcases hr with ⟨hk,_⟩ | ⟨_,hr⟩ | ⟨hk,_⟩
    · omega
    · rcases hr with h | h | h <;> omega
    · omega
  obtain ⟨t,ht,htree⟩ := hp
  exact hnK (htree.trans (all_patterns _ (by simp [hL]) he t ht))

end Erdos580.Order28
