import Erdos580.Order28Labels
import Erdos580.Order28Sound
import Erdos580.Order28Spiders

open SimpleGraph Erdos580.Order28Cover
open scoped Classical
namespace Erdos580.Order28

open Label

/-- Exhaustive classification of a hypothetical missing four-leaf core. -/
theorem classify_core {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (Order13.internal T)ᶜ.card = 4) (hf : ¬T.IsContained G) :
    ∃ t, (core T).IsContained (graphOfEdges (target t)) := by
  obtain ⟨ht,s,hc,ha,hb,hl,hr',hd⟩ := partition_of_missing G hG hn T hT hr hf
  obtain ⟨a,b,x,y,L,R,h⟩ := label _ _ _ hc ha hb hr' hd
  obtain ⟨w,hw⟩ := exhaustive a b x y
  refine sound ht hc ?_ h hl w hw
  intro v
  cases hs : s v.val <;> simp [part,hs]

private lemma line_path : (graphOfEdges line).IsContained (pathGraph 9) := by
  apply embed_graphOfEdges id Function.injective_id
  have he : ∀ p ∈ line, p.1.val + 1 = p.2.val := by decide +kernel
  intro p hp
  exact pathGraph_adj.mpr (.inl (he p hp))

set_option maxHeartbeats 1000000 in
private lemma targets {V : Type} (C : SimpleGraph V) (t : Fin 9)
    (h : C.IsContained (graphOfEdges (target t))) :
    C.IsContained (pathGraph 9) ∨
    ∃ p ∈ corePatterns, C.IsContained p.graph := by
  fin_cases t
  · exact .inl (h.trans line_path)
  · exact .inr ⟨S125,by simp [corePatterns],h⟩
  · exact .inr ⟨S134,by simp [corePatterns],h⟩
  · exact .inr ⟨S116,by simp [corePatterns],h⟩
  · exact .inr ⟨S233,by simp [corePatterns],h⟩
  · exact .inr ⟨S1124,by simp [corePatterns],h⟩
  · exact .inr ⟨D1,by simp [corePatterns],h⟩
  · exact .inr ⟨D2,by simp [corePatterns],h⟩
  · exact .inr ⟨S1223,by simp [corePatterns],h⟩

/-- The vertex formulation through tree order 13 for every host of order at least 28. -/
theorem erdos_580_fc_tree_le_13 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (hm : m ≤ 13) (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    T.IsContained G := by
  by_cases hn' : 30 ≤ n
  · exact Order30.erdos_580_fc_tree_le_13 G hG hn' hm T hT
  by_cases hm' : m ≤ 12
  · exact Quadratic.erdos_580_fc_tree_le_12 G hG (by omega) hm' T hT
  have hm13 : m = 13 := by omega
  subst m
  have hk : n/2 = 14 := by omega
  by_cases hr : (Order13.internal T)ᶜ.card = 4
  · by_contra hf
    obtain ⟨t,ht⟩ := classify_core G hG hk T hT hr hf
    rcases targets _ t ht with hp|hp
    · exact hf (erdos_580_fc_path_core G hG hk T hT hp)
    · exact hf (erdos_580_fc_pattern_core G hG hk T hT hp)
  · apply erdos_580_fc_except_four G hG hn (by decide) T hT
    have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (Order13.internal T)ᶜ := by
      ext; simp [Order13.internal]
    rwa [heq]

end Erdos580.Order28
