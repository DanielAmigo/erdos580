import Erdos580.Order14Spiders
import Erdos580.Order14Five

open SimpleGraph
open scoped Classical
namespace Erdos580.Order14

/-- A counterexample on a tree of order at most fourteen must have
exactly fourteen vertices, four leaves and host order between 28 and 33. -/
theorem remaining_four {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hm : m ≤ 14) (hs : 2*m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hf : ¬T.IsContained G) :
    m = 14 ∧ 28 ≤ n ∧ n ≤ 33 ∧ (Finset.univ.filter (fun v => T.degree v ≤ 1)).card = 4 := by
  obtain ⟨rfl,h⟩ := remaining G hG hm hs T hT hf
  rcases h with h | ⟨hn,_,hr⟩
  · exact ⟨rfl,h⟩
  apply False.elim
  apply hf (erdos_580_fc_five_leaves G hG hn T hT _)
  have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (internal T)ᶜ := by
    ext; simp [internal]
  rwa [← heq]

/-- Every admissible host contains every tree through order fourteen
except possibly the four-leaf trees at the top order. -/
theorem erdos_580_fc_tree_le_14_ne_four {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hm : m ≤ 14) (hs : 2*m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hr : (Finset.univ.filter (fun v => T.degree v ≤ 1)).card ≠ 4) :
    T.IsContained G := by
  by_contra hf
  exact hr (remaining_four G hG hm hs T hT hf).2.2.2

end Erdos580.Order14
