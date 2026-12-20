import Erdos580.ChordRank
import Erdos580.Order26Dense

open SimpleGraph Erdos580.Spiders Erdos580.Order26
open scoped Classical
namespace Erdos580.HighCycle

private lemma bad_bound (a : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 4) :
    (badRanks 13 a (9-a)).card < (if a = 4 then 7 else 6) := by
  interval_cases a <;> decide +kernel

set_option maxHeartbeats 1000000 in
/-- A single chord in a cycle covering L suffices for all seven spiders. -/
theorem order13_spider {a b d : ℕ} (H : SimpleGraph Host) (L : Finset Host)
    (hL : L.card = 13) (hu : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T a b d)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hs : a+b+d = 12)
    (he : 36 ≤ (H.induce (L : Set _)).edgeSet.ncard)
    (hev : Even a → Even b → Even d → 40 ≤ (H.induce (L : Set _)).edgeSet.ncard) :
    T.IsContained H := by
  let goal := if a = 4 then 7 else 6
  have hex : ∃ v ∈ L, goal ≤ (H.neighborFinset v ∩ L).card := by
    by_contra! h
    have hsum : Kopylov.inducedDoubleEdges H L ≤ ∑ _v ∈ L, (goal-1) :=
      Finset.sum_le_sum (fun v hv => Nat.le_sub_one_of_lt (h v hv))
    have hh : Kopylov.inducedDoubleEdges H L = 2*(H.induce (L : Set _)).edgeSet.ncard :=
      Bipartite.sum_internal_deg_eq_twice_edges H L
    rw [Finset.sum_const,smul_eq_mul,hL] at hsum
    unfold goal at hsum
    split at hsum
    · have h4 : Even 4 := ⟨2,rfl⟩
      have := hev (by rwa [show a = 4 by omega]) (by rwa [show b = 4 by omega])
        (by rwa [show d = 4 by omega])
      omega
    · omega
  obtain ⟨x,hx,hdeg⟩ := hex
  apply spider_of_rank (k := 13) H L hL hu T hT D le_rfl ha (by omega) (by omega) x hx
  rw [show b+d-3 = 9-a by omega]
  exact (bad_bound a ha (by omega)).trans_le hdeg

end Erdos580.HighCycle

namespace Erdos580.Order27

/-- All trees through order thirteen in every admissible host. -/
theorem erdos_580_fc_tree_le_13 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hm : m ≤ 13) (hsize : 2*m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    T.IsContained G := by
  by_cases hn : n ≤ 25
  · exact Order25.erdos_580_fc_le_25 n hn G hG m hsize T hT
  by_contra hf
  have h26 : 26 ≤ n := by omega
  obtain ⟨_,rfl,_⟩ := remaining_spiders G hG h26 hm T hT hf
  obtain ⟨_,a,b,d,H,L,ha,hab,hbd,hs,⟨D⟩,hL,hu,_,hnH,he,_,hev⟩ :=
    sparse_of_missing G hG h26 T hT hf
  exact hnH (HighCycle.order13_spider H L hL hu T hT D ha hab hbd hs he hev)

theorem erdos_580_fc_le_27 :
    ∀ n : ℕ, n ≤ 27 → ∀ G : SimpleGraph (Fin n),
      n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card →
      ∀ m : ℕ, 2*m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  exact erdos_580_fc_tree_le_13 G hG (by omega) hm T hT


theorem erdos_580_le_27 :
    ∀ n : ℕ, n ≤ 27 → ∀ G : SimpleGraph (Fin n),
      (n : ℚ)/2 ≤ (numHighDegree G : ℚ) →
      ∀ m : ℕ, (m : ℚ) ≤ (n : ℚ)/2 → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hdeg_eq : ∀ v : Fin n, G.degree v = (G.neighborSet v).ncard := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have hcard_eq : (Finset.univ.filter (fun v : Fin n => n ≤ 2 * G.degree v)).card = numHighDegree G := by
    rw [← Set.ncard_coe_finset]; unfold numHighDegree; congr 1; ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hdeg_eq]
    constructor
    · intro h
      have hq : (n : ℚ) ≤ ((2 * (G.neighborSet v).ncard : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq; linarith
    · intro h
      have hq : (n : ℚ) ≤ ((2 * (G.neighborSet v).ncard : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
  apply erdos_580_fc_le_27 n hn G _ m _ T hT
  · rw [hcard_eq]
    have h : (n : ℚ) ≤ 2 * (numHighDegree G : ℚ) := by linarith
    exact_mod_cast h
  · have h : 2 * (m : ℚ) ≤ n := by linarith
    exact_mod_cast h

end Erdos580.Order27
