import Erdos580.SpiderChord
import Erdos580.Order26Dense

open SimpleGraph Erdos580.Spiders Erdos580.Order26
open scoped Classical
namespace Erdos580.HighCycle

private def bad (a : ℕ) :=
  (Finset.range 12).filter fun r => ¬((a-1 ≤ r ∧ 9-a ≤ 11-r) ∨ (a-1 ≤ 11-r ∧ 9-a ≤ r))

private lemma bad_bound (a : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 4) :
    (bad a).card < (if a = 4 then 7 else 6) := by
  interval_cases a <;> decide +kernel

variable {V : Type} [DecidableEq V]

private lemma select_chord {H : SimpleGraph V} [Fintype V] (L : Finset V)
    (hL : L.card = 13) {c : ℕ} (P : ℕ → V)
    (hi : ∀ i j, i < c → j < c → P i = P j → i = j)
    (hc : ∀ v ∈ L, ∃ i < c, P i = v) (hx : P 0 ∈ L)
    {a : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 4)
    (hd : (if a = 4 then 7 else 6) ≤ (H.neighborFinset (P 0) ∩ L).card) :
    ∃ t, 0 < t ∧ t < c ∧ P t ∈ L ∧ H.Adj (P 0) (P t) ∧
      ((a-1 ≤ (inside P L 0 t).card ∧ 9-a ≤ (inside P L t c).card) ∨
       (a-1 ≤ (inside P L t c).card ∧ 9-a ≤ (inside P L 0 t).card)) := by
  have pos : 0 < c := by obtain ⟨i,h,_⟩ := hc _ hx; omega
  have total : (inside P L 0 c).card = 12 := by
    have bij : (inside P L 0 c).card = (L.erase (P 0)).card := by
      apply Finset.card_bij (fun i _ => P i)
      · intro i h
        obtain ⟨hm,hL'⟩ := Finset.mem_filter.mp h
        obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp hm
        exact Finset.mem_erase.mpr ⟨fun e => hl.ne' (hi i 0 hr pos e),hL'⟩
      · intro i h j k e
        exact hi i j (Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_Ioo.mp (Finset.mem_filter.mp k).1).2 e
      · intro v hv
        obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
        obtain ⟨i,h,rfl⟩ := hc v hv'
        have : i ≠ 0 := fun e => hne (congrArg P e)
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,h⟩,hv'⟩,rfl⟩
    rw [bij,Finset.card_erase_of_mem hx,hL]
  let S := (inside P L 0 c).filter fun i => H.Adj (P 0) (P i)
  have size : (H.neighborFinset (P 0) ∩ L).card ≤ S.card := by
    have sub : H.neighborFinset (P 0) ∩ L ⊆ S.image P := by
      intro v hv
      obtain ⟨h,hv'⟩ := Finset.mem_inter.mp hv
      obtain ⟨i,hic,rfl⟩ := hc v hv'
      have e := (mem_neighborFinset H _ _).mp h
      have : i ≠ 0 := fun eq => e.ne (congrArg P eq.symm)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨by omega,hic⟩,hv'⟩,e⟩,rfl⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  let rank (i) := (inside P L 0 i).card
  have strict (i j) (h : i ∈ S) (lt : i < j) : rank i < rank j := by
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    have hpos := (Finset.mem_Ioo.mp hm).1
    apply Finset.card_lt_card
    constructor
    · intro k hk
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
        ⟨(Finset.mem_Ioo.mp hk).1,(Finset.mem_Ioo.mp hk).2.trans lt⟩,he⟩
    · intro sub
      have hh := sub (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos,lt⟩,hv⟩)
      exact lt_irrefl i (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).2
  by_contra hn
  have bound : S.card ≤ (bad a).card := by
    apply Finset.card_le_card_of_injOn rank
    · intro t h
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
      obtain ⟨hm',htL⟩ := Finset.mem_filter.mp hm
      obtain ⟨ht,htc⟩ := Finset.mem_Ioo.mp hm'
      have union : (inside P L 0 t) ∪ (inside P L t c) = (inside P L 0 c).erase t := by
        ext i
        simp only [inside,Finset.mem_union,Finset.mem_filter,Finset.mem_Ioo,Finset.mem_erase]
        by_cases h : P i ∈ L <;> simp [h]; omega
      have dis : Disjoint (inside P L 0 t) (inside P L t c) := by
        rw [Finset.disjoint_left]
        intro i h k
        exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1).2.not_ge
          (Finset.mem_Ioo.mp (Finset.mem_filter.mp k).1).1.le
      have hh := Finset.card_union_of_disjoint dis
      rw [union,Finset.card_erase_of_mem hm,total] at hh
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by unfold rank; omega),fun hr => ?_⟩
      apply hn
      refine ⟨t,ht,htc,htL,he,?_⟩
      unfold rank at hr
      omega
    · intro i hi' j hj' eq
      rcases lt_trichotomy i j with h|h|h
      · exact ((strict i j hi' h).ne eq).elim
      · exact h
      · exact ((strict j i hj' h).ne eq.symm).elim
  exact (bad_bound a ha ha').not_ge (hd.trans (size.trans bound))

omit [DecidableEq V] in
private lemma rotate {H : SimpleGraph V} (L : Finset V) {c : ℕ} (cy : Covers H L c)
    {x : V} (hx : x ∈ L) :
    ∃ P : ℕ → V, P 0 = x ∧ (∀ i j, i < c → j < c → P i = P j → i = j) ∧
      (∀ i < c, H.Adj (P i) (P (i+1))) ∧ P c = P 0 ∧
      ∀ v ∈ L, ∃ i < c, P i = v := by
  obtain ⟨C,hC,hcov⟩ := cy
  obtain ⟨r,rfl⟩ := hcov _ hx
  have hc := hC.1
  let P (i : ℕ) := C ⟨(r.val+i)%c,Nat.mod_lt _ (by omega)⟩
  have index (i : ℕ) (h : i < c) : (r.val+i)%c =
      if r.val+i < c then r.val+i else r.val+i-c := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · exact congrArg C (Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt]))
  · intro i j hi hj e
    have hh := congrArg Fin.val (hC.2.1 e)
    change (r.val+i)%c = (r.val+j)%c at hh
    rw [index i hi,index j hj] at hh
    split_ifs at hh <;> omega
  · intro i _
    have eq : ((r.val+i)%c + 1)%c = (r.val+(i+1))%c := by
      rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod,Nat.add_assoc]
    have adj := hC.2.2 ⟨(r.val+i)%c,Nat.mod_lt _ (by omega)⟩
    exact (show P (i+1) = C ⟨((r.val+i)%c + 1)%c,Nat.mod_lt _ (by omega)⟩ from
      congrArg C (Fin.ext eq.symm)) ▸ adj
  · exact congrArg C (Fin.ext (by simp))
  · intro v hv
    obtain ⟨j,rfl⟩ := hcov _ hv
    let i := if r.val ≤ j.val then j.val-r.val else j.val+c-r.val
    have hi : i < c := by unfold i; split <;> omega
    refine ⟨i,hi,congrArg C (Fin.ext ?_)⟩
    change (r.val+i)%c = j.val
    rw [index i hi]
    unfold i; split_ifs <;> omega

private lemma reflect_count (P : ℕ → V) (L : Finset V) {l r c : ℕ} (hr : r ≤ c) :
    (inside P L l r).card ≤ (inside (fun i => P (c-i)) L (c-r) (c-l)).card := by
  apply Finset.card_le_card_of_injOn (fun i => c-i)
  · intro i hi
    obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨h,k⟩ := Finset.mem_Ioo.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by dsimp; omega,by dsimp; omega⟩,
      by simpa only [show c-(c-i) = i by omega] using hv⟩
  · intro i hi j hj eq
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1).2
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1).2
    dsimp at eq
    omega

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
  obtain ⟨c,cy⟩ := ore_cover H L (by omega) (by
    intro u hu' v hv _ _
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,hu u hu',hu v hv]
    decide)
  obtain ⟨P,root,inj,step,wrap,cov⟩ := rotate L cy hx
  rw [← root] at hx hdeg
  obtain ⟨t,ht,htc,hy,edge,h⟩ := select_chord (H := H) L hL P inj cov hx ha (by omega) hdeg
  rcases h with ⟨left,right⟩|⟨right,left⟩
  · exact spider_of_chord (k := 13) H L hu T hT D le_rfl ha (by omega) (by omega)
      P inj step wrap ht htc hy edge left (by omega)
  let R (i : ℕ) := P (c-i)
  have rev (i : ℕ) : R i = P (if i = 0 then 0 else c-i) := by
    unfold R
    split
    · subst i; simpa using wrap
    · rfl
  have ri : ∀ i j, i < c → j < c → R i = R j → i = j := by
    intro i j hi hj e
    rw [rev,rev] at e
    split_ifs at e <;> have h := inj _ _ (by omega) (by omega) e <;> omega
  have rs (i) (hi : i < c) : H.Adj (R i) (R (i+1)) := by
    unfold R
    rw [show c-i = c-(i+1)+1 by omega]
    exact (step _ (by omega)).symm
  have r0 : R 0 = P 0 := by simpa [R] using wrap
  have rt : R (c-t) = P t := by unfold R; rw [Nat.sub_sub_self htc.le]
  have rleft := reflect_count P L (l := t) (le_refl c)
  have rright := reflect_count P L (l := 0) htc.le
  rw [Nat.sub_self] at rleft
  rw [Nat.sub_zero] at rright
  exact spider_of_chord (k := 13) H L hu T hT D le_rfl ha (by omega) (by omega)
    R ri rs (by rw [r0]; simp [R]) (t := c-t) (by omega) (by omega)
    (by rwa [rt]) (by rwa [r0,rt]) (right.trans rleft)
    ((show b+d-3 ≤ 9-a by omega).trans (left.trans rright))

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
