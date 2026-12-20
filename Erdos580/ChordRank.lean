import Erdos580.SpiderChord

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.HighCycle

/-- Ranks count high vertices strictly before the chord endpoint.
The other open arc contains k-2-r high vertices. -/
def badRanks (k a u : ℕ) :=
  (Finset.range (k-1)).filter fun r =>
    ¬((a-1 ≤ r ∧ u ≤ k-2-r) ∨ (a-1 ≤ k-2-r ∧ u ≤ r))

variable {V : Type} [DecidableEq V]

private lemma select_chord {k a u : ℕ} (hk : 3 ≤ k) {H : SimpleGraph V} [Fintype V] (L : Finset V)
    (hL : L.card = k) {c : ℕ} (P : ℕ → V)
    (hi : ∀ i j, i < c → j < c → P i = P j → i = j)
    (hc : ∀ v ∈ L, ∃ i < c, P i = v) (hx : P 0 ∈ L)
    (hd : (badRanks k a u).card < (H.neighborFinset (P 0) ∩ L).card) :
    ∃ t, 0 < t ∧ t < c ∧ P t ∈ L ∧ H.Adj (P 0) (P t) ∧
      ((a-1 ≤ (inside P L 0 t).card ∧ u ≤ (inside P L t c).card) ∨
       (a-1 ≤ (inside P L t c).card ∧ u ≤ (inside P L 0 t).card)) := by
  have pos : 0 < c := by obtain ⟨i,h,_⟩ := hc _ hx; omega
  have total : (inside P L 0 c).card = k-1 := by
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
  have bound : S.card ≤ (badRanks k a u).card := by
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
  exact hd.not_ge (size.trans bound)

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
/-- A high vertex with more high neighbors than unusable ranks forces a spider. -/
theorem spider_of_rank {k m a b d : ℕ} (H : SimpleGraph (Fin (2*k)))
    (L : Finset (Fin (2*k))) (hL : L.card = k)
    (hu : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T a b d)
    (hm : m ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (x : Fin (2*k)) (hx : x ∈ L)
    (hdeg : (badRanks k a (b+d-3)).card < (H.neighborFinset x ∩ L).card) :
    T.IsContained H := by
  have hk : 3 ≤ k := by have := D.hm; omega
  obtain ⟨c,cy⟩ := ore_cover H L (by omega) (by
    intro u hu' v hv _ _
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,hu u hu',hu v hv]
    rw [Fintype.card_fin]; omega)
  obtain ⟨P,root,inj,step,wrap,cov⟩ := rotate L cy hx
  rw [← root] at hx hdeg
  obtain ⟨t,ht,htc,hy,edge,h⟩ := select_chord (H := H) hk L hL P inj cov hx hdeg
  rcases h with ⟨left,right⟩|⟨right,left⟩
  · exact spider_of_chord (k := k) H L hu T hT D hm ha hb hd
      P inj step wrap ht htc hy edge left right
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
  exact spider_of_chord (k := k) H L hu T hT D hm ha hb hd
    R ri rs (by rw [r0]; simp [R]) (t := c-t) (by omega) (by omega)
    (by rwa [rt]) (by rwa [r0,rt]) (right.trans rleft)
    (left.trans rright)

end Erdos580.HighCycle
