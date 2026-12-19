import Erdos580.MarkedSpider

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.HighCycle

variable {V : Type} [DecidableEq V]

def inside (P : ℕ → V) (L : Finset V) (l r : ℕ) :=
  (Finset.Ioo l r).filter (fun i => P i ∈ L)

private lemma room {P : ℕ → V} {L : Finset V} {a b d t c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (ht : 0 < t) (htc : t < c) (endHigh : P t ∈ L)
    (left : a-1 ≤ (inside P L 0 t).card)
    (right : b+d-3 ≤ (inside P L t c).card) :
    a ≤ t ∧ t+b-2 < c-(d-1) ∧
    (P (a-1) ∉ L → a < t) ∧
    (P (t+b-2) ∉ L → t+b-1 < c-(d-1)) ∧
    (P (c-(d-1)) ∉ L → t+b-2 < c-d) ∧
    (P (t+b-2) ∉ L → P (c-(d-1)) ∉ L → t+b-1 < c-d) := by
  have size (l r : ℕ) : (inside P L l r).card ≤ r-l-1 := by
    have := Finset.card_le_card (show inside P L l r ⊆ Finset.Ioo l r from Finset.filter_subset _ _)
    rw [Nat.card_Ioo] at this
    omega
  have extra (l r i : ℕ) (hi : l < i) (hj : i < r) (h : P i ∉ L) :
      (inside P L l r).card + 1 ≤ r-l-1 := by
    have sub : insert i (inside P L l r) ⊆ Finset.Ioo l r :=
      Finset.insert_subset (Finset.mem_Ioo.mpr ⟨hi,hj⟩) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [inside,h]),Nat.card_Ioo] at hle
    omega
  have := size 0 t
  have := size t c
  refine ⟨by omega,by omega,fun h => ?_,fun h => ?_,fun h => ?_,fun h k => ?_⟩
  · have := extra 0 t (a-1) (by omega) (by omega) h
    omega
  · by_cases h2 : b = 2
    · subst b
      simp only [Nat.add_sub_cancel] at h
      exact (h endHigh).elim
    have := extra t c (t+b-2) (by omega) (by omega) h
    omega
  · have := extra t c (c-(d-1)) (by omega) (by omega) h
    omega
  · let i := t+b-2
    let j := c-(d-1)
    have hlt : i < j := by unfold i j; omega
    have hi : t < i := by
      by_contra! hle
      have eq : t+b-2 = t := by unfold i at hle; omega
      exact h (eq.symm ▸ endHigh)
    have sub : insert i (insert j (inside P L t c)) ⊆ Finset.Ioo t c :=
      Finset.insert_subset (Finset.mem_Ioo.mpr ⟨hi,by unfold i; omega⟩)
        (Finset.insert_subset (Finset.mem_Ioo.mpr ⟨by omega,by unfold j; omega⟩)
          (Finset.filter_subset _ _))
    have hle := Finset.card_le_card sub
    have hni : i ∉ inside P L t c := fun m => h (Finset.mem_filter.mp m).2
    have hnj : j ∉ inside P L t c := fun m => k (Finset.mem_filter.mp m).2
    rw [Finset.card_insert_of_notMem (by simp [hlt.ne,hni]),
      Finset.card_insert_of_notMem hnj,Nat.card_Ioo] at hle
    omega

set_option maxHeartbeats 1800000 in
/-- Count high vertices on the two open arcs. The first arm follows the
cycle, the second starts with the chord and the third goes backwards. -/
theorem spider_of_chord {k m a b d t c : ℕ} (H : SimpleGraph (Fin (2*k)))
    (L : Finset (Fin (2*k))) (hu : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T a b d)
    (hm : m ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (P : ℕ → Fin (2*k)) (inj : ∀ i j, i < c → j < c → P i = P j → i = j)
    (step : ∀ i < c, H.Adj (P i) (P (i+1))) (wrap : P c = P 0)
    (ht : 0 < t) (htc : t < c) (hy : P t ∈ L) (edge : H.Adj (P 0) (P t))
    (left : a-1 ≤ (inside P L 0 t).card)
    (right : b+d-3 ≤ (inside P L t c).card) : T.IsContained H := by
  obtain ⟨hl,hr,h1,h2,h3,h23⟩ := room ha hb hd ht htc hy left right
  let f (i : ℕ) := if i = 0 then 0 else t+i-1
  let g (i : ℕ) := if i = 0 then 0 else c-i
  have bf (i) (hi : i < b) : f i < c := by unfold f; split <;> omega
  have bg (i) (hi : i < d) : g i < c := by unfold g; split <;> omega
  let _ : NeZero c := ⟨by omega⟩
  let F (i : Fin c) := P i.val
  have fi : Function.Injective F := fun i j eq => Fin.ext (inj i.val j.val i.isLt j.isLt eq)
  let label (i : ℕ) : ℕ :=
    if i = a ∧ P (a-1) ∉ L then 1
    else if i = t+b-1 ∧ P (t+b-2) ∉ L then 2
    else if i = c-d ∧ P (c-(d-1)) ∉ L then 3 else 0
  let mark (v) := label (Function.invFun F v).val
  have readMark (i) (hi : i < c) : mark (P i) = label i := by
    change label (Function.invFun F (F ⟨i,hi⟩)).val = _
    rw [Function.leftInverse_invFun fi]
  have zero (i) (hi : i < a ∨ (t ≤ i ∧ i ≤ t+b-2) ∨ c-(d-1) ≤ i) :
      label i = 0 := by
    unfold label
    split_ifs with h k l
    · have := h1 h.2
      omega
    · have := h2 k.2
      omega
    · have := h3 l.2
      omega
    · rfl
  refine embed_reserved ha hb hd hm (by have := D.hm; omega) H L hu T hT D
    (fun i => P i.val) (fun i => P (f i.val)) (fun i => P (g i.val)) mark
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [readMark _ (by omega)]
    exact zero _ (Or.inl i.isLt)
  · intro i
    rw [readMark _ (bf i.val i.isLt)]
    apply zero
    unfold f; split <;> omega
  · intro i
    rw [readMark _ (bg i.val i.isLt)]
    apply zero
    unfold g; split <;> omega
  · rintro _ rfl hn
    refine ⟨P a,?_,?_⟩
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ a)] using step (a-1) (by omega)
    · rw [readMark a (by omega)]
      exact if_pos ⟨rfl,hn⟩
  · rintro _ rfl hn
    have eq : f (b-1) = t+b-2 := by unfold f; split <;> omega
    change P (f (b-1)) ∉ L at hn
    rw [eq] at hn
    refine ⟨P (t+b-1),?_,?_⟩
    · change H.Adj (P (f (b-1))) _
      rw [eq,show t+b-1 = t+b-2+1 by omega]
      exact step _ (by omega)
    · rw [readMark _ (by omega)]
      unfold label
      rw [if_neg (by omega),if_pos ⟨rfl,hn⟩]
  · rintro _ rfl hn
    have eq : g (d-1) = c-(d-1) := by unfold g; split <;> omega
    change P (g (d-1)) ∉ L at hn
    rw [eq] at hn
    have := h3 hn
    refine ⟨P (c-d),?_,?_⟩
    · change H.Adj (P (g (d-1))) _
      rw [eq,show c-(d-1) = c-d+1 by omega]
      exact (step _ (by omega)).symm
    · rw [readMark _ (by omega)]
      unfold label
      rw [if_neg (by omega),if_neg (fun h => by have := h23 h.2 hn; omega),if_pos ⟨rfl,hn⟩]
  · intro i j e
    exact Fin.ext (inj _ _ (by omega : i.val < c) (by omega : j.val < c) e)
  · intro i j e
    have hh := inj _ _ (bf i.val i.isLt) (bf j.val j.isLt) e
    unfold f at hh
    split_ifs at hh <;> exact Fin.ext (by omega)
  · intro i j e
    have hh := inj _ _ (bg i.val i.isLt) (bg j.val j.isLt) e
    unfold g at hh
    split_ifs at hh <;> exact Fin.ext (by omega)
  · intro i j _ hj e
    have hh := inj _ _ (by omega : i.val < c) (bf j.val j.isLt) e
    unfold f at hh; split at hh <;> omega
  · intro i j _ hj e
    have hh := inj _ _ (by omega : i.val < c) (bg j.val j.isLt) e
    unfold g at hh; split at hh <;> omega
  · intro i j hi hj e
    have hh := inj _ _ (bf i.val i.isLt) (bg j.val j.isLt) e
    unfold f g at hh; split_ifs at hh <;> omega
  · intro i
    exact step i.val (by omega)
  · intro i
    change H.Adj (P (f i.val)) (P (f (i.val+1)))
    by_cases h : i.val = 0
    · simpa [f,h] using edge
    rw [show f (i.val+1) = f i.val + 1 by unfold f; split_ifs <;> omega]
    exact step _ (bf _ (by omega))
  · intro i
    change H.Adj (P (g i.val)) (P (g (i.val+1)))
    have eq : g (i.val+1) = c-(i.val+1) := by simp [g]
    rw [eq]
    have adj := (step (c-(i.val+1)) (by omega)).symm
    rw [show c-(i.val+1)+1 = c-i.val by omega] at adj
    by_cases h : i.val = 0
    · rw [h,Nat.sub_zero,wrap] at adj
      rw [h]; exact adj
    simpa [g,h] using adj

end Erdos580.HighCycle
