import Erdos580.Order28Degree
import Erdos580.Order28Balanced
import Erdos580.Order30

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.Order28

private lemma next_vertex {H : SimpleGraph Vert} {O : Finset Vert} {v : Vert}
    (hd : 3 ≤ (H.neighborFinset v ∩ O).card) (l : List Vert) (hl : l.length < 3) :
    ∃ w ∈ O, H.Adj v w ∧ w ∉ l := by
  by_contra! h
  have hsub : H.neighborFinset v ∩ O ⊆ l.toFinset := by
    intro w hw
    obtain ⟨ha,ho⟩ := Finset.mem_inter.mp hw
    exact List.mem_toFinset.mpr (h w ho ((mem_neighborFinset H v w).mp ha))
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le l)
  omega

/-- A path through four vertices outside the 8-cycle provides the second long arm. -/
theorem erdos_580_fc_255 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (D : SpiderDecomp T 2 5 5) : T.IsContained G := by
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨_,H,L,_,hL,hdeg,hind,hnH,_,hr⟩ := hh
  have he : 45 ≤ (H.induce (L : Set _)).edgeSet.ncard ∧ (H.induce (L : Set _)).edgeSet.ncard ≤ 56 := by
    rcases hr with ⟨hk,_⟩ | ⟨_,hr⟩ | ⟨hk,_⟩
    · omega
    · rcases hr with h | h | h <;> omega
    · omega
  have hno := (short_arm_obstruction (Or.inl rfl) (by decide) (by decide) H L hL hdeg hind
    he.2 T hT D hnH).2
  have hv : Fintype.card (L : Set Vert) = 14 := by simp [hL]
  obtain ⟨c,hc,P,hP⟩ := cycle_eight _ hv he.1
  have hc8 : c = 8 := by
    by_contra h
    exact hno c P (by omega) hP
  subst c
  let C : Ring8 := Subtype.val ∘ P
  have hC : Cycles.IsSimpleCycle H 8 C :=
    Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hP
  obtain ⟨i,U,hu,hui⟩ := exit_eight _ hv he.1 P hP
  have hm : U.val ∈ L \ image8 C := by
    refine Finset.mem_sdiff.mpr ⟨U.2,?_⟩
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact hu (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Subtype.ext hj⟩)
  have he' : H.Adj (C i) U.val := (show H.Adj U.val (C i) from hui).symm
  have hg := outer_degree hT D hnH hL hdeg hP hno ⟨i,U.val,hm,he'⟩
  obtain ⟨v,hv',a,_⟩ := next_vertex (hg _ hm).2 [] (by simp)
  obtain ⟨w,hw,b,hnw⟩ := next_vertex (hg _ hv').2 [U.val] (by simp)
  obtain ⟨x,hx,c,hnx⟩ := next_vertex (hg _ hw).2 [U.val,v] (by simp)
  have hfr : ∀ y ∈ L \ image8 C, y ∉ image8 (turn C i) :=
    fun _ hy hu' => (Finset.mem_sdiff.mp hy).2 (turn_image C i hu')
  simp at hnw hnx
  apply hnH
  exact path255 hT D (turn_cycle hC i) hdeg (fun _ => (P _).2)
    (hfr _ hm) (hfr _ hv') (hfr _ hw) (hfr _ hx) (Finset.mem_sdiff.mp hx).1
    (Ne.symm hnw) (Ne.symm hnx.1) (Ne.symm hnx.2) (by rwa [turn_zero]) a b c

/-- Every admissible tree with at most thirteen vertices and at most
three leaves is covered once n ≥ 28. The only possible exception for
arbitrary leaf counts has exactly four leaves and thirteen vertices. -/
theorem erdos_580_fc_except_four {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (hm : m ≤ 13) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hr : (Finset.univ.filter (fun v => T.degree v ≤ 1)).card ≠ 4) :
    T.IsContained G := by
  by_cases hn' : 30 ≤ n
  · exact Order30.erdos_580_fc_tree_le_13 G hG hn' hm T hT
  by_cases hm' : m ≤ 12
  · exact Quadratic.erdos_580_fc_tree_le_12 G hG (by omega) hm' T hT
  have hm13 : m = 13 := by omega
  subst m
  have hk : n/2 = 14 := by omega
  have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (Order13.internal T)ᶜ := by
    ext; simp [Order13.internal]
  rw [heq] at hr
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hk] at hh
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hh
  have h3 : (Order13.internal T)ᶜ.card = 3 := by
    rcases h with ⟨h,_⟩ | ⟨_,h⟩ | ⟨h,_⟩
    · omega
    · rcases h with h | h | h <;> omega
    · omega
  obtain ⟨a,b,d,ha,hab,hbd,hs,⟨D⟩⟩ := Order13.long_arms_of_missing G hG (by omega) T hT hf h3
  apply hf
  rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl|rfl|rfl
  · rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with rfl|rfl|rfl|rfl
    · exact erdos_580_fc_even_short G hG hk T hT D hab hbd ⟨1,rfl⟩ ⟨4,by omega⟩
    · let D' : SpiderDecomp T 3 2 d :=
        ⟨D.hb,D.ha,D.hd,by omega,D.p₂,D.p₁,D.p₃,D.hp₂,D.hp₁,D.hp₃,
          D.hroot₁₂.symm,D.hroot₂₃,fun i j hi hj => (D.hdisj₁₂ j i hj hi).symm,
          D.hdisj₂₃,D.hdisj₁₃⟩
      exact erdos_580_fc_arm_three G hG hk T hT D' (by decide) (by omega)
    · exact erdos_580_fc_even_short G hG hk T hT D hab hbd ⟨2,rfl⟩ ⟨3,by omega⟩
    · have h5 : d = 5 := by omega
      subst d
      exact erdos_580_fc_255 G hG hk T hT D
  · exact erdos_580_fc_arm_three G hG hk T hT D (by omega) hbd
  · have hb : b = 4 := by omega
    have hd : d = 4 := by omega
    subst b d
    exact erdos_580_fc_balanced G hG hk T hT D

end Erdos580.Order28
