import Erdos580.Order28Shape

open SimpleGraph Erdos580.Spiders Erdos580.Order28Cover
open scoped Classical
namespace Erdos580.Order28

abbrev Vert := Fin 28
abbrev Ring8 := Fin 8 → Vert
abbrev image8 (C : Ring8) := Finset.univ.image C

def turn (C : Ring8) (i j : Fin 8) := C ⟨(j.val+i.val)%8,by omega⟩

lemma turn_zero (C : Ring8) (i : Fin 8) : turn C i 0 = C i := by
  simp [turn,Nat.mod_eq_of_lt i.isLt]

lemma turn_image (C : Ring8) (i : Fin 8) : image8 (turn C i) ⊆ image8 C :=
  fun _ h => by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem C (Finset.mem_univ _)

lemma turn_cycle {H : SimpleGraph Vert} {C : Ring8} (hC : Cycles.IsSimpleCycle H 8 C)
    (i : Fin 8) : Cycles.IsSimpleCycle H 8 (turn C i) := by
  refine ⟨by decide,hC.2.1.comp (fin_add_mod_injective (by decide) i.val),?_⟩
  intro j
  have hh := hC.2.2 ⟨(j.val+i.val)%8,by omega⟩
  unfold turn
  convert hh using 2
  apply Fin.ext; dsimp; omega

variable {H : SimpleGraph Vert} {C : Ring8} {T : SimpleGraph (Fin 13)}
variable {L : Finset Vert}

private lemma outside_ne {y : Vert} (hy : y ∉ image8 C) (i : Fin 8) :
    y ≠ C i := fun h => hy (h.symm ▸ Finset.mem_image_of_mem C (Finset.mem_univ i))

private lemma bridge255 (hT : T.IsTree) (D : SpiderDecomp T 2 5 5)
    (hC : Cycles.IsSimpleCycle H 8 C) {y s z : Vert}
    (hy : y ∉ image8 C) (hs : s ∉ image8 C) (hz : z ∉ image8 C)
    (hsy : s ≠ y) (hzy : z ≠ y)
    (he : H.Adj (C 0) y) (ha : H.Adj (C 3) s) (hb : H.Adj s z)
    (dy : (H.neighborFinset y).card = 14) (d7 : (H.neighborFinset (C 7)).card = 14) :
    T.IsContained H := by
  refine build255 hT D (r := C 3) (a := s) (b := z) (u := C 2) (v := C 1) (w := C 0)
    (x := y) (i := C 4) (j := C 5) (k := C 6) (l := C 7) ?_ ha hb
    (hC.2.2 2).symm (hC.2.2 1).symm (hC.2.2 0).symm he
    (hC.2.2 3) (hC.2.2 4) (hC.2.2 5) (hC.2.2 6) dy d7
  have ns : ∀ i, C i ≠ s := fun i => (outside_ne hs i).symm
  have nz : ∀ i, C i ≠ z := fun i => (outside_ne hz i).symm
  have ny : ∀ i, C i ≠ y := fun i => (outside_ne hy i).symm
  simp [hC.2.1.eq_iff,ns,nz,ny,outside_ne hs,outside_ne hz,outside_ne hy,hsy,hzy,hb.ne]

lemma path255 (hT : T.IsTree) (D : SpiderDecomp T 2 5 5)
    (hC : Cycles.IsSimpleCycle H 8 C) (hdeg : ∀ x ∈ L, (H.neighborFinset x).card = 14)
    (hin : ∀ i, C i ∈ L) {u v w x : Vert}
    (hu : u ∉ image8 C) (hv : v ∉ image8 C) (hw : w ∉ image8 C) (hx : x ∉ image8 C)
    (hxl : x ∈ L) (huw : u ≠ w) (hux : u ≠ x) (hvx : v ≠ x)
    (a : H.Adj (C 0) u) (b : H.Adj u v) (c : H.Adj v w) (d : H.Adj w x) :
    T.IsContained H := by
  obtain ⟨z,hz,hfresh⟩ := fresh (hdeg _ (hin 7))
    [C 0,C 7,u,v,w,x,C 1,C 2,C 3,C 4] (by simp)
  refine build255 hT D (r := C 0) (a := C 7) (b := z) (u := u) (v := v) (w := w)
    (x := x) (i := C 1) (j := C 2) (k := C 3) (l := C 4) ?_ (hC.2.2 7).symm hz
    a b c d (hC.2.2 0) (hC.2.2 1) (hC.2.2 2) (hC.2.2 3) (hdeg _ hxl) (hdeg _ (hin 4))
  have nu : ∀ i, C i ≠ u := fun i => (outside_ne hu i).symm
  have nv : ∀ i, C i ≠ v := fun i => (outside_ne hv i).symm
  have nw : ∀ i, C i ≠ w := fun i => (outside_ne hw i).symm
  have nx : ∀ i, C i ≠ x := fun i => (outside_ne hx i).symm
  simp at hfresh
  simp [hC.2.1.eq_iff,nu,nv,nw,nx,outside_ne hu,outside_ne hv,outside_ne hw,outside_ne hx,
    huw,hux,hvx,b.ne,c.ne,d.ne,hz.ne]
  grind

/-- An exit at position zero precludes a second exit to a different
outside vertex at position three, even through the independent set. -/
lemma separation (hT : T.IsTree) (D : SpiderDecomp T 2 5 5)
    (hf : ¬T.IsContained H) (hC : Cycles.IsSimpleCycle H 8 C)
    (hdeg : ∀ x ∈ L, (H.neighborFinset x).card = 14)
    (hin : ∀ i, C i ∈ L) {y : Vert} (hy : y ∈ L \ image8 C) (he : H.Adj (C 0) y) :
    (∀ z ∈ L \ image8 C, z ≠ y → ¬ H.Adj (C 3) z) ∧
    (∀ z ∈ L \ image8 C, z ≠ y → Disjoint (H.neighborFinset (C 3) ∩ Lᶜ)
      (H.neighborFinset z ∩ Lᶜ)) := by
  obtain ⟨hyl,hyo⟩ := Finset.mem_sdiff.mp hy
  constructor
  · intro s hs hsy hadj
    obtain ⟨hsl,hso⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨z,hz,hfresh⟩ := fresh (hdeg _ hsl) (y :: (image8 C).toList)
      (by have := Finset.card_image_le (s := Finset.univ) (f := C); simp [image8] at this ⊢; omega)
    simp only [List.mem_cons,Finset.mem_toList,not_or] at hfresh
    exact hf (bridge255 hT D hC hyo hso hfresh.2 hsy hfresh.1 he hadj hz (hdeg _ hyl) (hdeg _ (hin 7)))
  intro z hz hzy
  rw [Finset.disjoint_left]
  intro s hs hsz
  obtain ⟨ha,hsc⟩ := Finset.mem_inter.mp hs
  have hn := Finset.mem_compl.mp hsc
  have hso : s ∉ image8 C := by
    intro hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact hn (hin i)
  exact hf (bridge255 hT D hC hyo hso (Finset.mem_sdiff.mp hz).2
    (fun h => hn (h.symm ▸ hyl)) hzy he ((mem_neighborFinset H _ _).mp ha)
    ((mem_neighborFinset H _ _).mp (Finset.mem_inter.mp hsz).1).symm (hdeg _ hyl) (hdeg _ (hin 7)))

end Erdos580.Order28
