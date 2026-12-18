import Erdos580.Order28Extra
import Erdos580.Order28Path

open SimpleGraph Erdos580.Order28Cover Erdos580.Bipartite
open scoped Classical
namespace Erdos580.Order28

/-- Label a longest 8-cycle starting at an exit, then its first two
outside vertices. If the first step is terminal, forbid its other
outside edges instead. -/
theorem fork_pattern {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 14) (he : 45 ≤ G.edgeSet.ncard) : S1223.graph.IsContained G := by
  by_cases hlong : ∃ c ≥ 9, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f
  · exact pattern_of_covers G hv he hlong S1223 cert_S1223
  obtain ⟨c,hc,C,hC⟩ := cycle_eight G hv he
  have hc8 : c = 8 := by
    by_contra hn
    exact hlong ⟨c,by omega,C,hC⟩
  subst c
  let I := Finset.univ.image C
  have hi : I.card = 8 := by simp [I,Finset.card_image_of_injective _ hC.2.1]
  have ho : Iᶜ.card = 6 := by
    have hh := Finset.card_compl_add_card I
    rw [hv] at hh
    omega
  have hex := exit_eight G hv he C hC
  obtain ⟨i,y,hy,hadj⟩ := hex
  have hz : ∃ z ∉ I, z ≠ y ∧ (G.Adj y z ∨ ∀ w ∉ I, ¬ G.Adj y w) := by
    by_cases h : ∃ z ∉ I, G.Adj y z
    · obtain ⟨z,hz,hzy⟩ := h
      exact ⟨z,hz,hzy.ne.symm,Or.inl hzy⟩
    push Not at h
    obtain ⟨z,hz⟩ := Finset.card_pos.mp
      (show 0 < (Iᶜ.erase y).card by rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hy),ho];decide)
    exact ⟨z,Finset.mem_compl.mp (Finset.mem_erase.mp hz).2,(Finset.mem_erase.mp hz).1,Or.inr h⟩
  obtain ⟨z,hz,hzy,hcase⟩ := hz
  let rot : Fin 8 → Fin 8 := fun j => ⟨(j.val+i.val)%8,by omega⟩
  let R := C ∘ rot
  have hR : Cycles.IsSimpleCycle G 8 R := by
    refine ⟨by decide,hC.2.1.comp (Spiders.fin_add_mod_injective (by decide) i.val),?_⟩
    intro j
    have hh := hC.2.2 (rot j)
    have hstep : rot ⟨(j.val+1)%8,by omega⟩ = ⟨((rot j).val+1)%8,by omega⟩ := by
      apply Fin.ext; dsimp [rot]; omega
    simp only [R, Function.comp_apply,hstep]
    exact hh
  have hmem : ∀ j, R j ∈ I := fun j => Finset.mem_image_of_mem C (Finset.mem_univ _)
  let p : Fin 10 → V := fun j => if hj : j.val < 8 then R ⟨j.val,hj⟩ else
    if j.val = 8 then y else z
  have pin : ∀ j, p j ∈ I ↔ j.val < 8 := by
    intro j
    dsimp only [p]
    split_ifs with h h'
    · exact iff_of_true (hmem _) h
    · exact iff_of_false hy h
    · exact iff_of_false hz h
  have hp : Function.Injective p := by
    intro j l h
    by_cases hj : j.val < 8
    · have hl := (pin l).mp (h ▸ (pin j).mpr hj)
      simp only [p,dif_pos hj,dif_pos hl] at h
      exact Fin.ext (congrArg (fun x : Fin 8 => x.val) (hR.2.1 h))
    have hl : ¬ l.val < 8 := fun hlt => hj ((pin j).mp (h.symm ▸ (pin l).mpr hlt))
    simp only [p,dif_neg hj,dif_neg hl] at h
    split_ifs at h <;> first | exact Fin.ext (by omega) | exact (hzy h).elim | exact (hzy h.symm).elim
  obtain ⟨f,hf,hp',hs⟩ := extend_order hv (by decide) p hp
  have heq : ∀ j : Fin 8, f j = R j := by
    intro j
    have hh := hp' ⟨j.val,by omega⟩
    simpa [p,j.isLt] using hh
  have fy : f 8 = y := hp' 8
  have fz : f 9 = z := hp' 9
  have h0 : f 0 = C i := by
    have hh := heq 0
    simpa [R,rot,Nat.mod_eq_of_lt i.isLt] using hh
  have hmax : ∀ d > 8, ∀ P : Fin d → V, ¬ Cycles.IsSimpleCycle G d P :=
    fun d hd P hP => hlong ⟨d,hd,P,hP⟩
  have hm := cycle_maximal hR (by decide) hmax hf heq
  have hb := edge_bound (G := G) G id Function.injective_id (fun _ _ h => h) le_rfl f hs
  have hr := ring_inside hR (by decide) heq
  have hx : hit G f 8 := by
    change G.Adj (f 0) (f 8)
    rw [h0,fy]; exact hadj.symm
  by_contra hn
  apply Nat.not_lt.mpr (he.trans hb)
  rcases hcase with hstep | hend
  · have hx' : hit G f 121 := by
      change G.Adj (f 8) (f 9)
      rw [fy,fz]; exact hstep
    obtain ⟨cert,ok⟩ := cover_S1223_8_step
    refine check_sound (G := G) (f := f) ?_ (by simp) ok
    refine ⟨hf,hm,?_,hn⟩
    intro e he'
    simp only [List.mem_append,List.mem_cons] at he'
    rcases he' with h | rfl | rfl | h
    · exact hr e h
    · exact hx
    · exact hx'
    · simp at h
  · have him : (Finset.range 8).image f = I := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
        rw [heq ⟨j,Finset.mem_range.mp hj⟩]
        exact hmem _
      rw [hi,Finset.card_image_of_injOn,Finset.card_range]
      intro a ha b hb
      exact hf a b (by have := Finset.mem_range.mp ha;omega) (by have := Finset.mem_range.mp hb;omega)
    obtain ⟨cert,ok⟩ := cover_S1223_8_end
    refine check_sound ⟨hf,hm,?_,hn⟩ ?_ ok
    · intro e he'
      rcases List.mem_append.mp he' with h | h
      · exact hr e h
      · rw [List.mem_singleton.mp h]; exact hx
    intro e he' hhit
    have hrange : 121 ≤ e ∧ e ≤ 125 := by simp at he';omega
    unfold hit at hhit
    rw [show e / 14 = 8 by omega,fy] at hhit
    apply hend _ _ hhit
    rw [← him]
    intro hmem'
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hmem'
    have hlt := Finset.mem_range.mp hj
    have := hf j (e%14) (by omega) (by omega) hj'
    omega

end Erdos580.Order28
