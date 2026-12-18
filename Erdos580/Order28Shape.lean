import Erdos580.Order28Path
import Erdos580.Order28Cover

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.Order28

private def links : List (Fin 13 × Fin 13) :=
  [(0,1),(1,2),(0,3),(3,4),(4,5),(5,6),(6,11),(0,7),(7,8),(8,9),(9,10),(10,12)]

private lemma realize {T : SimpleGraph (Fin 13)} (hT : T.IsTree)
    (D : SpiderDecomp T 2 5 5) {H : SimpleGraph (Fin 28)}
    (f : Fin 13 → Fin 28) (hf : Function.Injective f)
    (he : ∀ p ∈ links, H.Adj (f p.1) (f p.2)) : T.IsContained H := by
  let g : Fin 13 → Fin 13 := fun i =>
    if h : i.val < 3 then D.p₁ ⟨i.val,h⟩
    else if h : i.val ≤ 6 then D.p₂ ⟨i.val-2,by omega⟩
    else if h : i.val ≤ 10 then D.p₃ ⟨i.val-6,by omega⟩
    else if i.val = 11 then D.p₂ 5 else D.p₃ 5
  have gs : Function.Surjective g := by
    intro x
    rcases D.cover x with ⟨i,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact ⟨⟨i.val,by omega⟩,by simp [g,i.isLt]⟩
    · by_cases h : j.val = 5
      · have : j = 5 := Fin.ext h
        subst j; exact ⟨11,rfl⟩
      refine ⟨⟨j.val+2,by omega⟩,?_⟩
      simp [g,show ¬ j.val+2 < 3 by omega,show j.val+2 ≤ 6 by omega]
    · by_cases h : j.val = 5
      · have : j = 5 := Fin.ext h
        subst j; exact ⟨12,rfl⟩
      refine ⟨⟨j.val+6,by omega⟩,?_⟩
      simp [g,show ¬ j.val+6 < 3 by omega,show ¬ j.val+6 ≤ 6 by omega,show j.val+6 ≤ 10 by omega]
  let e := Equiv.ofBijective g ⟨(Finite.injective_iff_surjective).mpr gs,gs⟩
  have hg : ∀ p ∈ links, T.Adj (g p.1) (g p.2) := by
    intro p hp
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact D.hp₁.2 0
    · exact D.hp₁.2 1
    · change T.Adj (D.p₁ ⟨0,by decide⟩) (D.p₂ 1)
      rw [D.hroot₁₂]; exact D.hp₂.2 0
    · exact D.hp₂.2 1
    · exact D.hp₂.2 2
    · exact D.hp₂.2 3
    · exact D.hp₂.2 4
    · change T.Adj (D.p₁ ⟨0,by decide⟩) (D.p₃ 1)
      rw [D.hroot₁₃]; exact D.hp₃.2 0
    · exact D.hp₃.2 1
    · exact D.hp₃.2 2
    · exact D.hp₃.2 3
    · exact D.hp₃.2 4
  let E := (links.map (fun p => s(p.1,p.2))).toFinset
  have hcard : E.card = 12 := by decide +kernel
  have hsub : E.image (Sym2.map e) ⊆ T.edgeFinset := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact SimpleGraph.mem_edgeFinset.mpr (hg p hp)
  have hall : E.image (Sym2.map e) = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective),hcard]
    have := hT.card_edgeFinset
    rw [Fintype.card_fin] at this
    omega
  refine ⟨⟨⟨f ∘ e.symm,?_⟩,hf.comp e.symm.injective⟩⟩
  intro u v huv
  have hmem : s(u,v) ∈ E.image (Sym2.map e) := hall.symm ▸ SimpleGraph.mem_edgeFinset.mpr huv
  obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  rw [Sym2.map_mk] at heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he p hp
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using (he p hp).symm

lemma fresh {H : SimpleGraph (Fin 28)} {v : Fin 28} (hd : (H.neighborFinset v).card = 14)
    (l : List (Fin 28)) (hl : l.length < 14) : ∃ w, H.Adj v w ∧ w ∉ l := by
  by_contra! h
  have hsub : H.neighborFinset v ⊆ l.toFinset := fun x hx =>
    List.mem_toFinset.mpr (h x ((mem_neighborFinset H v x).mp hx))
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le l)
  omega

lemma build255 {T : SimpleGraph (Fin 13)} (hT : T.IsTree) (D : SpiderDecomp T 2 5 5)
    {H : SimpleGraph (Fin 28)} {r a b u v w x i j k l : Fin 28}
    (hn : [r,a,b,u,v,w,x,i,j,k,l].Nodup)
    (ha : H.Adj r a) (hb : H.Adj a b)
    (hu : H.Adj r u) (hv : H.Adj u v) (hw : H.Adj v w) (hx : H.Adj w x)
    (hi : H.Adj r i) (hj : H.Adj i j) (hk : H.Adj j k) (hl : H.Adj k l)
    (hdx : (H.neighborFinset x).card = 14) (hdl : (H.neighborFinset l).card = 14) :
    T.IsContained H := by
  obtain ⟨y,hy,hny⟩ := fresh hdx [r,a,b,u,v,w,x,i,j,k,l] (by simp)
  obtain ⟨z,hz,hnz⟩ := fresh hdl [y,r,a,b,u,v,w,x,i,j,k,l] (by simp)
  let L := [r,a,b,u,v,w,x,i,j,k,l,y,z]
  have hL : L.Nodup := by
    have hh : [z,y,r,a,b,u,v,w,x,i,j,k,l].Nodup :=
      List.nodup_cons.mpr ⟨hnz,List.nodup_cons.mpr ⟨hny,hn⟩⟩
    have hperm : L.Perm [z,y,r,a,b,u,v,w,x,i,j,k,l] := by
      exact (List.perm_append_comm (l₁ := [r,a,b,u,v,w,x,i,j,k,l]) (l₂ := [y,z])).trans
        (List.Perm.swap _ _ _)
    exact hperm.nodup_iff.mpr hh
  apply realize hT D (fun t => L[t.val]'(by change t.val < 13;omega))
  · intro p q h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL).mp h)
  intro p hp
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hu
  · exact hv
  · exact hw
  · exact hx
  · exact hy
  · exact hi
  · exact hj
  · exact hk
  · exact hl
  · exact hz

end Erdos580.Order28
