import Erdos580.Order14

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.Order14

private abbrev V := Fin 28

private lemma fresh (S : Finset V) (xs : List V) (h : xs.length < S.card) :
    ∃ v ∈ S, v ∉ xs := by
  obtain ⟨v,hv,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show xs.toFinset.card < S.card from lt_of_le_of_lt (List.toFinset_card_le xs) h)
  exact ⟨v,hv,by simpa using hn⟩

private lemma bridge (H : SimpleGraph V) (U : Finset V) (hU : U.card = 14)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14)
    (cap : ∀ v ∈ U, (H.neighborFinset v ∩ U).card ≤ 6)
    (x y : V) (hx : x ∈ U) (hy : y ∈ U) (avoid : V) :
    ∃ z ∉ U, z ≠ avoid ∧ H.Adj x z ∧ H.Adj z y := by
  let S (v) := H.neighborFinset v \ U
  have large (v) (hv : v ∈ U) : 8 ≤ (S v).card := by
    have := Finset.card_sdiff_add_card_inter (H.neighborFinset v) U
    rw [hu v hv] at this
    have := cap v hv
    unfold S
    omega
  have sz : (S x ∪ S y).card ≤ 14 := by
    have sub : S x ∪ S y ⊆ Uᶜ := by
      intro z hz
      apply Finset.mem_compl.mpr
      rcases Finset.mem_union.mp hz with h|h <;> exact (Finset.mem_sdiff.mp h).2
    have h := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at h
    exact (Finset.card_le_card sub).trans (by omega)
  have := Finset.card_union_add_card_inter (S x) (S y)
  have := large x hx
  have := large y hy
  obtain ⟨z,hz,hne⟩ := fresh (S x ∩ S y) [avoid] (by simp only [List.length_cons,List.length_nil]; omega)
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h1
  exact ⟨z,hb,by simpa using hne,(mem_neighborFinset H _ _).mp ha,
    ((mem_neighborFinset H _ _).mp (Finset.mem_sdiff.mp h2).1).symm⟩

/-- At most one high vertex has fewer than four high neighbors. -/
private lemma dense_neighbors (H : SimpleGraph V) (U : Finset V) (hU : U.card = 14)
    (he : 40 ≤ (H.induce (U : Set _)).edgeSet.ncard)
    (cap : ∀ v ∈ U, (H.neighborFinset v ∩ U).card ≤ 6) :
    (∃ x ∈ U, (H.neighborFinset x ∩ U).card = 6) ∧
    (U.filter fun x => (H.neighborFinset x ∩ U).card < 4).card ≤ 1 := by
  let d (x) := (H.neighborFinset x ∩ U).card
  have sum : ∑ v ∈ U, d v = 2*(H.induce (U : Set _)).edgeSet.ncard :=
    Bipartite.sum_internal_deg_eq_twice_edges H U
  constructor
  · by_contra! h
    have hh : ∑ v ∈ U, d v ≤ ∑ _v ∈ U, 5 := by
      apply Finset.sum_le_sum
      intro v hv
      have := cap v hv
      have := h v hv
      unfold d
      omega
    rw [Finset.sum_const,smul_eq_mul,hU] at hh
    omega
  have hh : ∑ v ∈ U, (d v + if d v < 4 then 3 else 0) ≤ ∑ _v ∈ U, 6 := by
    apply Finset.sum_le_sum
    intro v hv
    have : d v ≤ 6 := cap v hv
    split <;> omega
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,hU] at hh
  change (U.filter fun x => d x < 4).card ≤ 1
  omega

set_option maxHeartbeats 1500000 in
theorem embed445 (H : SimpleGraph V) (U : Finset V) (hU : U.card = 14)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14)
    (he : 40 ≤ (H.induce (U : Set _)).edgeSet.ncard)
    (cap : ∀ v ∈ U, (H.neighborFinset v ∩ U).card ≤ 6)
    (T : SimpleGraph (Fin 14)) (hT : T.IsTree) (D : SpiderDecomp T 4 4 5) :
    T.IsContained H := by
  obtain ⟨⟨x,hx,dx⟩,small⟩ := dense_neighbors H U hU he cap
  let N (v) := H.neighborFinset v ∩ U
  let B := U.filter fun i => (N i).card < 4
  have nextGood (v) (dv : 4 ≤ (N v).card) (xs : List V) (l : xs.length ≤ 2) :
      ∃ w ∈ U, H.Adj v w ∧ 4 ≤ (N w).card ∧ w ∉ xs := by
    have sz : (N v ∩ B).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans small
    have := Finset.card_sdiff_add_card_inter (N v) B
    obtain ⟨w,hw,hn⟩ := fresh (N v \ B) xs (by omega)
    obtain ⟨hw,hb⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hadj,hwU⟩ := Finset.mem_inter.mp hw
    exact ⟨w,hwU,(mem_neighborFinset H _ _).mp hadj,
      le_of_not_gt (fun h => hb (Finset.mem_filter.mpr ⟨hwU,h⟩)),hn⟩
  have pick (v) (xs : List V) (l : xs.length < (N v).card) :
      ∃ w ∈ U, H.Adj v w ∧ w ∉ xs := by
    obtain ⟨w,hw,hn⟩ := fresh (N v) xs l
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hw
    exact ⟨w,hb,(mem_neighborFinset H _ _).mp ha,hn⟩
  change (N x).card = 6 at dx
  obtain ⟨p,hp,xp,dp,_⟩ := nextGood x (by omega) [] (by decide)
  obtain ⟨q,hq,pq,dq,nq⟩ := nextGood p dp [x] (by simp)
  obtain ⟨r,hr,qr,dr,nr⟩ := nextGood q dq [p,x] (by simp)
  obtain ⟨s,hs,rs,ns⟩ := pick r [q,p,x] (by change 3 < _; omega)
  obtain ⟨u,hu',xu,nu⟩ := pick x [s,r,q,p] (by simp [dx])
  obtain ⟨v,hv,xv,nv⟩ := pick x [u,s,r,q,p] (by simp [dx])
  obtain ⟨y,hy,ny⟩ := fresh U [v,u,s,r,q,p,x] (by simp [hU])
  obtain ⟨z,hz,nz⟩ := fresh U [y,v,u,s,r,q,p,x] (by simp [hU])
  obtain ⟨i,hi,_,ui,iy⟩ := bridge H U hU hu cap u y hu' hy x
  obtain ⟨j,hj,ji,vj,jz⟩ := bridge H U hU hu cap v z hv hz i
  have hiL : i ∉ [z,y,v,u,s,r,q,p,x] := by
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  have hjL : j ∉ [i,z,y,v,u,s,r,q,p,x] := by
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  let W := [j,i,z,y,v,u,s,r,q,p,x]
  have nodup : W.Nodup := by
    simp only [W,List.nodup_cons,hjL,hiL,nz,ny]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nv nu ns nr nq ⊢
    have := xv.ne.symm
    have := xu.ne.symm
    have := rs.ne.symm
    have := qr.ne.symm
    have := pq.ne.symm
    have := xp.ne.symm
    simp only [List.nodup_nil,and_true]
    tauto
  let F (a : Fin 11) := W[a.val]'(show a.val < 11 from a.isLt)
  have fi : Function.Injective F := by
    intro a b e
    unfold F at e
    exact Fin.ext ((List.Nodup.getElem_inj_iff nodup).mp e)
  let A : Fin 4 → Fin 11 := ![10,5,1,3]
  let B' : Fin 4 → Fin 11 := ![10,4,0,2]
  let C : Fin 5 → Fin 11 := ![10,9,8,7,6]
  refine Order25Spiders.embed_spider_of_parents_in_L (k := 14)
    (by decide) (by decide) (by decide) le_rfl (by decide) H U hu T hT D
    (F ∘ A) (F ∘ B') (F ∘ C) (by exact hy) (by exact hz) (by exact hs)
    (fi.comp ?_) (fi.comp ?_) (fi.comp ?_) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
  · unfold A Function.Injective; decide +kernel
  · unfold B' Function.Injective; decide +kernel
  · unfold C Function.Injective; decide +kernel
  · exact fun a b ha hb => fi.ne
      ((by unfold A B'; decide +kernel : ∀ a b, 0 < (a : Fin 4).val → 0 < (b : Fin 4).val → A a ≠ B' b) a b ha hb)
  · exact fun a b ha hb => fi.ne
      ((by unfold A C; decide +kernel : ∀ a b, 0 < (a : Fin 4).val → 0 < (b : Fin 5).val → A a ≠ C b) a b ha hb)
  · exact fun a b ha hb => fi.ne
      ((by unfold B' C; decide +kernel : ∀ a b, 0 < (a : Fin 4).val → 0 < (b : Fin 5).val → B' a ≠ C b) a b ha hb)
  · intro l
    fin_cases l
    · exact xu
    · exact ui
    · exact iy
  · intro l
    fin_cases l
    · exact xv
    · exact vj
    · exact jz
  · intro l
    fin_cases l
    · exact xp
    · exact pq
    · exact qr
    · exact rs

theorem erdos_580_fc_three_leaves {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 3) : T.IsContained G := by
  by_contra hf
  have h := three_of_missing G hG hn T hT hf hr
  have hk := h.1
  rw [hk] at h
  obtain ⟨_,⟨D⟩,H,U,hU,hu,_,hnH,he,_,cap⟩ := h
  exact hnH (embed445 H U hU hu he cap T hT D)

/-- The only remaining leaf counts for order fourteen are four and five. -/
theorem remaining {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hm : m ≤ 14) (hs : 2*m ≤ n) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hf : ¬T.IsContained G) :
    m = 14 ∧ ((28 ≤ n ∧ n ≤ 33 ∧ (Finset.univ.filter (fun v => T.degree v ≤ 1)).card = 4) ∨
      (28 ≤ n ∧ n ≤ 29 ∧ (Finset.univ.filter (fun v => T.degree v ≤ 1)).card = 5)) := by
  by_cases h : m ≤ 13
  · exact (hf (Order27.erdos_580_fc_tree_le_13 G hG h hs T hT)).elim
  have : m = 14 := by omega
  subst m
  have heq : Finset.univ.filter (fun v => T.degree v ≤ 1) = (internal T)ᶜ := by
    ext; simp [internal]
  rw [heq]
  have h3 : (internal T)ᶜ.card ≠ 3 := fun hr => hf (erdos_580_fc_three_leaves G hG (by omega) T hT hr)
  obtain ⟨_,_,_,_,_,_,_,_,_,res⟩ := residual_of_missing G hG (by omega) T hT hf
  unfold Residual at res
  omega

end Erdos580.Order14
