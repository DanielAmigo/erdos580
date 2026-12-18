import Erdos580.TreeCatalogData

open SimpleGraph Erdos580.Order13 Erdos580.Order28 Erdos580.TreeCatalog
open Erdos580.Order28Cover Erdos580.Order26Cover
open scoped Classical
namespace Erdos580.Order26

private lemma core_size {T : SimpleGraph (Fin 13)} (hr : (internal T)ᶜ.card = 4) :
    Fintype.card (internal T : Set (Fin 13)) = 9 := by
  have hh := Finset.card_compl_add_card (internal T)
  rw [Fintype.card_fin] at hh
  simpa using (show (internal T).card = 9 by omega)

private noncomputable def labels {T : SimpleGraph (Fin 13)} (hr : (internal T)ᶜ.card = 4)
    {p : Pattern} (hp : p.size = 9) (φ : (core T).Copy p.graph) :
    ↥(internal T : Set (Fin 13)) ≃ Fin p.size :=
  Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨φ.injective,by rw [core_size hr,Fintype.card_fin,hp]⟩)

theorem at_most_four (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) (p : Pattern) (hp : p.size = 9)
    (hc : (core T).IsContained p.graph) : (ends p).card ≤ 4 := by
  obtain ⟨φ⟩ := hc
  let e := labels hr hp φ
  obtain ⟨s,hs⟩ := Infinite.tree_bipartition T hT
  let L (b : Bool) := (part T s b).filter (fun v => (core T).degree v ≤ 1)
  have sub : ends p ⊆ (L true ∪ L false).image e := by
    intro i hi
    have hv : (core T).degree (e.symm i) ≤ 1 :=
      degree_le φ (show e (e.symm i) ∈ ends p by simpa)
    refine Finset.mem_image.mpr ⟨e.symm i,?_,e.apply_symm_apply _⟩
    cases h : s (e.symm i).val <;> simp [L,part,h,hv]
  have h1 : (L true).card ≤ ((internal T)ᶜ.filter (fun v => s v = false)).card :=
    part_leaves T hT s hs true
  have h2 : (L false).card ≤ ((internal T)ᶜ.filter (fun v => s v = true)).card :=
    part_leaves T hT s hs false
  have h3 := Quadratic.color_partition (internal T)ᶜ s
  exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans
    ((Finset.card_union_le _ _).trans (by omega))

set_option maxHeartbeats 800000 in
/-- Transport a coloring of the pattern to the internal tree, then color
each removed leaf opposite its parent. Four ends of one color force the
original leaves to have the other color. -/
theorem forced_color (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) (p : Pattern) (hp : p.size = 9)
    (hc : (core T).IsContained p.graph) (c : Fin p.size → Bool)
    (hedge : ∀ a ∈ p.edges, c a.1 ≠ c a.2)
    (hleaves : ((ends p).filter (fun i => c i = true)).card = 4) :
    ∃ s : Fin 13 → Bool, (∀ u v, T.Adj u v → s u ≠ s v) ∧
      ((internal T)ᶜ.filter (fun v => s v = false)).card = 4 ∧
      (side s true).card = (Finset.univ.filter (fun i => c i = true)).card := by
  obtain ⟨φ⟩ := hc
  let e := labels hr hp φ
  let K := internal T
  obtain ⟨_,_,⟨parent,hpar,hleaf⟩,_⟩ := Infinite.tree_internal_core_props (by decide) T hT
  let s (v : Fin 13) := if h : v ∈ K then c (e ⟨v,h⟩)
    else !(c (e ⟨parent v,hpar v h⟩))
  have si (v : (K : Set (Fin 13))) : s v.val = c (e v) := by
    simp only [s,dif_pos (show v.val ∈ K from v.property)]
    rfl
  have out (u v) (hu : u ∉ K) (had : T.Adj u v) : s u ≠ s v := by
    rw [hleaf u hu v had]
    have h : parent u ∈ K := hpar u hu
    simp [s,hu,h]
  have hs : ∀ u v, T.Adj u v → s u ≠ s v := by
    intro u v had
    by_cases hu : u ∈ K
    · by_cases hv : v ∈ K
      · rw [si ⟨u,hu⟩,si ⟨v,hv⟩]
        have he : p.graph.Adj (e ⟨u,hu⟩) (e ⟨v,hv⟩) :=
          φ.toHom.map_adj (show (core T).Adj ⟨u,hu⟩ ⟨v,hv⟩ from had)
        rcases he.2 with he | he
        · exact hedge _ he
        · exact (hedge _ he).symm
      · exact (out v u hv had.symm).symm
    · exact out u v hu had
  have sub : (ends p).filter (fun i => c i = true) ⊆
      ((part T s true).filter (fun v => (core T).degree v ≤ 1)).image e := by
    intro i hi
    obtain ⟨hi,hc'⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_image.mpr ⟨e.symm i,Finset.mem_filter.mpr ⟨?_,?_⟩,e.apply_symm_apply _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [si,e.apply_symm_apply,hc']⟩
    · exact degree_le φ (show e (e.symm i) ∈ ends p by simpa)
  have hfalse : ((internal T)ᶜ.filter (fun v => s v = false)).card = 4 := by
    have hle := ((Finset.card_le_card sub).trans Finset.card_image_le).trans (part_leaves T hT s hs true)
    rw [hleaves] at hle
    exact Nat.le_antisymm ((Finset.card_filter_le _ _).trans hr.le) hle
  refine ⟨s,hs,hfalse,?_⟩
  have hcol := Quadratic.color_partition (internal T)ᶜ s
  have hpart := part_size T s true
  have hcard : (part T s true).card = (Finset.univ.filter (fun i => c i = true)).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ (fun _ _ _ _ he => e.injective he) ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(si v).symm.trans (Finset.mem_filter.mp hv).2⟩
    · intro i hi
      refine ⟨e.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply _⟩
      rw [si,e.apply_symm_apply]
      exact (Finset.mem_filter.mp hi).2
  omega

set_option maxHeartbeats 1500000 in
theorem classify_four (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) : FourPattern T := by
  obtain ⟨_,_,_,ht⟩ := Infinite.tree_internal_core_props (by decide) T hT
  have hn : (internal T).Nonempty := by
    have : (internal T).card = 9 := by simpa using core_size hr
    exact Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,hc⟩ := complete9 (core T) (ht hn) (core_size hr)
  simp only [level9,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ((rfl | h | h) | rfl | rfl) | h
  · left
    left
    refine hc.trans ?_
    apply embed_graphOfEdges id Function.injective_id
    have he : ∀ a ∈ Label.line, a.1.val + 1 = a.2.val := by decide +kernel
    exact fun a ha => pathGraph_adj.mpr (.inl (he a ha))
  · exact Or.inl (Or.inr ⟨p,List.mem_append.mpr (Or.inl h),hc⟩)
  · exact Or.inl (Or.inr ⟨p,List.mem_append.mpr (Or.inr h),hc⟩)
  · let c : Fin 9 → Bool := ![true,false,true,true,false,true,false,true,true]
    obtain ⟨s,hs,hb,_⟩ := forced_color T hT hr N4 rfl hc c
      (by unfold c; decide +kernel) (by unfold c; decide +kernel)
    exact Or.inr ⟨s,hs,hb,Or.inl hc⟩
  · let c : Fin 9 → Bool := ![false,true,false,false,false,true,true,true,true]
    obtain ⟨s,hs,hb,he⟩ := forced_color T hT hr N10 rfl hc c
      (by unfold c; decide +kernel) (by unfold c; decide +kernel)
    exact Or.inr ⟨s,hs,hb,Or.inr ⟨he.trans (by unfold c; decide +kernel),hc⟩⟩
  · obtain ⟨h9,h5⟩ := of_decide_eq_true (List.all_eq_true.mp rejected_many p h)
    exact False.elim (Nat.not_lt_of_le (at_most_four T hT hr p h9 hc) h5)

theorem erdos_580_fc_four_leaves {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) : T.IsContained G :=
  erdos_580_fc_four_pattern G hG hn T hT hr (classify_four T hT hr)

/-- A missing tree through order 13 must have three long arms and
must occur in a host of order 26 or 27. -/
theorem remaining_spiders {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (hm : m ≤ 13) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hf : ¬T.IsContained G) :
    n / 2 = 13 ∧ m = 13 ∧ ∃ a b d : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ a+b+d = 12 ∧
      Nonempty (Spiders.SpiderDecomp T a b d) := by
  have hn' : n < 28 := by
    by_contra! h
    exact hf (Order28.erdos_580_fc_tree_le_13 G hG h hm T hT)
  have hm' : m = 13 := by
    by_contra h
    exact hf (Quadratic.erdos_580_fc_tree_le_12 G hG (by omega) (by omega) T hT)
  subst m
  refine ⟨by omega,rfl,long_arms_of_missing G hG hn T hT hf ?_⟩
  have h3 : 3 ≤ (internal T)ᶜ.card := by
    by_contra! h
    exact hf (erdos_580_fc_order13 G hG hn T hT (Or.inr (by omega)))
  have h5 : (internal T)ᶜ.card < 5 := by
    by_contra! h
    apply hf
    apply erdos_580_fc_five_leaves G hG hn T hT
    simpa [internal] using h
  have h4 : (internal T)ᶜ.card ≠ 4 := fun h => hf (erdos_580_fc_four_leaves G hG hn T hT h)
  omega

end Erdos580.Order26
