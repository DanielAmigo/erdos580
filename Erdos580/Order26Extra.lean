import Erdos580.Order26Bicore

open SimpleGraph Erdos580.Bipartite Erdos580.Order13 Erdos580.Order28
open scoped Classical
namespace Erdos580.Order26

set_option maxHeartbeats 1000000 in
/-- A single extra vertex of degree ten may be used for a balanced core.
Its leaf children, at most two, are placed before all other leaves. -/
theorem extra_vertex (H : SimpleGraph Host) (U : Finset Host)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (y₀ : Host) (hy : 10 ≤ (H.neighborFinset y₀).card)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (s : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hr : (internal T)ᶜ.card = 4)
    (hb : ((internal T)ᶜ.filter (fun v => s v = false)).card = 2)
    (hc : (core T).IsContained (H.induce (↑(insert y₀ U : Finset Host) : Set Host))) :
    T.IsContained H := by
  let K := internal T
  have hk : K.card = 9 := by
    have hh := Finset.card_compl_add_card K
    rw [Fintype.card_fin] at hh
    change Kᶜ.card = 4 at hr
    omega
  obtain ⟨_,_,⟨parent,hpar,hleaf⟩,_⟩ := Infinite.tree_internal_core_props (by decide) T hT
  obtain ⟨ψ⟩ := hc
  let f (v : (K : Set (Fin 13))) := (ψ v).val
  have fi : Function.Injective f := Subtype.val_injective.comp ψ.injective
  let g (v : Fin 13) := if h : v ∈ K then f ⟨v,h⟩ else (0 : Host)
  have gi : Set.InjOn g K := by
    intro x hx y hy he
    change x ∈ K at hx
    change y ∈ K at hy
    simp only [g,dif_pos hx,dif_pos hy] at he
    exact congrArg Subtype.val (fi he)
  let D := Kᶜ.filter (fun w => g (parent w) = y₀)
  let N (w : Fin 13) := H.neighborFinset (g (parent w)) \ K.image g
  have hn : ∀ w ∈ D, D.card ≤ (N w).card := by
    intro w hw
    obtain ⟨hw',hwy⟩ := Finset.mem_filter.mp hw
    have hpw : parent w ∈ K := hpar w (Finset.mem_compl.mp hw')
    have sub : D ⊆ Kᶜ.filter (fun x => s x = !s (parent w)) := by
      intro x hx
      obtain ⟨hx',hxy⟩ := Finset.mem_filter.mp hx
      have hpx : parent x = parent w :=
        gi (hpar x (Finset.mem_compl.mp hx')) hpw (hxy.trans hwy.symm)
      obtain ⟨z,hz⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x
      rw [hleaf x (Finset.mem_compl.mp hx') z hz,hpx] at hz
      have hne := hs x (parent w) hz
      exact Finset.mem_filter.mpr ⟨hx',by
        exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ hne⟩
    have hd : D.card ≤ 2 := by
      have hcol := Quadratic.color_partition Kᶜ s
      change Kᶜ.card = 4 at hr
      change (Kᶜ.filter (fun v => s v = false)).card = 2 at hb
      apply (Finset.card_le_card sub).trans
      cases h : (!s (parent w)) <;> omega
    have hmem : y₀ ∈ K.image g := Finset.mem_image.mpr ⟨parent w,hpw,hwy⟩
    have hlt : (H.neighborFinset y₀ ∩ K.image g).card < (K.image g).card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun he => by
        have hbad : y₀ ∈ H.neighborFinset y₀ ∩ K.image g := he.symm ▸ hmem
        exact H.loopless.irrefl y₀ ((mem_neighborFinset H _ _).mp (Finset.mem_inter.mp hbad).1)⟩
    have hle : (K.image g).card ≤ K.card := Finset.card_image_le
    have := Finset.card_sdiff_add_card_inter (H.neighborFinset y₀) (K.image g)
    unfold N
    rw [hwy]
    omega
  obtain ⟨z,zi,zn⟩ := assign D N hn
  let φ (v : Fin 13) := if v ∈ K then g v else z v
  have sideD (v) (hv : v ∈ K ∪ D) (hne : v ∉ K) : v ∈ D :=
    (Finset.mem_union.mp hv).resolve_left hne
  have avoid (v) (hv : v ∈ D) (u) (hu' : u ∈ K) : z v ≠ g u :=
    fun he => (Finset.mem_sdiff.mp (zn v hv)).2 (Finset.mem_image.mpr ⟨u,hu',he.symm⟩)
  have adj (w) (hw : w ∈ K ∪ D) (hnw : w ∉ K) (v) (he : T.Adj w v) :
      H.Adj (φ w) (φ v) := by
    rw [hleaf w hnw v he]
    simp only [φ,if_neg hnw,if_pos (show parent w ∈ K from hpar w hnw)]
    exact ((mem_neighborFinset H _ _).mp
      (Finset.mem_sdiff.mp (zn w (sideD w hw hnw))).1).symm
  have out (w) (hw : w ∉ K ∪ D) : w ∉ K := fun h => hw (Finset.mem_union_left _ h)
  refine Diam5.extend_embedding_leaves T H (K ∪ D) parent
    (fun w hw => Finset.mem_union_left _ (hpar w (out w hw)))
    (fun w hw => hleaf w (out w hw)) φ ?_ ?_ ?_
  · intro x hx y hy he
    unfold φ at he
    split at he <;> split at he
    · exact gi (by assumption) (by assumption) he
    · exact False.elim (avoid y (sideD y hy (by assumption)) x (by assumption) he.symm)
    · exact False.elim (avoid x (sideD x hx (by assumption)) y (by assumption) he)
    · exact zi (sideD x hx (by assumption)) (sideD y hy (by assumption)) he
  · intro x hx y hy he
    by_cases h : x ∈ K
    · by_cases h' : y ∈ K
      · simp only [φ,if_pos h,if_pos h',g,dif_pos h,dif_pos h']
        exact ψ.toHom.map_adj (show (core T).Adj ⟨x,h⟩ ⟨y,h'⟩ from he)
      · exact (adj y hy h' x he.symm).symm
    · exact adj x hx h y he
  · intro w hw
    have hpw : parent w ∈ K := hpar w (out w hw)
    have hg : g (parent w) ∈ insert y₀ U := by
      simp only [g,dif_pos hpw]
      exact (ψ ⟨parent w,hpw⟩).property
    have hne : g (parent w) ≠ y₀ := fun h => hw (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (out w hw),h⟩))
    unfold φ
    rw [if_pos hpw,hu _ ((Finset.mem_insert.mp hg).resolve_left hne)]
    decide

/-- Adding a vertex counts its neighbors in the old set exactly once. -/
lemma add_edges (H : SimpleGraph Host) (U : Finset Host) (y : Host) (hy : y ∉ U) :
    (H.induce (↑(insert y U : Finset Host) : Set Host)).edgeSet.ncard =
      (H.induce (U : Set Host)).edgeSet.ncard + (H.neighborFinset y ∩ U).card := by
  let W := insert y U
  have hw : y ∈ W := Finset.mem_insert_self _ _
  have he : W.erase y = U := Finset.erase_insert hy
  have hn : H.neighborFinset y ∩ W = H.neighborFinset y ∩ U := by
    ext x
    by_cases h : x = y
    · subst x; simp [mem_neighborFinset]
    · simp [W]
  have h := Kopylov.inducedDoubleEdges_erase H W hw
  rw [he,hn] at h
  have h1 : Kopylov.inducedDoubleEdges H W = 2*(H.induce (W : Set Host)).edgeSet.ncard :=
    sum_internal_deg_eq_twice_edges H W
  have h2 : Kopylov.inducedDoubleEdges H U = 2*(H.induce (U : Set Host)).edgeSet.ncard :=
    sum_internal_deg_eq_twice_edges H U
  rw [h1,h2] at h
  change (H.induce (W : Set Host)).edgeSet.ncard = _
  omega

end Erdos580.Order26
