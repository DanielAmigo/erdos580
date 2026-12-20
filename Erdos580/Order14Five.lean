import Erdos580.Order14

/-!
For five leaves the internal tree has nine vertices. We can embed it
across a cut, in a dense thirteen-vertex subset of the high side, or
after exchanging a high vertex for two vertices across the cut.
-/

open SimpleGraph Erdos580.Bipartite
open scoped Classical
namespace Erdos580.Order14

abbrev Host := Fin (2*14)
noncomputable abbrev core (T : SimpleGraph (Fin 14)) := T.induce (internal T : Set _)

noncomputable def eligible (H : SimpleGraph Host) (U : Finset Host) (p : ℕ) :=
  Uᶜ.filter fun v => p ≤ (H.neighborFinset v ∩ U).card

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

noncomputable abbrev part (T : SimpleGraph (Fin 14)) (s : Fin 14 → Bool) (b : Bool) :=
  Finset.univ.filter (fun v : ↥(internal T : Set _) => s v.val = b)

lemma part_size (T : SimpleGraph (Fin 14)) (s : Fin 14 → Bool) (b : Bool) :
    (part T s b).card + ((internal T)ᶜ.filter (fun x => s x = b)).card = (side s b).card := by
  have he : (part T s b).card = (side s b ∩ internal T).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,v.2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      obtain ⟨h,h'⟩ := Finset.mem_inter.mp hx
      exact ⟨⟨x,h'⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,rfl⟩
  have hd : (internal T)ᶜ.filter (fun x => s x = b) = side s b \ internal T := by
    ext; simp [side,and_comm]
  rw [he,hd,add_comm,Finset.card_sdiff_add_card_inter]

/-- First assign the leaves whose parents lie outside the high set.
All other leaves can be added greedily. -/
private theorem restore (H : SimpleGraph Host) (U : Finset Host)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14)
    (T : SimpleGraph (Fin 14)) (K : Finset (Fin 14)) (parent : Fin 14 → Fin 14)
    (hpar : ∀ w ∉ K, parent w ∈ K) (hleaf : ∀ w ∉ K, ∀ z, T.Adj w z → z = parent w)
    (g : Fin 14 → Host) (gi : Set.InjOn g K)
    (ge : ∀ x ∈ K, ∀ y ∈ K, T.Adj x y → H.Adj (g x) (g y))
    (D : Finset (Fin 14)) (good : ∀ w ∉ K ∪ D, g (parent w) ∈ U)
    (z : Fin 14 → Host) (zi : Set.InjOn z D)
    (zn : ∀ w ∈ D, z w ∈ H.neighborFinset (g (parent w)) \ K.image g) :
    T.IsContained H := by
  let φ (v : Fin 14) := if v ∈ K then g v else z v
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
      · simp only [φ,if_pos h,if_pos h']
        exact ge x h y h' he
      · exact (adj y hy h' x he.symm).symm
    · exact adj x hx h y he
  · intro w hw
    have hpw : parent w ∈ K := hpar w (out w hw)
    unfold φ
    rw [if_pos hpw,hu _ (good w hw)]
    decide

set_option maxHeartbeats 1400000 in
/-- Embed the internal tree across the cut. Restore true leaves inside U first,
then use the high degree in the whole host to restore false leaves. -/
theorem no_core (H : SimpleGraph Host) (U : Finset Host)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14)
    (T : SimpleGraph (Fin 14)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 14 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    {p a b : ℕ} (hp : (side s true).card = p)
    (ha : (part T s true).card = a+1) (hb : (part T s false).card = b+1) :
    ¬HasBicore H U (eligible H U p) a b := by
  rintro ⟨A,B,hA,hB,hac,hbc,hdegA,hdegB⟩
  let K := internal T
  let D := Kᶜ.filter (fun v => s v = true)
  have hD : a+1+D.card = p := by
    have := part_size T s true
    rw [ha,hp] at this
    exact this
  have hb' : B ⊆ Uᶜ := hB.trans (Finset.filter_subset _ _)
  have hd : Disjoint A B := Disjoint.mono hA hb' disjoint_compl_right
  obtain ⟨_,_,⟨parent,hpar,hleaf⟩,ht⟩ := Infinite.tree_internal_core_props (by decide) T hT
  have hne : K.Nonempty := by
    obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < (part T s true).card by omega)
    exact ⟨v.val,v.property⟩
  obtain ⟨f,fi,fe,fc⟩ := embed_bipartite_tree_in_bicore H A B hd (a+1) (b+1)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hdegA hdegB
    _ (K : Set (Fin 14)) (core T) (ht hne) rfl
    (by simpa using Finset.card_pos.mpr hne)
    (fun v => s v.val) (fun u v h => hs _ _ h) ha.le hb.le
  let g (v : Fin 14) := if h : v ∈ K then f ⟨v,h⟩ else (0 : Host)
  have gi : Set.InjOn g K := by
    intro x hx y hy he
    change x ∈ K at hx
    change y ∈ K at hy
    simp only [g,dif_pos hx,dif_pos hy] at he
    exact congrArg Subtype.val (fi he)
  have ga (v) (hv : v ∈ K) (h : s v = true) : g v ∈ U := by
    simp only [g,dif_pos hv]
    exact hA ((fc ⟨v,hv⟩).1 h)
  have gb (v) (hv : v ∈ K) (h : s v = false) : g v ∈ eligible H U p := by
    simp only [g,dif_pos hv]
    exact hB ((fc ⟨v,hv⟩).2 h)
  have opp (w) (hw : w ∉ K) : s w ≠ s (parent w) := by
    obtain ⟨z,hz⟩ := hT.connected.preconnected.exists_adj_of_nontrivial w
    rw [hleaf w hw z hz] at hz
    exact hs _ _ hz
  have used : (U ∩ K.image g).card ≤ a+1 := by
    rw [← ha]
    have sub : U ∩ K.image g ⊆ (part T s true).image f := by
      intro v hv
      obtain ⟨hu',hg⟩ := Finset.mem_inter.mp hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
      have ht' : s z = true := by
        cases hh : s z
        · exact False.elim (Finset.mem_compl.mp (Finset.mem_filter.mp (gb z hz hh)).1 hu')
        · rfl
      exact Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩,
        by simp [g,hz]⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  let N (w : Fin 14) := (H.neighborFinset (g (parent w)) ∩ U) \ K.image g
  have hn : ∀ w ∈ D, D.card ≤ (N w).card := by
    intro w hw
    obtain ⟨hw',hw''⟩ := Finset.mem_filter.mp hw
    have ho := opp w (Finset.mem_compl.mp hw')
    rw [hw''] at ho
    have hdeg := (Finset.mem_filter.mp (gb _ (hpar w (Finset.mem_compl.mp hw'))
      (by exact Bool.eq_false_of_not_eq_true (Ne.symm ho)))).2
    let M := H.neighborFinset (g (parent w)) ∩ U
    have hle : (M ∩ K.image g).card ≤ a+1 :=
      (Finset.card_le_card (Finset.inter_subset_inter (Finset.inter_subset_right) (Finset.Subset.refl _))).trans used
    have eq := Finset.card_sdiff_add_card_inter M (K.image g)
    change p ≤ M.card at hdeg
    change D.card ≤ (M \ K.image g).card
    omega
  obtain ⟨z,zi,zn⟩ := Order26.assign D N hn
  apply hf
  refine restore H U hu T K parent hpar hleaf g gi ?_ D ?_ z zi ?_
  · intro x hx y hy he
    simp only [g,dif_pos hx,dif_pos hy]
    exact fe ⟨x,hx⟩ ⟨y,hy⟩ he
  · intro w hw
    have out : w ∉ K := fun h => hw (Finset.mem_union_left _ h)
    have hwt : s w ≠ true := fun h => hw (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr out,h⟩))
    have hh := opp w out
    rw [Bool.eq_false_of_not_eq_true hwt] at hh
    exact ga _ (hpar w out) (Bool.eq_true_of_not_eq_false (Ne.symm hh))
  · intro w hw
    obtain ⟨ha',hb'⟩ := Finset.mem_sdiff.mp (zn w hw)
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha').1,hb'⟩

/-- Apply rectangular peeling only to vertices with enough neighbors to
restore the leaves. Charge each omitted vertex at most p-1 edges. -/
lemma eligible_bound (H : SimpleGraph Host) (U : Finset Host) (hu : U.card = 14)
    {p a b : ℕ} (ha : a ≤ 14) (hn : ¬HasBicore H U (eligible H U p) a b) :
    let d := (eligible H U p).card
    d < b ∨ cutEdges H U Uᶜ + a*b ≤ b*14 + a*d + (p-1)*(14-d) := by
  let E := eligible H U p
  by_cases hb : E.card < b
  · exact Or.inl hb
  right
  have hp := rectangular_peeling H U E a b (by omega) (by omega) hn
  rw [hu,cutEdges_symm] at hp
  have sub : E ⊆ Uᶜ := Finset.filter_subset _ _
  have hs : Uᶜ.card = 14 := by
    have := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at this
    omega
  have small : cutEdges H (Uᶜ \ E) U ≤ ∑ _v ∈ Uᶜ \ E, (p-1) := by
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hv
    have : ¬p ≤ (H.neighborFinset v ∩ U).card :=
      fun hdeg => h' (Finset.mem_filter.mpr ⟨h,hdeg⟩)
    omega
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub,hs,mul_comm _ (p-1)] at small
  have sum : cutEdges H (Uᶜ \ E) U + cutEdges H E U = cutEdges H Uᶜ U :=
    Finset.sum_sdiff sub
  rw [cutEdges_symm H U Uᶜ]
  change cutEdges H Uᶜ U + a*b ≤ b*14 + a*E.card + (p-1)*(14-E.card)
  omega


private lemma nine {T : SimpleGraph (Fin 14)} (hr : (internal T)ᶜ.card = 5) :
    (internal T).card = 9 := by
  have := Finset.card_compl_add_card (internal T)
  rw [Fintype.card_fin] at this
  omega

private lemma force_core (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 5) (H : SimpleGraph Host) (W : Finset Host)
    (hw : W.card = 15) (he : 53 ≤ (H.induce (W : Set _)).edgeSet.ncard) :
    ∃ g : Fin 14 → Host, Set.InjOn g (internal T) ∧
      (∀ x ∈ internal T, ∀ y ∈ internal T, T.Adj x y → H.Adj (g x) (g y)) ∧
      ∀ x ∈ internal T, g x ∈ W := by
  let K := internal T
  have hk : K.card = 9 := nine hr
  have ht : (core T).IsTree := (Infinite.tree_internal_core_props (by decide) T hT).2.2.2
    (Finset.card_pos.mp (by change 0 < K.card; omega))
  have hk' : Fintype.card (K : Set (Fin 14)) = 9 := by simp [hk]
  have hw' : Fintype.card (W : Set Host) = 15 := by simp [hw]
  have hc : (core T).IsContained (H.induce (W : Set _)) := by
    by_contra hn
    have hh := Erdos548.tree_free_edge_bound (core T) ht (by rw [hk']; decide)
      _ (by rw [hw']; decide) hn
    rw [hk',hw'] at hh
    omega
  obtain ⟨ψ⟩ := hc
  let g (v : Fin 14) := if h : v ∈ K then (ψ ⟨v,h⟩).val else (0 : Host)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx y hy he
    change x ∈ K at hx
    change y ∈ K at hy
    simp only [g,dif_pos hx,dif_pos hy] at he
    exact congrArg Subtype.val (ψ.injective (Subtype.ext he))
  · intro x hx y hy h
    simp only [g,show x ∈ K from hx,show y ∈ K from hy,↓reduceDIte]
    exact ψ.toHom.map_adj (show (core T).Adj ⟨x,hx⟩ ⟨y,hy⟩ from h)
  · intro x hx
    simp only [g,show x ∈ K from hx,↓reduceDIte]
    exact (ψ ⟨x,hx⟩).property

set_option maxHeartbeats 900000 in
/-- Each different leaf parent after the first lowers the necessary
degree of the extra vertex by one. -/
theorem column_cap (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14)
    (he : 44 ≤ (H.induce (U : Set _)).edgeSet.ncard)
    (T : SimpleGraph (Fin 14)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (hr : (internal T)ᶜ.card = 5) (parent : Fin 14 → Fin 14)
    (hpar : ∀ w ∉ internal T, parent w ∈ internal T)
    (hleaf : ∀ w ∉ internal T, ∀ z, T.Adj w z → z = parent w)
    (y : Host) (hy : y ∈ Uᶜ) :
    (H.neighborFinset y ∩ U).card + ((internal T)ᶜ.image parent).card ≤ 13 := by
  let K := internal T
  have hk : K.card = 9 := nine hr
  change Kᶜ.card = 5 at hr
  change _ + (Kᶜ.image parent).card ≤ 13
  by_contra! h
  have h5 : (Kᶜ.image parent).card ≤ 5 := Finset.card_image_le.trans hr.le
  have hn := Finset.mem_compl.mp hy
  obtain ⟨g,gi,ge,gw⟩ := force_core T hT hr H (insert y U) (by simp [hn,hU])
    (by rw [add_edges H U y hn]; omega)
  let D := Kᶜ.filter fun w => g (parent w) = y
  let N (w : Fin 14) := H.neighborFinset (g (parent w)) \ K.image g
  have room : ∀ w ∈ D, D.card ≤ (N w).card := by
    intro w hw
    obtain ⟨hw',hwy⟩ := Finset.mem_filter.mp hw
    have hpw := hpar w (Finset.mem_compl.mp hw')
    have sub : Kᶜ.image parent ⊆ insert (parent w) ((Kᶜ \ D).image parent) := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      by_cases hd : v ∈ D
      · exact Finset.mem_insert.mpr (.inl (gi (hpar v (Finset.mem_compl.mp hv)) hpw
          ((Finset.mem_filter.mp hd).2.trans hwy.symm)))
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,hd⟩,rfl⟩)
    have hcard := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have hrest := Finset.card_image_le (s := Kᶜ \ D) (f := parent)
    have hdiff := Finset.card_sdiff_add_card_eq_card (show D ⊆ Kᶜ from Finset.filter_subset _ _)
    have hy' : y ∈ K.image g := Finset.mem_image.mpr ⟨parent w,hpw,hwy⟩
    have hsub : H.neighborFinset y ∩ K.image g ⊆ (K.image g).erase y := by
      intro x hx
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_erase.mpr ⟨((mem_neighborFinset H y x).mp ha).ne.symm,hb⟩
    have hl := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hy',Finset.card_image_of_injOn gi,nine hr] at hl
    have hd := Finset.card_sdiff_add_card_inter (H.neighborFinset y) (K.image g)
    have hydeg : (H.neighborFinset y ∩ U).card ≤ (H.neighborFinset y).card :=
      Finset.card_le_card Finset.inter_subset_left
    unfold N
    rw [hwy]
    omega
  obtain ⟨z,zi,zn⟩ := Order26.assign D N room
  apply hf
  refine restore H U hu T K parent hpar hleaf g gi ge D ?_ z zi zn
  intro w hw
  obtain ⟨hk',hd⟩ := not_or.mp (mt Finset.mem_union.mpr hw)
  exact (Finset.mem_insert.mp (gw _ (hpar w hk'))).resolve_left
    (fun h => hd (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk',h⟩))

private lemma count_columns (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (p d : ℕ) (hcap : ∀ y ∈ Uᶜ, (H.neighborFinset y ∩ U).card ≤ d) :
    let E := eligible H U p
    E.card ≤ 14 ∧ cutEdges H U Uᶜ ≤ (14-E.card)*(p-1) + E.card*d ∧
    (cutEdges H U Uᶜ = (14-E.card)*(p-1) + E.card*d →
      ∀ y ∈ E, (H.neighborFinset y ∩ U).card = d) := by
  let E := eligible H U p
  let f (y : Host) := (H.neighborFinset y ∩ U).card
  have hcomp : Uᶜ.card = 14 := by
    have := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at this
    omega
  have sub : E ⊆ Uᶜ := Finset.filter_subset _ _
  have small : ∑ y ∈ Uᶜ \ E, f y ≤ ∑ _y ∈ Uᶜ \ E, (p-1) := by
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hy
    have : ¬p ≤ f y := fun h => hn (Finset.mem_filter.mpr ⟨hc,h⟩)
    omega
  have bound (y) (hy : y ∈ E) : f y ≤ d := hcap y (sub hy)
  have large := Finset.sum_le_sum bound
  have eq : ∑ y ∈ Uᶜ \ E, f y + ∑ y ∈ E, f y = cutEdges H U Uᶜ := by
    rw [cutEdges_symm]
    exact Finset.sum_sdiff sub
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub,hcomp] at small
  rw [Finset.sum_const,smul_eq_mul] at large
  dsimp only
  refine ⟨(Finset.card_le_card sub).trans hcomp.le,add_le_add small large |>.trans' eq.ge,?_⟩
  intro ht y hy
  change f y = d
  by_contra hn
  have hh := Finset.sum_lt_sum bound ⟨y,hy,lt_of_le_of_ne (bound y hy) hn⟩
  rw [Finset.sum_const,smul_eq_mul] at hh
  change cutEdges H U Uᶜ = (14-E.card)*(p-1) + E.card*d at ht
  omega


/-- At least six columns attain degree eight in the last case. -/
def Tight (H : SimpleGraph Host) (U : Finset Host) : Prop :=
  (H.induce (U : Set _)).edgeSet.ncard = 49 ∧ 6 ≤ (eligible H U 8).card ∧
  (∀ y ∈ eligible H U 8, (H.neighborFinset y ∩ U).card = 8) ∧
  ¬HasBicore H U (eligible H U 7) 4 3

set_option maxHeartbeats 1200000 in
theorem five_bounds (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14)
    (T : SimpleGraph (Fin 14)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 14 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hr : (internal T)ᶜ.card = 5)
    (res : Residual 14 5 ((internal T)ᶜ.filter (fun v => s v = false)).card
      (side s true).card (H.induce (U : Set _)).edgeSet.ncard)
    (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 5)
    (cap : ∀ y ∈ Uᶜ, (H.neighborFinset y ∩ U).card + c ≤ 13) :
    45 ≤ (H.induce (U : Set _)).edgeSet.ncard ∧
    (4 ≤ c → ((internal T)ᶜ.filter (fun v => s v = false)).card = 3) ∧
    (c = 5 → Tight H U) := by
  have hh := normalized_handshake (k := 14) H U hU hu
  have hcol := Quadratic.color_partition (internal T)ᶜ s
  have hab : (side s true).card + (side s false).card = 14 := by
    simpa [side] using Quadratic.color_partition Finset.univ s
  have ht := part_size T s true
  have ht' := part_size T s false
  have hcase : (((internal T)ᶜ.filter (fun v => s v = false)).card = 3 ∧
      (side s true).card = 6 ∧ 45 ≤ (H.induce (U : Set _)).edgeSet.ncard) ∨
      (((internal T)ᶜ.filter (fun v => s v = false)).card = 3 ∧
      (side s true).card = 7 ∧ 44 ≤ (H.induce (U : Set _)).edgeSet.ncard) ∨
      (((internal T)ᶜ.filter (fun v => s v = false)).card = 4 ∧
      (side s true).card = 7 ∧ 48 ≤ (H.induce (U : Set _)).edgeSet.ncard) := by
    unfold Residual at res
    omega
  have top : (H.induce (U : Set _)).edgeSet.ncard ≤ 49 := by unfold Residual at res; omega
  clear res
  rcases hcase with ⟨hb,hp,he⟩|⟨hb,hp,he⟩|⟨hb,hp,he⟩
  · refine ⟨he,fun _ => hb,fun h => ?_⟩
    have hn := no_core H U hu T hT hf s hs hp (a := 3) (b := 4) (by omega) (by omega)
    have hcut := eligible_bound H U hU (by decide : 3 ≤ 14) hn
    obtain ⟨hd,hb',_⟩ := count_columns H U hU 6 8 (fun y hy => by have := cap y hy; omega)
    exfalso
    omega
  · have hn := no_core H U hu T hT hf s hs hp (a := 4) (b := 3) (by omega) (by omega)
    have hcut := eligible_bound H U hU (by decide : 4 ≤ 14) hn
    obtain ⟨hd,hb',_⟩ := count_columns H U hU 7 12 (fun y hy => by have := cap y hy; omega)
    refine ⟨by omega,fun _ => hb,fun h => ?_⟩
    have cap8 (y) (hy : y ∈ Uᶜ) : (H.neighborFinset y ∩ U).card ≤ 8 := by
      have := cap y hy
      omega
    obtain ⟨_,hl,_⟩ := count_columns H U hU 7 8 cap8
    have hc8 : cutEdges H Uᶜ U ≤ ∑ v ∈ Uᶜ, (6 +
        (if 7 ≤ (H.neighborFinset v ∩ U).card then 1 else 0) +
        (if 8 ≤ (H.neighborFinset v ∩ U).card then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro v hv
      have := cap8 v hv
      split_ifs <;> omega
    have hcomp : Uᶜ.card = 14 := by
      have := Finset.card_compl_add_card U
      rw [Fintype.card_fin] at this
      omega
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
      ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hcomp,cutEdges_symm] at hc8
    change cutEdges H U Uᶜ ≤ 14*6 + (eligible H U 7).card + (eligible H U 8).card at hc8
    exact ⟨by omega,by omega,fun y hy => le_antisymm (cap8 y (Finset.mem_filter.mp hy).1)
      (Finset.mem_filter.mp hy).2,hn⟩
  · have hsmall : c < 4 := by
      by_contra! h
      have hn := no_core H U hu T hT hf s hs hp (a := 5) (b := 2) (by omega) (by omega)
      have hcut := eligible_bound H U hU (by decide : 5 ≤ 14) hn
      obtain ⟨hd,hb',_⟩ := count_columns H U hU 7 9 (fun y hy => by have := cap y hy; omega)
      omega
    exact ⟨by omega,by omega,by omega⟩

private lemma tight_pair (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14) (tight : Tight H U) :
    ∃ x ∈ U, ∃ y ∈ Uᶜ, ∃ z ∈ Uᶜ, y ≠ z ∧ H.Adj y x ∧ H.Adj z x ∧
      (H.neighborFinset x ∩ U).card ≤ 10 ∧
      (H.neighborFinset y ∩ U).card = 8 ∧ (H.neighborFinset z ∩ U).card = 8 ∧
      9 ≤ ((H.neighborFinset y ∩ U) ∪ (H.neighborFinset z ∩ U)).card := by
  let E := eligible H U 8
  obtain ⟨_,hd,full,hn⟩ := tight
  have hcut : 48 ≤ cutEdges H U E := by
    rw [cutEdges_symm]
    have he : cutEdges H E U = ∑ _v ∈ E, 8 :=
      Finset.sum_congr rfl full
    rw [he,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 8 hd
  obtain ⟨x,hx,hx4⟩ : ∃ x ∈ U, 4 ≤ (H.neighborFinset x ∩ E).card := by
    by_contra! h
    have hle : cutEdges H U E ≤ ∑ _x ∈ U, 3 :=
      Finset.sum_le_sum (fun x hx => Nat.le_of_lt_succ (h x hx))
    rw [Finset.sum_const,smul_eq_mul,hU] at hle
    omega
  let B := H.neighborFinset x ∩ E
  have hB : B ⊆ E := Finset.inter_subset_right
  have sub : E ⊆ Uᶜ := Finset.filter_subset _ _
  have hx10 : (H.neighborFinset x ∩ U).card ≤ 10 := by
    have hsub : B ⊆ H.neighborFinset x \ U := fun v hv =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).1,Finset.mem_compl.mp (sub (hB hv))⟩
    have hle := Finset.card_le_card hsub
    have eq := Finset.card_sdiff_add_card_inter (H.neighborFinset x) U
    rw [hu x hx] at eq
    change 4 ≤ B.card at hx4
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < B.card from lt_of_lt_of_le (by decide) hx4)
  let A := H.neighborFinset y ∩ U
  have hA : A.card = 8 := full y (hB hy)
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ B, ¬ A ⊆ H.neighborFinset z := by
    by_contra! h
    apply hn
    have sub7 : E ⊆ eligible H U 7 := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨sub hy,le_trans (by decide : 7 ≤ 8) (Finset.mem_filter.mp hy).2⟩
    refine ⟨A,B,Finset.inter_subset_right,hB.trans sub7,by omega,hx4,?_,?_⟩
    · intro a ha
      apply hx4.trans
      apply Finset.card_le_card
      intro b hb
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H _ _).mpr
        ((mem_neighborFinset H _ _).mp (h b hb ha)).symm,hb⟩
    · intro b hb
      rw [Finset.inter_eq_right.mpr (h b hb)]
      omega
  have hadj (v) (hv : v ∈ B) : H.Adj v x :=
    ((mem_neighborFinset H _ _).mp (Finset.mem_inter.mp hv).1).symm
  have hz8 := full z (hB hz)
  refine ⟨x,hx,y,sub (hB hy),z,sub (hB hz),?_,hadj y hy,hadj z hz,hx10,hA,hz8,?_⟩
  · intro e
    subst z
    exact hne Finset.inter_subset_left
  · have hlt : (H.neighborFinset z ∩ U).card < (A ∪ (H.neighborFinset z ∩ U)).card := by
      apply Finset.card_lt_card
      exact ⟨Finset.subset_union_right,fun h =>
        hne (Finset.subset_union_left.trans (h.trans Finset.inter_subset_left))⟩
    rw [hz8] at hlt
    exact hlt


private lemma exchange_edges (H : SimpleGraph Host) (U : Finset Host)
    {x y z : Host} (hx : x ∈ U) (hy : y ∉ U) (hz : z ∉ U) (hne : y ≠ z)
    (he : (H.induce (U : Set _)).edgeSet.ncard = 49)
    (hx10 : (H.neighborFinset x ∩ U).card ≤ 10)
    (hy8 : (H.neighborFinset y ∩ U).card = 8)
    (hz8 : (H.neighborFinset z ∩ U).card = 8) :
    53 ≤ (H.induce (↑(insert y (insert z (U.erase x))) : Set Host)).edgeSet.ncard := by
  have hn : y ∉ insert z (U.erase x) := by simp [hne,hy]
  have hn' : z ∉ U.erase x := by simp [hz]
  have hd : (H.neighborFinset x ∩ U.erase x).card ≤ 10 :=
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _)
      (Finset.erase_subset _ _))).trans hx10
  have h := add_edges H (U.erase x) x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hx,he] at h
  have lower (v : Host) (hv : (H.neighborFinset v ∩ U).card = 8) :
      7 ≤ (H.neighborFinset v ∩ U.erase x).card := by
    have sub : H.neighborFinset v ∩ U ⊆ insert x (H.neighborFinset v ∩ U.erase x) := by
      intro i hi
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
      by_cases e : i = x
      · exact Finset.mem_insert.mpr (.inl e)
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ha,Finset.mem_erase.mpr ⟨e,hb⟩⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  have hy7 : 7 ≤ (H.neighborFinset y ∩ insert z (U.erase x)).card :=
    (lower y hy8).trans (Finset.card_le_card (Finset.inter_subset_inter
      (Finset.Subset.refl _) (Finset.subset_insert _ _)))
  have := lower z hz8
  rw [add_edges H _ y hn,add_edges H _ z hn']
  omega

/-- The removed row x is always available. If both columns occur,
at most seven high vertices are occupied, so their union supplies a second slot. -/
private lemma two_slots (H : SimpleGraph Host) (U S : Finset Host)
    {x y z : Host} (hy : y ∉ U) (hz : z ∉ U) (hne : y ≠ z)
    (hyx : H.Adj y x) (hzx : H.Adj z x) (hS : S.card ≤ 9) (hx : x ∉ S)
    (h9 : 9 ≤ ((H.neighborFinset y ∩ U) ∪ (H.neighborFinset z ∩ U)).card) :
    ∃ a b : Host, a ∉ S ∧ b ∉ S ∧ H.Adj y a ∧ H.Adj z b ∧
      (y ∈ S → z ∈ S → a ≠ b) := by
  by_cases h : y ∈ S ∧ z ∈ S
  · have hl : (S ∩ U).card ≤ 7 := by
      have sub : ({y,z} : Finset Host) ⊆ S \ U := by
        simp [Finset.insert_subset_iff,h.1,h.2,hy,hz]
      have h2 := Finset.card_le_card sub
      rw [Finset.card_pair hne] at h2
      have := Finset.card_sdiff_add_card_inter S U
      omega
    obtain ⟨v,hv,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_insert_le x (S ∩ U)) (by omega : (S ∩ U).card+1 < 9)) h9)
    obtain ⟨hne',hout⟩ := not_or.mp (mt Finset.mem_insert.mpr hn)
    have fresh (hu : v ∈ U) : v ∉ S := fun hs => hout (Finset.mem_inter.mpr ⟨hs,hu⟩)
    rcases Finset.mem_union.mp hv with h|h
    · obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
      exact ⟨v,x,fresh hb,hx,(mem_neighborFinset H _ _).mp ha,hzx,fun _ _ => hne'⟩
    · obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
      exact ⟨x,v,hx,fresh hb,hyx,(mem_neighborFinset H _ _).mp ha,fun _ _ => Ne.symm hne'⟩
  exact ⟨x,x,hx,hx,hyx,hzx,fun h1 h2 => False.elim (h ⟨h1,h2⟩)⟩

set_option maxHeartbeats 1300000 in
/-- Exchange one high vertex for two low ones and restore the leaves
at those two vertices first. -/
theorem tight_embed (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 14) (tight : Tight H U)
    (T : SimpleGraph (Fin 14)) (hT : T.IsTree) (hr : (internal T)ᶜ.card = 5)
    (parent : Fin 14 → Fin 14)
    (hpar : ∀ w ∉ internal T, parent w ∈ internal T)
    (hleaf : ∀ w ∉ internal T, ∀ z, T.Adj w z → z = parent w)
    (hp : Set.InjOn parent (↑(internal T)ᶜ : Set (Fin 14))) : T.IsContained H := by
  obtain ⟨x,hx,y,hy,z,hz,hne,hyx,hzx,hx10,hy8,hz8,h9⟩ := tight_pair H U hU hu tight
  have ny := Finset.mem_compl.mp hy
  have nz := Finset.mem_compl.mp hz
  let W := insert y (insert z (U.erase x))
  have hw : W.card = 15 := by
    simp [W,hne,ny,nz,Finset.card_erase_of_mem hx,hU]
  have he := exchange_edges H U hx ny nz hne tight.1 hx10 hy8 hz8
  obtain ⟨g,gi,ge,gw⟩ := force_core T hT hr H W hw he
  let K := internal T
  let S := K.image g
  have hs : S.card ≤ 9 := Finset.card_image_le.trans (nine hr).le
  have hxs : x ∉ S := by
    intro h
    obtain ⟨v,hv,hg⟩ := Finset.mem_image.mp h
    have hmem := gw v hv
    rw [hg] at hmem
    simp [W,show x ≠ y from fun e => ny (e ▸ hx),show x ≠ z from fun e => nz (e ▸ hx)] at hmem
  obtain ⟨a,b,ha,hb,ya,zb,diff⟩ := two_slots H U S ny nz hne hyx hzx hs hxs h9
  let D := Kᶜ.filter fun w => g (parent w) ∉ U
  let f (w) := g (parent w)
  have pick (w) (h : w ∈ D) : f w = y ∨ f w = z := by
    obtain ⟨hc,hn⟩ := Finset.mem_filter.mp h
    have hh := gw _ (hpar w (Finset.mem_compl.mp hc))
    simpa [W,hn,f] using hh
  have used (w) (h : w ∈ D) : f w ∈ S := Finset.mem_image.mpr
    ⟨parent w,hpar w (Finset.mem_compl.mp (Finset.mem_filter.mp h).1),rfl⟩
  have finj (w) (hw : w ∈ D) (v) (hv : v ∈ D) (eq : f w = f v) : w = v := by
    have hw' := (Finset.mem_filter.mp hw).1
    have hv' := (Finset.mem_filter.mp hv).1
    exact hp hw' hv' (gi (hpar w (Finset.mem_compl.mp hw')) (hpar v (Finset.mem_compl.mp hv')) eq)
  refine restore H U hu T K parent hpar hleaf g gi ge D ?_ (fun w => if f w = y then a else b) ?_ ?_
  · intro w hw
    obtain ⟨hc,hd⟩ := not_or.mp (mt Finset.mem_union.mpr hw)
    by_contra hn
    exact hd (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hc,hn⟩)
  · intro w hw v hv eq
    have cross (u) (hu' : u ∈ D) (t) (ht : t ∈ D) (h1 : f u = y) (h2 : f t = z) : a ≠ b :=
      diff (h1 ▸ used u hu') (h2 ▸ used t ht)
    dsimp only at eq
    split at eq <;> split at eq
    · next h1 h2 => exact finj w hw v hv (h1.trans h2.symm)
    · exact (cross w hw v hv (by assumption) ((pick v hv).resolve_left (by assumption)) eq).elim
    · exact (cross v hv w hw (by assumption) ((pick w hw).resolve_left (by assumption)) eq.symm).elim
    · exact finj w hw v hv (((pick w hw).resolve_left (by assumption)).trans
        ((pick v hv).resolve_left (by assumption)).symm)
  · intro w hw
    change (if f w = y then a else b) ∈ H.neighborFinset (f w) \ S
    split
    · next h => rw [h]; exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H _ _).mpr ya,ha⟩
    · next h => rw [(pick w hw).resolve_left h]
                exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H _ _).mpr zb,hb⟩


open Erdos580.TreeCatalog Erdos580.Order28Cover Erdos580.Order26Cover

/-- Each end of a nine-vertex representative accounts for a different
leaf parent. If four ends have the same color, so do four original leaves. -/
private lemma end_bounds (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 5)
    (parent : Fin 14 → Fin 14)
    (hleaf : ∀ w ∉ internal T, ∀ z, T.Adj w z → z = parent w)
    (s : Fin 14 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (p : Pattern) (hp : p.size = 9) (hc : (core T).IsContained p.graph) :
    (ends p).card ≤ ((internal T)ᶜ.image parent).card ∧
    (∀ c : Fin p.size → Bool, (∀ a ∈ p.edges, c a.1 ≠ c a.2) →
      4 ≤ ((ends p).filter (fun i => c i = true)).card →
      ∃ b, 4 ≤ ((internal T)ᶜ.filter fun w => s w = b).card) := by
  let K := internal T
  have hk : K.card = 9 := nine hr
  have hne : K.Nonempty := Finset.card_pos.mp (by omega)
  have ht := (Infinite.tree_internal_core_props (by decide) T hT).2.2.2 hne
  obtain ⟨φ⟩ := hc
  let e : ↥(K : Set (Fin 14)) ≃ Fin p.size :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨φ.injective,by simp [hp]; exact hk⟩)
  let f (i) := (e.symm i).val
  have fi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have child (i) (hi : i ∈ ends p) : ∃ w ∈ Kᶜ, parent w = f i ∧ T.Adj w (f i) := by
    let v := e.symm i
    have low : (core T).degree v ≤ 1 :=
      degree_le φ (show e (e.symm i) ∈ ends p by simpa)
    have high : 2 ≤ T.degree v.val := (Finset.mem_filter.mp v.property).2
    have hin : (T.neighborFinset v.val ∩ K).card ≤ 1 := by
      rw [← card_neighborFinset_eq_degree] at low
      refine le_trans (le_of_eq ?_) low
      refine Finset.card_bij (fun x hx => ⟨x,(Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        exact (mem_neighborFinset (core T) _ _).mpr
          ((mem_neighborFinset T _ _).mp (Finset.mem_inter.mp hx).1)
      · intro x _ y _ he
        exact congrArg Subtype.val he
      · intro y hy
        exact ⟨y.val,Finset.mem_inter.mpr ⟨(mem_neighborFinset T _ _).mpr
          ((mem_neighborFinset (core T) _ _).mp hy),y.property⟩,rfl⟩
    have h := Finset.card_sdiff_add_card_inter (T.neighborFinset v.val) K
    rw [card_neighborFinset_eq_degree] at h
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (T.neighborFinset v.val \ K).card by omega)
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hw
    have adj := ((mem_neighborFinset T _ _).mp ha).symm
    exact ⟨w,Finset.mem_compl.mpr hb,(hleaf w hb _ adj).symm,adj⟩
  constructor
  · apply Finset.card_le_card_of_injOn f _ fi.injOn
    intro i hi
    obtain ⟨w,hw,h,_⟩ := child i hi
    exact Finset.mem_image.mpr ⟨w,hw,h⟩
  intro c hc h4
  let g (v : ↥(K : Set (Fin 14))) := s v.val == c (e v)
  have const (u v) (huv : (core T).Adj u v) : g u = g v := by
    have hh : p.graph.Adj (e u) (e v) := φ.toHom.map_adj huv
    have hne : c (e u) ≠ c (e v) := by
      rcases hh.2 with h|h
      · exact hc _ h
      · exact (hc _ h).symm
    exact (by decide : ∀ a b d e : Bool, a ≠ b → d ≠ e → (a == d) = (b == e))
      _ _ _ _ (hs _ _ huv) hne
  obtain ⟨v,hv⟩ := hne
  let v₀ : ↥(K : Set (Fin 14)) := ⟨v,hv⟩
  refine ⟨!(g v₀),?_⟩
  apply h4.trans
  apply le_trans _ (Finset.card_image_le (f := parent))
  apply Finset.card_le_card_of_injOn f _ fi.injOn
  intro i hi
  obtain ⟨hi,hc'⟩ := Finset.mem_filter.mp hi
  obtain ⟨w,hw,he,adj⟩ := child i hi
  refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,?_⟩,he⟩
  obtain ⟨walk⟩ := ht.1 v₀ (e.symm i)
  rw [Order28.Label.constant_on_walk g const walk]
  simp only [g,e.apply_symm_apply,hc']
  exact (by decide : ∀ a b : Bool, a ≠ b → a = !(b == true)) _ _ (hs _ _ adj)

private lemma delete_one (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (he : 45 ≤ (H.induce (U : Set _)).edgeSet.ncard) :
    ∃ W ⊆ U, W.card = 13 ∧ 39 ≤ (H.induce (W : Set _)).edgeSet.ncard := by
  let e := (H.induce (U : Set _)).edgeSet.ncard
  obtain ⟨x,hx,hd⟩ : ∃ x ∈ U, 39 + (H.neighborFinset x ∩ U).card ≤ e := by
    by_contra! h
    have hh : ∑ _v ∈ U, (e-38) ≤ ∑ v ∈ U, (H.neighborFinset v ∩ U).card :=
      Finset.sum_le_sum (fun v hv => by have := h v hv; omega)
    rw [Finset.sum_const,smul_eq_mul,hU,sum_internal_deg_eq_twice_edges] at hh
    unfold e at hh
    omega
  have hl := add_edges H (U.erase x) x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hx] at hl
  have hle : (H.neighborFinset x ∩ U.erase x).card ≤ (H.neighborFinset x ∩ U).card :=
    Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.erase_subset _ _))
  unfold e at hd
  exact ⟨U.erase x,Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem hx,hU],by omega⟩

set_option maxHeartbeats 1400000 in
private lemma few_parents (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 14)
    (he : 45 ≤ (H.induce (U : Set _)).edgeSet.ncard)
    (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 5) (parent : Fin 14 → Fin 14)
    (hleaf : ∀ w ∉ internal T, ∀ z, T.Adj w z → z = parent w)
    (s : Fin 14 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hc : ((internal T)ᶜ.image parent).card ≤ 4)
    (hc' : 4 ≤ ((internal T)ᶜ.image parent).card →
      ((internal T)ᶜ.filter (fun v => s v = false)).card = 3) :
    (core T).IsContained (H.induce (U : Set _)) := by
  obtain ⟨W,hw,hw13,hw39⟩ := delete_one H U hU he
  let G := H.induce (W : Set Host)
  have h13 : Fintype.card (W : Set Host) = 13 := by simp [hw13]
  have sub : G.IsContained (H.induce (U : Set _)) := by
    refine ⟨⟨⟨fun v => ⟨v.val,hw v.property⟩,fun h => h⟩,?_⟩⟩
    intro u v he
    exact Subtype.ext (congrArg (fun t : ↥(U : Set Host) => t.val) he)
  apply IsContained.trans _ sub
  have hk := nine hr
  have ht := (Infinite.tree_internal_core_props (by decide) T hT).2.2.2
    (Finset.card_pos.mp (by change 0 < (internal T).card; omega))
  obtain ⟨p,hp,hcopy⟩ := complete9 (core T) ht (by simp [hk])
  have reject (q : Pattern) (hq : q.size = 9) (h : (core T).IsContained q.graph)
      (c : Fin q.size → Bool) (hedge : ∀ a ∈ q.edges, c a.1 ≠ c a.2)
      (h4 : 4 ≤ ((ends q).filter (fun i => c i = true)).card) : False := by
    obtain ⟨hle,hm⟩ := end_bounds T hT hr parent hleaf s hs q hq h
    have hb := hc' (h4.trans ((Finset.card_filter_le _ _).trans hle))
    have hh := Quadratic.color_partition (internal T)ᶜ s
    obtain ⟨b,hb'⟩ := hm c hedge h4
    cases b <;> omega
  simp only [level9,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ((rfl | h | h) | rfl | rfl) | h
  · refine hcopy.trans (IsContained.trans ?_ (Order26.path_nine_of_39 G h13 hw39))
    apply embed_graphOfEdges id Function.injective_id
    have he : ∀ a ∈ Order28.Label.line, a.1.val + 1 = a.2.val := by decide +kernel
    exact fun a ha => pathGraph_adj.mpr (.inl (he a ha))
  · exact hcopy.trans (Order26.all_patterns_13 G h13 hw39 p h)
  · exact hcopy.trans (Order26.other_patterns_13 G h13 hw39 p h)
  · let c : Fin 9 → Bool := ![true,false,true,true,false,true,false,true,true]
    exact (reject N4 rfl hcopy c (by unfold c; decide +kernel) (by unfold c; decide +kernel)).elim
  · let c : Fin 9 → Bool := ![false,true,false,false,false,true,true,true,true]
    exact (reject N10 rfl hcopy c (by unfold c; decide +kernel) (by unfold c; decide +kernel)).elim
  · obtain ⟨h9,h5⟩ := of_decide_eq_true (List.all_eq_true.mp rejected_many p h)
    have hle := (end_bounds T hT hr parent hleaf s hs p h9 hcopy).1
    omega


/-- All five-leaf trees on fourteen vertices, in every admissible host. -/
theorem erdos_580_fc_five_leaves {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 28 ≤ n) (T : SimpleGraph (Fin 14)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 5) : T.IsContained G := by
  by_contra hf
  have hh := residual_of_missing G hG hn T hT hf
  have hk : n/2 = 14 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hh
    rw [hr] at h
    unfold Residual at h
    omega
  rw [hk,hr] at hh
  obtain ⟨s,H,U,hs,hU,hu,_,hnH,hc,res⟩ := hh
  obtain ⟨_,_,⟨parent,hpar,hleaf⟩,_⟩ := Infinite.tree_internal_core_props (by decide) T hT
  let c := ((internal T)ᶜ.image parent).card
  have he : 44 ≤ (H.induce (U : Set _)).edgeSet.ncard := by unfold Residual at res; omega
  have cpos : 1 ≤ c := Finset.card_pos.mpr
    ((Finset.card_pos.mp (show 0 < (internal T)ᶜ.card by omega)).image parent)
  have cle : c ≤ 5 := Finset.card_image_le.trans hr.le
  obtain ⟨he45,split4,split5⟩ := five_bounds H U hU hu T hT hnH s hs hr res c cpos cle
    (column_cap H U hU hu he T hT hnH hr parent hpar hleaf)
  by_cases h : c = 5
  · have inj := Finset.card_image_iff.mp
      (show ((internal T)ᶜ.image parent).card = (internal T)ᶜ.card from h.trans hr.symm)
    exact hnH (tight_embed H U hU hu (split5 h) T hT hr parent hpar hleaf inj)
  exact hc (few_parents H U hU he45 T hT hr parent hleaf s hs
    (show c ≤ 4 by omega) split4)

end Erdos580.Order14
