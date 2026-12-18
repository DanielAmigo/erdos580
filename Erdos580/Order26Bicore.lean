import Erdos580.Order28Partition

open SimpleGraph Erdos580.Bipartite Erdos580.Order13 Erdos580.Order28
open scoped Classical
namespace Erdos580.Order26

private lemma assign {U V : Type} [DecidableEq U] [DecidableEq V] [Nonempty V]
    (S : Finset U) (N : U → Finset V) (hn : ∀ w ∈ S, S.card ≤ (N w).card) :
    ∃ f : U → V, Set.InjOn f S ∧ ∀ w ∈ S, f w ∈ N w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V,by simp,by simp⟩
  | @insert w S hw ih =>
    rw [Finset.card_insert_of_notMem hw] at hn
    obtain ⟨f,hi,hf⟩ := ih (fun z hz => (Nat.le_succ _).trans (hn z (Finset.mem_insert_of_mem hz)))
    obtain ⟨v,hv,hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (S.image f).card < (N w).card from
        lt_of_le_of_lt Finset.card_image_le (hn w (Finset.mem_insert_self _ _)))
    refine ⟨fun z => if z = w then v else f z,?_,?_⟩
    · intro x hx y hy he
      simp only [Finset.mem_coe,Finset.mem_insert] at hx hy
      dsimp only at he
      split at he <;> split at he
      · exact by grind
      · exact False.elim (hv' (Finset.mem_image.mpr ⟨y,hy.resolve_left (by assumption),he.symm⟩))
      · exact False.elim (hv' (Finset.mem_image.mpr ⟨x,hx.resolve_left (by assumption),he⟩))
      · exact hi (hx.resolve_left (by assumption)) (hy.resolve_left (by assumption)) he
    · intro z hz
      dsimp only
      split
      · subst z; exact hv
      · exact hf z ((Finset.mem_insert.mp hz).resolve_left (by assumption))

abbrev Host := Fin (2*13)

noncomputable def eligible (H : SimpleGraph Host) (U : Finset Host) (p : ℕ) :=
  Uᶜ.filter fun v => p ≤ (H.neighborFinset v ∩ U).card

set_option maxHeartbeats 1400000 in
/-- Embed the internal tree across the cut. Restore true leaves inside U first,
then use the high degree in the whole host to restore false leaves. -/
theorem no_core (H : SimpleGraph Host) (U : Finset Host)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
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
    _ (K : Set (Fin 13)) (core T) (ht hne) rfl
    (by simpa using Finset.card_pos.mpr hne)
    (fun v => s v.val) (fun u v h => hs _ _ h) ha.le hb.le
  let g (v : Fin 13) := if h : v ∈ K then f ⟨v,h⟩ else (0 : Host)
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
  let N (w : Fin 13) := (H.neighborFinset (g (parent w)) ∩ U) \ K.image g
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
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp (zn w (sideD w hw hnw))).1).1).symm
  have out (w) (hw : w ∉ K ∪ D) : w ∉ K := fun h => hw (Finset.mem_union_left _ h)
  apply hf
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
        exact fe ⟨x,h⟩ ⟨y,h'⟩ he
      · exact (adj y hy h' x he.symm).symm
    · exact adj x hx h y he
  · intro w hw
    have hpw : parent w ∈ K := hpar w (out w hw)
    have hwt : s w ≠ true := fun h => hw (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (out w hw),h⟩))
    have hh := opp w (out w hw)
    have hpt : s (parent w) = true := by
      rw [Bool.eq_false_of_not_eq_true hwt] at hh
      exact Bool.eq_true_of_not_eq_false (Ne.symm hh)
    change 13 - 1 ≤ (H.neighborFinset (if parent w ∈ K then g (parent w) else z (parent w))).card
    rw [if_pos hpw,hu _ (ga _ hpw hpt)]
    decide

end Erdos580.Order26
