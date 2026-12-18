import Erdos580.Order13

open SimpleGraph Erdos580.Order13 Erdos580.Quadratic
open scoped Classical
namespace Erdos580.Order28

variable {V : Type} [Fintype V]

/-- A five-vertex color class in a nine-vertex tree with at most two
leaves on this side has degree sequence 1,1,2,2,2. -/
theorem five_degrees (C : SimpleGraph V) (hC : C.IsTree) (hv : Fintype.card V = 9)
    (A B : Finset V) (hb : B.card = 5) (hc : C.IsBipartiteWith (A : Set V) (B : Set V))
    (hl : (B.filter (fun v => C.degree v ≤ 1)).card ≤ 2) :
    (B.filter (fun v => C.degree v ≤ 1)).card = 2 ∧
    ∀ v ∈ B, C.degree v = 1 ∨ C.degree v = 2 := by
  let f (v : V) := C.degree v + if C.degree v ≤ 1 then 1 else 0
  have hmin (v : V) (_ : v ∈ B) : 2 ≤ f v := by
    have hpos : 1 ≤ C.degree v := by
      obtain ⟨u, _, huv⟩ := Finset.exists_mem_ne
        (show 1 < (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega) v
      obtain ⟨p⟩ := hC.1 v u
      cases p with
      | nil => exact absurd rfl huv.symm
      | cons hadj _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset C v _).mpr hadj⟩
    unfold f
    split <;> omega
  have hsum : ∑ v ∈ B, f v = 8 + (B.filter (fun v => C.degree v ≤ 1)).card := by
    unfold f
    rw [Finset.sum_add_distrib, isBipartiteWith_sum_degrees_eq_card_edges' (s := A) (t := B) hc,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have := hC.card_edgeFinset
    omega
  have hle := Finset.sum_le_sum hmin
  rw [Finset.sum_const, smul_eq_mul, hb] at hle
  refine ⟨by omega, fun v h => ?_⟩
  have htop : f v ≤ 2 := by
    by_contra! hgt
    have hlt := Finset.sum_lt_sum hmin ⟨v,h,hgt⟩
    rw [Finset.sum_const, smul_eq_mul, hb] at hlt
    omega
  have := hmin v h
  unfold f at this htop
  by_cases h1 : C.degree v ≤ 1 <;> simp only [h1, ↓reduceIte] at this htop <;> omega

noncomputable abbrev core (T : SimpleGraph (Fin 13)) :=
  T.induce (internal T : Set _)

noncomputable abbrev part (T : SimpleGraph (Fin 13)) (s : Fin 13 → Bool) (b : Bool) :=
  Finset.univ.filter (fun v : ↥(internal T : Set _) => s v.val = b)

/-- Each core leaf has a distinct child of the opposite color outside the core. -/
lemma part_leaves (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (s : Fin 13 → Bool)
    (hs : ∀ u v, T.Adj u v → s u ≠ s v) (b : Bool) :
    ((part T s b).filter (fun v => (core T).degree v ≤ 1)).card ≤
      ((internal T)ᶜ.filter (fun x => s x = !b)).card := by
  let K := internal T
  let T₀ := core T
  let leaves0 := (part T s b).filter (fun v => T₀.degree v ≤ 1)
  obtain ⟨_,_,⟨parent,_,hleaves⟩,_⟩ := Infinite.tree_internal_core_props (by decide) T hT
  have hchild : ∀ v ∈ leaves0, ∃ w : Fin 13, w ∉ K ∧ T.Adj v.1 w ∧ parent w = v.1 := by
    intro v hv
    have hv_deg1 : T₀.degree v ≤ 1 := (Finset.mem_filter.mp hv).2
    have hv_deg2 : 2 ≤ T.degree v.1 := (Finset.mem_filter.mp v.2).2
    have hKnb_le1 : (T.neighborFinset v.1 ∩ K).card ≤ 1 := by
      have hcard_eq : (T.neighborFinset v.1 ∩ K).card = T₀.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
        · intro x hx; exact (SimpleGraph.mem_neighborFinset T₀ v _).mpr ((SimpleGraph.mem_neighborFinset T v.1 x).mp (Finset.mem_inter.mp hx).1)
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro y hy; exact ⟨y.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset T v.1 y.1).mpr ((SimpleGraph.mem_neighborFinset T₀ v y).mp hy), y.2⟩, rfl⟩
      omega
    have hpos : 0 < (T.neighborFinset v.1 \ K).card := by
      have h1 := Finset.card_sdiff_add_card_inter (T.neighborFinset v.1) K
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hvw : T.Adj v.1 w := (SimpleGraph.mem_neighborFinset T v.1 w).mp (Finset.mem_sdiff.mp hw).1
    have hwK : w ∉ K := (Finset.mem_sdiff.mp hw).2
    exact ⟨w, hwK, hvw, (hleaves w hwK v.1 hvw.symm).symm⟩
  let f : ↥(K : Set (Fin 13)) → Fin 13 := fun v => if hv : v ∈ leaves0 then (hchild v hv).choose else v.1
  have hsub : leaves0.image f ⊆ Kᶜ.filter (fun x => s x = !b) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [f]; rw [dif_pos hv]
    have hs' := hs _ _ (hchild v hv).choose_spec.2.1
    have hvb : s v.1 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    rw [hvb] at hs'
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hchild v hv).choose_spec.1, by
      cases b <;> simpa using hs'⟩
  have hinj : Set.InjOn f leaves0 := by
    intro v1 hv1 v2 hv2 heq
    have hv1' : v1 ∈ leaves0 := hv1
    have hv2' : v2 ∈ leaves0 := hv2
    dsimp only [f] at heq; rw [dif_pos hv1', dif_pos hv2'] at heq
    have h1 := (hchild v1 hv1').choose_spec.2.2
    have h2 := (hchild v2 hv2').choose_spec.2.2
    rw [heq] at h1
    exact Subtype.ext (h1.symm.trans h2)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  exact hle

lemma part_size (T : SimpleGraph (Fin 13)) (s : Fin 13 → Bool) (b : Bool) :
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

/-- The balanced leaf split fixes both internal color classes independently
of the host. -/
theorem partition_of_coloring (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) (s : Fin 13 → Bool)
    (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hnum : ((internal T)ᶜ.filter (fun x => s x = false)).card = 2 ∧
      (side s true).card = 6) :
    (core T).IsTree ∧
      (core T).IsBipartiteWith (part T s true : Set _) (part T s false : Set _) ∧
      (part T s true).card = 4 ∧ (part T s false).card = 5 ∧
      ((part T s true).filter (fun v => (core T).degree v ≤ 1)).card ≤ 2 ∧
      ((part T s false).filter (fun v => (core T).degree v ≤ 1)).card = 2 ∧
      ∀ v ∈ part T s false, (core T).degree v = 1 ∨ (core T).degree v = 2 := by
  have hsum : (internal T)ᶜ.card + (internal T).card = 13 := by
    let K := internal T
    change Kᶜ.card + K.card = 13
    simp
  obtain ⟨_,_,_,ht⟩ := Infinite.tree_internal_core_props (by decide) T hT
  have hc : (core T).IsTree := ht (Finset.card_pos.mp (by change 0 < (internal T).card; omega))
  have hcol := color_partition (internal T)ᶜ s
  have hab : (side s true).card + (side s false).card = 13 := by
    simpa [side] using color_partition Finset.univ s
  have hb : (part T s false).card = 5 := by
    have := part_size T s false
    omega
  have bip : (core T).IsBipartiteWith (part T s true : Set _) (part T s false : Set _) := by
    constructor
    · rw [Set.disjoint_left]
      intro x hx hy
      exact (by decide : true ≠ false) ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    · intro u v huv
      have hh := hs u.val v.val huv
      cases hu : s u.val <;> cases hv : s v.val <;> simp [part,hu,hv] at hh ⊢
  refine ⟨hc,bip,?_,hb,?_,five_degrees (core T) hc ?_ _ _ hb bip ?_⟩
  · have := part_size T s true
    omega
  · exact (part_leaves T hT s hs true).trans (by change ((internal T)ᶜ.filter (fun x => s x = false)).card ≤ 2; omega)
  · simp [show (internal T).card = 9 by omega]
  · exact (part_leaves T hT s hs false).trans (by change ((internal T)ᶜ.filter (fun x => s x = true)).card ≤ 2; omega)

/-- A missing four-leaf tree forces this bipartite structure on the nine internal vertices. -/
theorem partition_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) (hf : ¬T.IsContained G) :
    (core T).IsTree ∧ ∃ s : Fin 13 → Bool,
      (core T).IsBipartiteWith (part T s true : Set _) (part T s false : Set _) ∧
      (part T s true).card = 4 ∧ (part T s false).card = 5 ∧
      ((part T s true).filter (fun v => (core T).degree v ≤ 1)).card ≤ 2 ∧
      ((part T s false).filter (fun v => (core T).degree v ≤ 1)).card = 2 ∧
      ∀ v ∈ part T s false, (core T).degree v = 1 ∨ (core T).degree v = 2 := by
  have hh := residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨s,_,_,hs,_,_,_,_,_,h⟩ := hh
  have hnum : ((internal T)ᶜ.filter (fun x => s x = false)).card = 2 ∧
      (side s true).card = 6 := by
    unfold Residual at h
    omega
  obtain ⟨hc,h⟩ := partition_of_coloring T hT hr s hs hnum
  exact ⟨hc,s,h⟩

end Erdos580.Order28
