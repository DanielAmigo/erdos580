import Erdos580.Order13

open SimpleGraph Erdos580.Order25Spiders
open scoped Classical
namespace Erdos580.Order30

/-- Shorten a long cycle into the range where the cut bound is strict. -/
lemma middle_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : Fintype.card V = 15) (he : G.edgeSet.ncard = 60) :
    ∃ c, 9 ≤ c ∧ c ≤ 13 ∧ ∃ C : Fin c → V, Cycles.IsSimpleCycle G c C := by
  have hex : ∃ c, 8 < c ∧ ∃ C : Fin c → V, Cycles.IsSimpleCycle G c C := by
    by_contra! h
    have := Cycles.erdos_gallai_cycles (r := 8) (by decide) 15 V G hV (fun c C hc => h c hc C)
    omega
  obtain ⟨c,hl,C,hC⟩ := hex
  have hu := Fintype.card_le_of_injective C hC.2.1
  rw [Fintype.card_fin,hV] at hu
  by_cases h : c ≤ 13
  · exact ⟨c,hl,h,C,hC⟩
  rcases (by omega : c = 15 ∨ c = 14) with rfl | rfl
  · obtain ⟨i,j,hij,hd,hd'⟩ := chord_ge3_of_dense_cycle (by decide) hV C hC (by omega)
    obtain ⟨C',hC'⟩ := cycle_of_chord_arc C hC i j hij (by omega) (by omega)
    exact ⟨15 - (j.1 + 15 - i.1) % 15 + 1,by omega,by omega,C',hC'⟩
  let S := Finset.univ.image C
  have hs : S.card = 14 := by
    unfold S
    rw [Finset.card_image_of_injective _ hC.2.1,Finset.card_univ,Fintype.card_fin]
  have hx : ∃ v, v ∉ S := by
    by_contra! hh
    have : S = Finset.univ := Finset.eq_univ_of_forall hh
    rw [this,Finset.card_univ,hV] at hs
    omega
  obtain ⟨v,hv⟩ := hx
  have her : Finset.univ.erase v = S := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hw),Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,hV,hs]
  have hh := Kopylov.inducedDoubleEdges_erase G Finset.univ (Finset.mem_univ v)
  have hsum : Kopylov.inducedDoubleEdges G S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    Bipartite.sum_internal_deg_eq_twice_edges G S
  rw [Kopylov.inducedDoubleEdges_univ,her,hsum,he] at hh
  have hd := Finset.card_le_univ (G.neighborFinset v ∩ Finset.univ)
  rw [hV] at hd
  let C' : Fin 14 → (S : Set V) := fun i => ⟨C i,Finset.mem_image_of_mem C (Finset.mem_univ i)⟩
  have hc' : Cycles.IsSimpleCycle (G.induce (S : Set V)) 14 C' :=
    ⟨hC.1,fun _ _ h => hC.2.1 (congrArg Subtype.val h),fun i => hC.2.2 i⟩
  have hcard : Fintype.card (S : Set V) = 14 := by simp [hs]
  obtain ⟨d,P,hlo,hhi,hP⟩ := Cycles.non_diagonal_cycle_of_even_edges
    (by decide) (by decide) hcard hc' (by omega)
  exact ⟨d,by omega,by omega,Subtype.val ∘ P,
    Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hP⟩

private lemma six_neighbors (H : SimpleGraph (Fin 30)) (L : Finset (Fin 30))
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (he : H.edgeSet.ncard = 165)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (hf : ¬T.IsContained H) :
    ∀ x ∈ Lᶜ, 6 ≤ (H.neighborFinset x ∩ L).card := by
  intro x hx
  let S := Finset.univ.erase x
  have hc : Fintype.card (S : Set (Fin 30)) = 29 := by simp [S]
  have hfree : ¬ T.IsContained (H.induce (S : Set _)) := by
    rintro ⟨f⟩
    exact hf ⟨⟨⟨fun i => (f i).val,fun h => f.toHom.map_adj h⟩,
      fun i j h => f.injective (Subtype.ext h)⟩⟩
  have hb := Erdos548.tree_free_edge_bound T hT (by simp) _ (by rw [hc];decide) hfree
  rw [hc,Fintype.card_fin] at hb
  have hsum : Kopylov.inducedDoubleEdges H S = 2 * (H.induce (S : Set _)).edgeSet.ncard :=
    Bipartite.sum_internal_deg_eq_twice_edges H S
  have hh := Kopylov.inducedDoubleEdges_erase H Finset.univ (Finset.mem_univ x)
  rw [Kopylov.inducedDoubleEdges_univ,he,hsum,Finset.inter_univ] at hh
  have hsub : H.neighborFinset x ⊆ L := by
    intro y hy
    by_contra hn
    exact hind x hx y (Finset.mem_compl.mpr hn) ((mem_neighborFinset H x y).mp hy)
  rw [Finset.inter_eq_left.mpr hsub]
  omega

private lemma center (H : SimpleGraph (Fin 30)) (L : Finset (Fin 30))
    (hL : L.card = 15) (hc : Bipartite.cutEdges H L Lᶜ = 105) :
    ∃ s ∈ Lᶜ, 3 ≤ (H.neighborFinset s ∩
      L.filter (fun x => 4 ≤ (H.neighborFinset x ∩ Lᶜ).card)).card := by
  let A := L.filter (fun x => 4 ≤ (H.neighborFinset x ∩ Lᶜ).card)
  have hs : Lᶜ.card = 15 := by
    have := Finset.card_compl_add_card L
    rw [Fintype.card_fin] at this
    omega
  by_contra! h
  have ha : Bipartite.cutEdges H A Lᶜ ≤ 30 := by
    rw [Bipartite.cutEdges_symm]
    calc
      _ ≤ ∑ _s ∈ Lᶜ, 2 := Finset.sum_le_sum (fun s hs => Nat.le_of_lt_succ (h s hs))
      _ = 30 := by simp [hs]
  have hb : Bipartite.cutEdges H (L \ A) Lᶜ ≤ 45 := by
    have hcard : (L \ A).card ≤ L.card := Finset.card_le_card Finset.sdiff_subset
    calc
      _ ≤ ∑ _x ∈ L \ A, 3 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
        exact Nat.le_of_not_gt (fun he => hn (Finset.mem_filter.mpr ⟨hx,he⟩))
      _ ≤ 45 := by rw [Finset.sum_const,smul_eq_mul]; omega
  unfold Bipartite.cutEdges at ha hb hc
  have ht := Finset.sum_sdiff (Finset.filter_subset (fun x => 4 ≤ (H.neighborFinset x ∩ Lᶜ).card) L)
    (f := fun x => (H.neighborFinset x ∩ Lᶜ).card)
  unfold A at ha hb
  omega

private lemma pick (A : Finset (Fin 30)) (l : List (Fin 30)) (h : l.length < A.card) :
    ∃ x ∈ A, x ∉ l := by
  by_contra! hh
  have hsub : A ⊆ l.toFinset := fun x hx => List.mem_toFinset.mpr (hh x hx)
  exact (not_le_of_gt h) ((Finset.card_le_card hsub).trans (List.toFinset_card_le l))

private def leg (s x y z : Fin 30) (i : Fin 4) :=
  if i.val = 0 then s else if i.val = 1 then x else if i.val = 2 then y else z

private lemma leg_inj {s x y z : Fin 30} (h : [s,x,y,z].Nodup) :
    Function.Injective (leg s x y z) := by
  simp at h
  intro i j
  unfold leg
  grind

private lemma leg_disj {s x y z x' y' z' : Fin 30}
    (h : [x,y,z,x',y',z'].Nodup) :
    ∀ i j : Fin 4, 0 < i.val → 0 < j.val → leg s x y z i ≠ leg s x' y' z' j := by
  simp at h
  unfold leg
  grind

private lemma leg_adj {H : SimpleGraph (Fin 30)} {s x y z : Fin 30}
    (a : H.Adj s x) (b : H.Adj x y) (c : H.Adj y z) :
    ∀ i : Fin (4-1), H.Adj (leg s x y z ⟨i.val,by omega⟩)
      (leg s x y z ⟨i.val+1,by omega⟩) := by
  intro i
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h|h|h <;> simp [leg,h,a,b,c]

/-- Start in the independent set. Reserve the three first neighbors before
choosing the second and third levels, then extend the three leaves. -/
lemma balanced (H : SimpleGraph (Fin 30)) (L : Finset (Fin 30))
    (hL : L.card = 15) (hd : ∀ v ∈ L, (H.neighborFinset v).card = 15)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (he : (H.induce (L : Set _)).edgeSet.ncard = 60)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T 4 4 4) :
    T.IsContained H := by
  by_contra hf
  have ht := Bipartite.normalized_total_edges (k := 15) H L hL hind hd
  have hc := Bipartite.normalized_handshake (k := 15) H L hL hd
  have hsix := six_neighbors H L hind (by omega) T hT hf
  obtain ⟨s,hs,hc3⟩ := center H L hL (by omega)
  let A := H.neighborFinset s ∩ L.filter (fun x => 4 ≤ (H.neighborFinset x ∩ Lᶜ).card)
  change 3 ≤ A.card at hc3
  have good : ∀ x ∈ A, H.Adj s x ∧ x ∈ L ∧ 4 ≤ (H.neighborFinset x ∩ Lᶜ).card := by
    intro x hx
    simpa [A] using hx
  obtain ⟨x₁,h₁,_⟩ := pick A [] (by simp only [List.length_nil]; omega)
  obtain ⟨x₂,h₂,n₂⟩ := pick A [x₁] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨x₃,h₃,n₃⟩ := pick A [x₁,x₂] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨a₁,l₁,d₁⟩ := good x₁ h₁
  obtain ⟨a₂,l₂,d₂⟩ := good x₂ h₂
  obtain ⟨a₃,l₃,d₃⟩ := good x₃ h₃
  obtain ⟨y₁,h₄,n₄⟩ := pick (H.neighborFinset x₁ ∩ Lᶜ) [s] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨y₂,h₅,n₅⟩ := pick (H.neighborFinset x₂ ∩ Lᶜ) [s,y₁] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨y₃,h₆,n₆⟩ := pick (H.neighborFinset x₃ ∩ Lᶜ) [s,y₁,y₂] (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [Finset.mem_inter,mem_neighborFinset] at h₄ h₅ h₆
  have u₁ := hsix y₁ h₄.2
  have u₂ := hsix y₂ h₅.2
  have u₃ := hsix y₃ h₆.2
  obtain ⟨z₁,h₇,n₇⟩ := pick (H.neighborFinset y₁ ∩ L) [x₁,x₂,x₃] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨z₂,h₈,n₈⟩ := pick (H.neighborFinset y₂ ∩ L) [x₁,x₂,x₃,z₁] (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨z₃,h₉,n₉⟩ := pick (H.neighborFinset y₃ ∩ L) [x₁,x₂,x₃,z₁,z₂] (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [Finset.mem_inter,mem_neighborFinset] at h₇ h₈ h₉
  apply hf
  refine embed_spider_of_parents_in_L (k := 15) (by decide) (by decide) (by decide)
    (by decide) (by decide) H L hd T hT D (leg s x₁ y₁ z₁) (leg s x₂ y₂ z₂) (leg s x₃ y₃ z₃)
    h₇.2 h₈.2 h₉.2 (leg_inj ?_) (leg_inj ?_) (leg_inj ?_) rfl rfl
    (leg_disj ?_) (leg_disj ?_) (leg_disj ?_)
    (leg_adj a₁ h₄.1 h₇.1) (leg_adj a₂ h₅.1 h₈.1) (leg_adj a₃ h₆.1 h₉.1)
  all_goals
    simp only [Finset.mem_compl] at hs h₄ h₅ h₆
    simp at n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ ⊢
    grind only

/-- All 13-vertex trees for host orders 30 and 31. -/
theorem erdos_580_fc_order13_k15 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 15) (T : SimpleGraph (Fin 13)) (hT : T.IsTree) : T.IsContained G := by
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨_,H,L,_,hL,hdeg,hind,hnH,_,hr⟩ := hh
  have hlow := Bipartite.normalized_eL_lower (by decide) (by decide)
    H L hL hind hdeg T hT hnH
  have ⟨hleaves,he⟩ : (Order13.internal T)ᶜ.card = 3 ∧ (H.induce (L : Set _)).edgeSet.ncard = 60 := by
    rcases hr with ⟨hk,_⟩ | ⟨hk,_⟩ | ⟨_,hr,_,h⟩
    · omega
    · omega
    exact ⟨hr,by rcases h with h | h <;> omega⟩
  obtain ⟨a,b,d,ha,hab,hbd,h12,⟨D⟩⟩ := Order13.long_arms_of_missing G hG (by omega) T hT hf hleaves
  by_cases h2 : a = 2
  · subst a
    have hsum : b+d-2 = 8 := by omega
    exact (hnH (Spiders.spider_two_of_dense_L (by omega) (by omega) (by decide) (by omega)
      H L hL hind hdeg T hT D (by rw [hsum]; omega) (by omega))).elim
  by_cases h3 : a = 3
  · subst a
    obtain ⟨c,hc,hc',C,hC⟩ := middle_cycle _ (by simp [hL]) he
    have hcyc : Cycles.IsSimpleCycle H c (Subtype.val ∘ C) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC
    have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) (by decide)
      (by omega) (by omega) H L hL hdeg T hT D hnH _ hcyc (fun i => (C i).2)
    have hhand := Bipartite.normalized_handshake H L hL hdeg
    have : max (c/2) (15-c) ≤ 6 := by omega
    omega
  have h : a = 4 := by omega
  have h' : b = 4 := by omega
  have h'' : d = 4 := by omega
  subst a b d
  exact hnH (balanced H L hL hdeg hind he T hT D)

/-- Every admissible tree with at most thirteen vertices when n ≥ 30. -/
theorem erdos_580_fc_tree_le_13 {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 30 ≤ n) (hm : m ≤ 13)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : T.IsContained G := by
  by_cases hn' : 32 ≤ n
  · exact Order13.erdos_580_fc_tree_le_13 G hG hn' hm T hT
  by_cases hm' : m ≤ 12
  · exact Quadratic.erdos_580_fc_tree_le_12 G hG (by omega) hm' T hT
  have he : m = 13 := by omega
  subst m
  exact erdos_580_fc_order13_k15 G hG (by omega) T hT

end Erdos580.Order30
