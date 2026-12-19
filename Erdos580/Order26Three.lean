import Erdos580.Order26Dense

open SimpleGraph Erdos580.Spiders Erdos580.Bipartite
open scoped Classical
namespace Erdos580.Order26

/-- Any two-step exit works, including one through a high-degree vertex.
Remove the intermediate vertex from the set used to extend leaves. -/
private lemma no_exit {b d : ℕ} (hb : 2 ≤ b) (hd : b ≤ d)
    (H : SimpleGraph (Fin 26)) (L : Finset (Fin 26))
    (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T 3 b d)
    (hf : ¬T.IsContained H) (C : Fin 8 → Fin 26) (hC : Cycles.IsSimpleCycle H 8 C)
    (hin : ∀ i, C i ∈ L) (s : Fin 26) (hs : s ∉ Finset.univ.image C)
    (hm : ∃ i, H.Adj s (C i)) (y : Fin 26) (hy : y ∈ L \ Finset.univ.image C) :
    ¬ H.Adj s y := by
  intro hsy
  obtain ⟨i,hi⟩ := hm
  obtain ⟨hyL,hn⟩ := Finset.mem_sdiff.mp hy
  have hfree : y ∉ cycleCoreSet (by decide) C i b d := by
    intro h
    rcases Finset.mem_union.mp h with h | h <;>
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h <;>
      exact hn (Finset.mem_image_of_mem C (Finset.mem_univ _))
  have hsC : ∀ i, C i ∈ L.erase s := fun j => Finset.mem_erase.mpr
    ⟨fun he => hs (he ▸ Finset.mem_image_of_mem C (Finset.mem_univ j)),hin j⟩
  have := D.hm
  exact hf (embed_spider_from_cycle_bridge (k := 13) (Or.inr rfl) (by omega) (by omega)
    (by decide) (by omega) H (L.erase s) (fun v hv => hdeg v (Finset.mem_erase.mp hv).2)
    T hT D C hC hsC i s y (by simp) (Finset.mem_erase.mpr ⟨hsy.ne.symm,hyL⟩)
    hfree hi.symm hsy)

private lemma degree_split (H : SimpleGraph (Fin 26)) (x : Fin 26)
    {I L : Finset (Fin 26)} (h : I ⊆ L) :
    (H.neighborFinset x ∩ I).card + (H.neighborFinset x ∩ (L \ I)).card =
      (H.neighborFinset x ∩ L).card := by
  have he : H.neighborFinset x ∩ (L \ I) = (H.neighborFinset x ∩ L) \ (H.neighborFinset x ∩ I) := by
    ext; simp; tauto
  rw [he,add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter Finset.Subset.rfl h)

/-- If the cycle had no two-step exit, at least seven independent vertices
would meet it. Each of the five remaining high-degree vertices would then
have seven high-degree neighbors, hence would meet the cycle too. They
would be independent, forcing at least 35 edges to the cycle in addition
to its own eight edges. -/
private lemma tight_cycle (H : SimpleGraph (Fin 26)) (L : Finset (Fin 26))
    (hL : L.card = 13) (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (he : (H.induce (L : Set _)).edgeSet.ncard ≤ 42)
    (C : Fin 8 → Fin 26) (hC : Cycles.IsSimpleCycle H 8 C) (hin : ∀ i, C i ∈ L) :
    ∃ s ∉ Finset.univ.image C, (∃ i, H.Adj s (C i)) ∧
      ∃ y ∈ L \ Finset.univ.image C, H.Adj s y := by
  by_contra! h
  let I := Finset.univ.image C
  let O := L \ I
  let A := Lᶜ.filter (fun s => ∃ i, H.Adj s (C i))
  let B := Lᶜ \ A
  have hI : I.card = 8 := by simp [I,Finset.card_image_of_injective _ hC.2.1]
  have inclus : I ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hin i
  have hO : O.card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card inclus
    unfold O; omega
  have hA : A ⊆ Lᶜ := Finset.filter_subset _ _
  have hab : B.card + A.card = 13 := by
    have hc := Finset.card_compl_add_card L
    rw [Fintype.card_fin] at hc
    exact (Finset.card_sdiff_add_card_eq_card hA).trans (by omega)
  have no : ∀ s ∉ I, (∃ i, H.Adj s (C i)) → ∀ y ∈ O, ¬ H.Adj s y := by
    intro s hs hm y hy hsy
    exact h s hs hm y hy hsy
  have hcut := normalized_handshake (k := 13) H L hL hdeg
  rw [cutEdges_symm] at hcut
  have ha : cutEdges H A L ≤ A.card * 8 := by
    calc
      _ ≤ ∑ _s ∈ A, 8 := by
        apply Finset.sum_le_sum
        intro s hs
        have hn : s ∉ I := fun hi => Finset.mem_compl.mp (hA hs) (inclus hi)
        have hsub : H.neighborFinset s ∩ L ⊆ I := by
          intro y hy
          obtain ⟨hadj,hyL⟩ := Finset.mem_inter.mp hy
          by_contra hyi
          exact no s hn (Finset.mem_filter.mp hs).2 y (Finset.mem_sdiff.mpr ⟨hyL,hyi⟩)
            ((mem_neighborFinset H s y).mp hadj)
        exact (Finset.card_le_card hsub).trans hI.le
      _ = _ := by simp
  have hb : cutEdges H B L ≤ B.card * 5 := by
    calc
      _ ≤ ∑ _s ∈ B, 5 := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨hsc,hna⟩ := Finset.mem_sdiff.mp hs
        have hsub : H.neighborFinset s ∩ L ⊆ O := by
          intro y hy
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2,?_⟩
          intro hyi
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hyi
          exact hna (Finset.mem_filter.mpr ⟨hsc,i,(mem_neighborFinset H s _).mp (Finset.mem_inter.mp hy).1⟩)
        exact (Finset.card_le_card hsub).trans hO.le
      _ = _ := by simp
  have hsum : cutEdges H B L + cutEdges H A L = cutEdges H Lᶜ L :=
    Finset.sum_sdiff hA
  have hB : B.card ≤ 6 := by omega
  have many : ∀ y ∈ O, 7 ≤ (H.neighborFinset y ∩ L).card := by
    intro y hy
    have hsub : H.neighborFinset y ∩ Lᶜ ⊆ B := by
      intro s hs
      obtain ⟨hadj,hsc⟩ := Finset.mem_inter.mp hs
      refine Finset.mem_sdiff.mpr ⟨hsc,?_⟩
      intro hsa
      exact no s (fun hi => Finset.mem_compl.mp hsc (inclus hi))
        (Finset.mem_filter.mp hsa).2 y hy ((mem_neighborFinset H y s).mp hadj).symm
    have hh := Finset.card_le_card hsub
    have hd := degree_split H y (Finset.subset_univ L)
    rw [Finset.inter_univ,hdeg y (Finset.mem_sdiff.mp hy).1] at hd
    change _ + (H.neighborFinset y ∩ Lᶜ).card = 13 at hd
    omega
  have allI : ∀ y ∈ O, H.neighborFinset y ∩ L ⊆ I := by
    intro y hy
    have hm : ∃ i, H.Adj y (C i) := by
      by_contra hn
      have hsub : H.neighborFinset y ∩ L ⊆ O := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2,?_⟩
        intro hzi
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hzi
        exact hn ⟨i,(mem_neighborFinset H y _).mp (Finset.mem_inter.mp hz).1⟩
      have := Finset.card_le_card hsub
      have := many y hy
      omega
    intro z hz
    by_contra hzi
    exact no y (Finset.mem_sdiff.mp hy).2 hm z
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2,hzi⟩)
      ((mem_neighborFinset H y z).mp (Finset.mem_inter.mp hz).1)
  have hcross : 35 ≤ cutEdges H O I := by
    calc
      35 = ∑ _y ∈ O, 7 := by simp [hO]
      _ ≤ _ := Finset.sum_le_sum (fun y hy => (many y hy).trans
        (Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left (allI y hy))))
  have hcycle : 16 ≤ cutEdges H I I := by
    calc
      16 = ∑ _y ∈ I, 2 := by simp [hI]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        let j : Fin 8 := ⟨(i.val+1)%8,by omega⟩
        let l : Fin 8 := ⟨(i.val+7)%8,by omega⟩
        have hne : C j ≠ C l := fun heq => by
          have := congrArg Fin.val (hC.2.1 heq)
          dsimp [j,l] at this; omega
        have hl : H.Adj (C i) (C l) := by
          have hl' : (⟨(l.val+1)%8,by omega⟩ : Fin 8) = i := by
            apply Fin.ext; dsimp [l]; omega
          simpa only [hl'] using (hC.2.2 l).symm
        have hsub : ({C j,C l} : Finset _) ⊆ H.neighborFinset (C i) ∩ I := by
          intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H _ _).mpr (hC.2.2 i),
              Finset.mem_image_of_mem C (Finset.mem_univ _)⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H _ _).mpr hl,
              Finset.mem_image_of_mem C (Finset.mem_univ _)⟩
        simpa [hne] using Finset.card_le_card hsub
  have hs : cutEdges H O I + cutEdges H I I = cutEdges H L I := Finset.sum_sdiff inclus
  have ht : cutEdges H O L + cutEdges H I L = cutEdges H L L := Finset.sum_sdiff inclus
  have hu : 35 ≤ cutEdges H O L := by
    calc
      35 = ∑ _y ∈ O, 7 := by simp [hO]
      _ ≤ _ := Finset.sum_le_sum many
  have hv : cutEdges H L L = 2*(H.induce (L : Set _)).edgeSet.ncard :=
    sum_internal_deg_eq_twice_edges H L
  rw [cutEdges_symm H L I] at hs
  omega

/-- A missing spider with a three-edge arm excludes every cycle of length
at least eight in the normalized high set. -/
theorem no_long_cycle_three {b d : ℕ} (hb : 2 ≤ b) (hd : b ≤ d)
    (H : SimpleGraph Host) (L : Finset Host)
    (hL : L.card = 13) (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (hu : (H.induce (L : Set _)).edgeSet.ncard ≤ 42)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T 3 b d)
    (hnH : ¬T.IsContained H) (c : ℕ) (C : Fin c → (L : Set Host)) (hc : 8 ≤ c) :
    ¬ Cycles.IsSimpleCycle (H.induce (L : Set _)) c C := by
  intro hC
  have hc8 : c = 8 := by
    by_contra h
    have hc13 := Fintype.card_le_of_injective C hC.2.1
    simp [hL] at hc13
    have := D.hm
    have hcyc : Cycles.IsSimpleCycle H c (Subtype.val ∘ C) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC
    have hcut := normalized_handshake (k := 13) H L hL hdeg
    have hsmall := spider_three_of_cycle (k := 13) hb (by omega) (by decide)
      (by omega) hc13 H L hL hdeg T hT D hnH _ hcyc (fun i => (C i).2)
    omega
  subst c
  have hcyc : Cycles.IsSimpleCycle H 8 (Subtype.val ∘ C) :=
    Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC
  obtain ⟨s,hs,hm,y,hy,hsy⟩ := tight_cycle H L hL hdeg hu _ hcyc (fun i => (C i).2)
  exact no_exit hb hd H L hdeg T hT D hnH _ hcyc (fun i => (C i).2) s hs hm y hy hsy

/-- A two-edge arm excludes cycles on nine or more high vertices. -/
theorem no_long_cycle_two {b d : ℕ} (hb : 2 ≤ b) (hd : b ≤ d)
    (H : SimpleGraph Host) (L : Finset Host)
    (hL : L.card = 13) (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hu : (H.induce (L : Set _)).edgeSet.ncard ≤ 42)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T 2 b d)
    (hf : ¬T.IsContained H) (c : ℕ) (C : Fin c → (L : Set Host)) (hc : 9 ≤ c) :
    ¬ Cycles.IsSimpleCycle (H.induce (L : Set _)) c C := by
  intro hC
  have hc13 := Fintype.card_le_of_injective C hC.2.1
  simp [hL] at hc13
  have hcyc : Cycles.IsSimpleCycle H c (Subtype.val ∘ C) :=
    Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC
  have := D.hm
  rcases hc13.eq_or_lt with rfl | h
  · have hcut := normalized_handshake (k := 13) H L hL hdeg
    have hsmall := spider_two_of_hamiltonian_cycle (k := 13) hb (by omega) (by decide)
      H L hL hdeg T hT D hf _ hcyc (fun i => (C i).2)
    omega
  exact hf (spider_two_of_proper_cycle (k := 13) hb (by omega) (by decide)
    (by omega) h H L hL hind hdeg T hT D _ hcyc (fun i => (C i).2))

end Erdos580.Order26
