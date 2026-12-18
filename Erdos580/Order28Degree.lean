import Erdos580.Order28Geometry

open SimpleGraph Erdos580.Order28Cover Erdos580.Spiders
open scoped Classical
namespace Erdos580.Order28

private def step (i : Fin 8) : Fin 8 := ⟨(i.val+1)%8,by omega⟩
private def third (i : Fin 8) := step (step (step i))

/-- A vertex off a longest 8-cycle touches at most four cycle vertices.
At equality it touches one of every pair at distance three. -/
private lemma alternate {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hv : Fintype.card V = 14) {C : Fin 8 → V}
    (hC : Cycles.IsSimpleCycle G 8 C)
    (hno : ∀ c (P : Fin c → V), 9 ≤ c → ¬ Cycles.IsSimpleCycle G c P)
    (z : V) (hz : ∀ i, z ≠ C i) :
    let A := Finset.univ.filter fun i => G.Adj (C i) z
    A.card ≤ 4 ∧ (4 ≤ A.card → ∀ i, G.Adj (C i) z ∨ G.Adj (C (third i)) z) := by
  intro A
  obtain ⟨f,hf,he,hs⟩ := extend_order hv (by decide) C hC.2.1
  have hm := cycle_maximal hC (by decide) (fun d hd D => hno d D hd) hf he
  obtain ⟨j,hj,hz'⟩ := hs z
  have hj8 : 8 ≤ j := by
    by_contra! h
    exact hz ⟨j,h⟩ (hz'.symm.trans (he ⟨j,h⟩))
  have dis : Disjoint A (A.image step) := by
    rw [Finset.disjoint_left]
    intro i hi h
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
    apply hm (code l.val j) (code (step l).val j)
    · rw [blocked,decide_eq_true_eq]
      unfold code
      rw [min_eq_left (show l.val ≤ j by omega),max_eq_right (show l.val ≤ j by omega),
        min_eq_left (show (step l).val ≤ j by omega),max_eq_right (show (step l).val ≤ j by omega)]
      refine ⟨by omega,by omega,by omega,by omega,Or.inl ?_⟩
      rw [show (14*l.val+j)/14 = l.val by omega,
        show (14*(step l).val+j)/14 = (step l).val by omega]
      rfl
    · rw [hit_code (by omega) hj,he,hz']; exact (Finset.mem_filter.mp hl).2
    · rw [hit_code (by omega) hj,he,hz']; exact (Finset.mem_filter.mp hi).2
  have hcard : (A ∪ A.image step).card = A.card + A.card := by
    rw [Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (show Function.Injective step from fin_add_mod_injective (by decide : 0 < 8) 1)]
  have hle := Finset.card_le_univ (A ∪ A.image step)
  rw [Fintype.card_fin] at hle
  refine ⟨by omega,?_⟩
  intro h4 i
  have hu : A ∪ A.image step = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ,Fintype.card_fin];omega)
  have toggle (l : Fin 8) : step l ∈ A ↔ l ∉ A := by
    constructor
    · intro h1 h2
      exact Finset.disjoint_left.mp dis h1 (Finset.mem_image_of_mem step h2)
    intro hn
    have hh : step l ∈ A ∪ A.image step := hu.symm ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hh with h|h
    · exact h
    obtain ⟨m,hm,hm'⟩ := Finset.mem_image.mp h
    have hinj : Function.Injective step := fin_add_mod_injective (by decide) 1
    exact (hn (hinj hm' ▸ hm)).elim
  by_cases h : i ∈ A
  · exact Or.inl (Finset.mem_filter.mp h).2
  have ht : third i ∈ A := by simp only [third,toggle,not_not,h,not_false_eq_true]
  exact Or.inr (Finset.mem_filter.mp ht).2

variable {H : SimpleGraph Vert} {L : Finset Vert} {C : Ring8}
variable {T : SimpleGraph (Fin 13)}

private lemma split_degree (v : Vert) {A B : Finset Vert} (hab : A ⊆ B) :
    (H.neighborFinset v ∩ A).card + (H.neighborFinset v ∩ (B \ A)).card =
      (H.neighborFinset v ∩ B).card := by
  have he : H.neighborFinset v ∩ (B \ A) = (H.neighborFinset v ∩ B) \ (H.neighborFinset v ∩ A) := by
    ext; simp; tauto
  rw [he,add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter Finset.Subset.rfl hab)

/-- Each exit at i restricts neighbors three steps further around the cycle. -/
private lemma restrict_exit (hT : T.IsTree) (D : SpiderDecomp T 2 5 5)
    (hf : ¬T.IsContained H) (hC : Cycles.IsSimpleCycle H 8 C)
    (hL : L.card = 14) (hd : ∀ x ∈ L, (H.neighborFinset x).card = 14)
    (hin : ∀ i, C i ∈ L)
    {i : Fin 8} {y z : Vert} (hy : y ∈ L \ image8 C) (hz : z ∈ L \ image8 C)
    (hne : z ≠ y) (he : H.Adj (C i) y) :
    ¬ H.Adj (C (third i)) z ∧ (H.neighborFinset z ∩ Lᶜ).card ≤ 8 ∧
    (8 ≤ (H.neighborFinset z ∩ Lᶜ).card → H.Adj (C (third i)) y) := by
  have hsub : L \ image8 C ⊆ L \ image8 (turn C i) := by
    intro w hw
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hw,fun h => hn (turn_image C i h)⟩
  have sep := separation hT D hf (turn_cycle hC i) hd (fun _ => hin _)
    (hsub hy) (by rwa [turn_zero])
  have ht : turn C i 3 = C (third i) := by
    unfold turn
    congr 1
    apply Fin.ext
    dsimp [third,step];omega
  rw [ht] at sep
  have hdis := sep.2 z (hsub hz) hne
  have hb := Finset.card_le_card (Finset.union_subset
    (show H.neighborFinset (C (third i)) ∩ Lᶜ ⊆ Lᶜ from Finset.inter_subset_right)
    (show H.neighborFinset z ∩ Lᶜ ⊆ Lᶜ from Finset.inter_subset_right))
  rw [Finset.card_union_of_disjoint hdis] at hb
  have hcomp := Finset.card_compl_add_card L
  rw [Fintype.card_fin] at hcomp
  let v := C (third i)
  have hv : v ∈ image8 C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hi : (image8 C).card = 8 := by simp [image8,Finset.card_image_of_injective _ hC.2.1]
  have hdeg := split_degree (H := H) v (Finset.subset_univ L)
  rw [Finset.inter_univ,hd v (hin _)] at hdeg
  change _ + (H.neighborFinset v ∩ Lᶜ).card = 14 at hdeg
  have hinside : H.neighborFinset v ∩ L ⊆ insert y ((image8 C).erase v) := by
    intro w hw
    obtain ⟨ha,hl⟩ := Finset.mem_inter.mp hw
    have hvw := (mem_neighborFinset H v w).mp ha
    by_cases h : w = y
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨hvw.ne.symm,
      Classical.byContradiction fun hn => sep.1 w (hsub (Finset.mem_sdiff.mpr ⟨hl,hn⟩)) h hvw⟩))
  have hc := Finset.card_erase_of_mem hv
  have hle := (Finset.card_le_card hinside).trans (Finset.card_insert_le _ _)
  change (H.neighborFinset v ∩ Lᶜ).card + _ ≤ _ at hb
  refine ⟨sep.1 z (hsub hz) hne,by omega,?_⟩
  intro h8
  by_contra hn
  have hu : H.neighborFinset v ∩ L ⊆ (image8 C).erase v := by
    intro w hw
    exact (Finset.mem_insert.mp (hinside hw)).resolve_left (fun h => hn
      (h ▸ (mem_neighborFinset H v w).mp (Finset.mem_inter.mp hw).1))
  have := Finset.card_le_card hu
  omega

/-- If the spider is missing, the six outside vertices induce minimum degree three. -/
lemma outer_degree (hT : T.IsTree) (D : SpiderDecomp T 2 5 5)
    (hf : ¬T.IsContained H) (hL : L.card = 14)
    (hd : ∀ x ∈ L, (H.neighborFinset x).card = 14)
    {P : Fin 8 → (L : Set Vert)} (hP : Cycles.IsSimpleCycle (H.induce (L : Set _)) 8 P)
    (hno : ∀ c (Q : Fin c → (L : Set Vert)), 9 ≤ c →
      ¬ Cycles.IsSimpleCycle (H.induce (L : Set _)) c Q)
    (hex : ∃ i y, y ∈ L \ image8 (Subtype.val ∘ P) ∧ H.Adj (P i).val y) :
    let O := L \ image8 (Subtype.val ∘ P)
    ∀ z ∈ O, (∃ i, H.Adj (P i).val z) ∧ 3 ≤ (H.neighborFinset z ∩ O).card := by
  intro O
  let R : Ring8 := Subtype.val ∘ P
  have hc : Cycles.IsSimpleCycle H 8 R :=
    Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hP
  have hin : ∀ i, R i ∈ L := fun i => (P i).2
  have hsub : image8 R ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hin i
  have hO : O.card = 6 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    have hi : (image8 R).card = 8 := by simp [image8,Finset.card_image_of_injective _ hc.2.1]
    change (L \ image8 R).card = 6;omega
  have reach : ∀ i y, y ∈ O → H.Adj (R i) y →
      ∀ z ∈ O, z ≠ y → ∃ j, H.Adj (R j) z := by
    intro i y hy hi z hz hne
    have hr := restrict_exit hT D hf hc hL hd hin hy hz hne hi
    have hdeg := split_degree (H := H) z (Finset.subset_univ L)
    rw [Finset.inter_univ,hd z (Finset.mem_sdiff.mp hz).1] at hdeg
    change _ + (H.neighborFinset z ∩ Lᶜ).card = 14 at hdeg
    by_contra! h
    have hsmall : H.neighborFinset z ∩ L ⊆ O.erase z := by
      intro w hw
      obtain ⟨ha,hl⟩ := Finset.mem_inter.mp hw
      have ha' := (mem_neighborFinset H z w).mp ha
      refine Finset.mem_erase.mpr ⟨ha'.ne.symm,Finset.mem_sdiff.mpr ⟨hl,?_⟩⟩
      intro hw'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw'
      exact h j ha'.symm
    have hle := Finset.card_le_card hsmall
    rw [Finset.card_erase_of_mem hz,hO] at hle
    omega
  have touch : ∀ z ∈ O, ∃ i, H.Adj (R i) z := by
    obtain ⟨i,y,hy,hi⟩ := hex
    intro z hz
    by_cases h : z = y
    · exact ⟨i,h.symm ▸ hi⟩
    exact reach i y hy hi z hz h
  intro z hz
  refine ⟨touch z hz,?_⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (O.erase z).card by
    rw [Finset.card_erase_of_mem hz,hO];decide)
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨i,hi⟩ := touch y hy
  have hr := restrict_exit hT D hf hc hL hd hin hy hz hne.symm hi
  have hdeg := split_degree (H := H) z (Finset.subset_univ L)
  rw [Finset.inter_univ,hd z (Finset.mem_sdiff.mp hz).1] at hdeg
  change _ + (H.neighborFinset z ∩ Lᶜ).card = 14 at hdeg
  let Z : (L : Set Vert) := ⟨z,(Finset.mem_sdiff.mp hz).1⟩
  have hn : ∀ j, Z ≠ P j := fun j h => (Finset.mem_sdiff.mp hz).2
    (show z ∈ image8 R by
      have hh : z = R j := congrArg Subtype.val h
      rw [hh]; exact Finset.mem_image_of_mem R (Finset.mem_univ _))
  have alt := alternate (by simp [hL]) hP hno Z hn
  let A := Finset.univ.filter (fun j => (H.induce (L : Set _)).Adj (P j) Z)
  have hsmall : H.neighborFinset z ∩ image8 R ⊆ A.image R := by
    intro w hw
    obtain ⟨ha,hm⟩ := Finset.mem_inter.mp hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem R (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((mem_neighborFinset H z _).mp ha).symm⟩)
  have hle := (Finset.card_le_card hsmall).trans Finset.card_image_le
  have h4 : A.card ≤ 4 := alt.1
  have hs : (H.neighborFinset z ∩ image8 R).card + (H.neighborFinset z ∩ O).card =
      (H.neighborFinset z ∩ L).card := split_degree z hsub
  by_contra! h
  have hstep := hr.2.2 (by omega)
  have hr' := restrict_exit hT D hf hc hL hd hin hy hz hne.symm hstep
  rcases alt.2 (show 4 ≤ A.card by omega) (third i) with h1 | h2
  · exact hr.1 h1
  · exact hr'.1 h2

end Erdos580.Order28
