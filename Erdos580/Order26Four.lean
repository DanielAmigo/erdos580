import Erdos580.Order26Five

open SimpleGraph Erdos580.Bipartite Erdos580.Order13 Erdos580.Order28
open scoped Classical
namespace Erdos580.Order26

/-- At the cut threshold, every eligible vertex must meet all of U. -/
private lemma full_columns (H : SimpleGraph Host) (U : Finset Host) (hu : U.card = 13)
    (b : ℕ) (hcut : 65 + 8*b ≤ cutEdges H U Uᶜ)
    (hd : (eligible H U 6).card ≤ b) :
    (eligible H U 6).card = b ∧ ∀ y ∈ eligible H U 6, U ⊆ H.neighborFinset y := by
  let d (y : Host) := (H.neighborFinset y ∩ U).card
  let f (y : Host) := 5 + if 6 ≤ d y then 8 else 0
  have le (y) (_ : y ∈ Uᶜ) : d y ≤ f y := by
    have ub : d y ≤ 13 := (Finset.card_le_card Finset.inter_subset_right).trans hu.le
    unfold f
    split <;> omega
  have hs : Uᶜ.card = 13 := by
    have := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at this
    omega
  have eq : ∑ y ∈ Uᶜ, f y = 65 + 8*(eligible H U 6).card := by
    unfold f
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,hs,mul_comm _ 8]
    rfl
  rw [cutEdges_symm] at hcut
  change 65 + 8*b ≤ ∑ y ∈ Uᶜ, d y at hcut
  have up := Finset.sum_le_sum le
  refine ⟨by omega,?_⟩
  intro y hy
  have hy' := (Finset.mem_filter.mp hy).1
  have he : d y = 13 := by
    have heq : d y = f y := by
      by_contra hn
      have := Finset.sum_lt_sum le ⟨y,hy',lt_of_le_of_ne (le y hy') hn⟩
      omega
    have h6 : 6 ≤ d y := (Finset.mem_filter.mp hy).2
    simpa [f,h6] using heq
  have same := Finset.eq_of_subset_of_card_le (show H.neighborFinset y ∩ U ⊆ U from
    Finset.inter_subset_right) (show U.card ≤ d y by omega)
  exact fun z hz => (Finset.mem_inter.mp (show z ∈ H.neighborFinset y ∩ U by rwa [same])).1

/-- Move a high vertex with six internal neighbors to the opposite side.
Together with the full columns, this gives a complete bipartite core. -/
lemma move_vertex (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 13)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    {a b : ℕ} (hp : (side s true).card = 6)
    (ha : (part T s true).card = a+1) (hb : (part T s false).card = b+1)
    (ha' : a ≤ 5) (he : 36 ≤ (H.induce (U : Set _)).edgeSet.ncard)
    (hcut : 65 + 8*b ≤ cutEdges H U Uᶜ) (hd : (eligible H U 6).card ≤ b) : False := by
  obtain ⟨heq,hfull⟩ := full_columns H U hU b hcut hd
  have hex : ∃ v ∈ U, 6 ≤ (H.neighborFinset v ∩ U).card := by
    by_contra! h
    have hsum : Kopylov.inducedDoubleEdges H U ≤ ∑ _v ∈ U, 5 :=
      Finset.sum_le_sum (fun v hv => Nat.le_of_lt_succ (h v hv))
    have hh : Kopylov.inducedDoubleEdges H U = 2*(H.induce (U : Set _)).edgeSet.ncard :=
      sum_internal_deg_eq_twice_edges H U
    rw [Finset.sum_const,smul_eq_mul,hU] at hsum
    omega
  obtain ⟨v,hv,h6⟩ := hex
  let A := H.neighborFinset v ∩ U
  let B := insert v (eligible H U 6)
  have haU : A ⊆ U.erase v := by
    intro x hx
    obtain ⟨hx',hxU⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset H v x).mp hx').ne.symm,hxU⟩
  have hadj (x) (hx : x ∈ A) (y) (hy : y ∈ B) : H.Adj y x := by
    obtain ⟨hx',hxU⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hy with rfl|hy'
    · exact (mem_neighborFinset H _ _).mp hx'
    · exact (mem_neighborFinset H _ _).mp (hfull y hy' hxU)
  have hB : B ⊆ eligible H (U.erase v) 6 := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ?_,h6.trans (Finset.card_le_card ?_)⟩
    · intro he'
      obtain ⟨hne,hyU⟩ := Finset.mem_erase.mp he'
      exact Finset.mem_compl.mp (Finset.mem_filter.mp ((Finset.mem_insert.mp hy).resolve_left hne)).1 hyU
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H _ _).mpr (hadj x hx y hy),haU hx⟩
  have hbc : B.card = b+1 := by
    have hn : v ∉ eligible H U 6 := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hv
    unfold B
    rw [Finset.card_insert_of_notMem hn,heq]
  apply no_core H (U.erase v) (fun x hx => hu x (Finset.mem_erase.mp hx).2) T hT hf s hs hp ha hb
  have hac : a+1 ≤ A.card := (show a+1 ≤ 6 by omega).trans h6
  refine ⟨A,B,haU,hB,hac,hbc.ge,?_,?_⟩
  · intro x hx
    apply hbc.ge.trans
    exact Finset.card_le_card (fun y hy =>
      Finset.mem_inter.mpr ⟨(mem_neighborFinset H _ _).mpr (hadj x hx y hy).symm,hy⟩)
  · intro y hy
    apply hac.trans
    exact Finset.card_le_card (fun x hx =>
      Finset.mem_inter.mpr ⟨(mem_neighborFinset H _ _).mpr (hadj x hx y hy),hx⟩)

/-- Strict edge bounds when the four leaves split 2+2 or 3+1. -/
theorem four_strict (H : SimpleGraph Host) (U : Finset Host) (hU : U.card = 13)
    (hu : ∀ v ∈ U, (H.neighborFinset v).card = 13)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (hf : ¬T.IsContained H)
    (s : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (hr : (internal T)ᶜ.card = 4) (hp : (side s true).card = 6)
    (h : Residual 13 4 ((internal T)ᶜ.filter (fun v => s v = false)).card
      6 (H.induce (U : Set _)).edgeSet.ncard) :
    4*((internal T)ᶜ.filter (fun v => s v = false)).card + 29 ≤
      (H.induce (U : Set _)).edgeSet.ncard ∨
    ((internal T)ᶜ.filter (fun v => s v = false)).card = 4 := by
  have hh := normalized_handshake H U hU hu
  have hcol := Quadratic.color_partition (internal T)ᶜ s
  have hab : (side s true).card + (side s false).card = 13 := by
    simpa [side] using Quadratic.color_partition Finset.univ s
  have ht := part_size T s true
  have ht' := part_size T s false
  have he : (eligible H U 6).card ≤ 13 := by
    have hcomp := Finset.card_compl_add_card U
    rw [Fintype.card_fin] at hcomp
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
  unfold Residual at h
  by_contra! hn
  by_cases h2 : ((internal T)ᶜ.filter (fun v => s v = false)).card = 2
  · have ha : (part T s true).card = 3+1 := by omega
    have hb : (part T s false).card = 4+1 := by omega
    have := eligible_bound H U hU (by decide : 3 ≤ 13) (no_core H U hu T hT hf s hs hp ha hb)
    exact move_vertex H U hU hu T hT hf s hs hp ha hb (by decide) (by omega) (by omega) (by omega)
  · have ha : (part T s true).card = 4+1 := by omega
    have hb : (part T s false).card = 3+1 := by omega
    have := eligible_bound H U hU (by decide : 4 ≤ 13) (no_core H U hu T hT hf s hs hp ha hb)
    exact move_vertex H U hU hu T hT hf s hs hp ha hb (by decide) (by omega) (by omega) (by omega)

def FourCases (b p e : ℕ) : Prop :=
  (b = 2 ∧ p = 6 ∧ 37 ≤ e ∧ e ≤ 45) ∨
  (b = 3 ∧ p = 6 ∧ 41 ≤ e ∧ e ≤ 45) ∨
  (b = 4 ∧ p = 5 ∧ e = 45) ∨
  (b = 4 ∧ p = 6 ∧ 44 ≤ e ∧ e ≤ 45)

/-- Normalized obstructions for the remaining four-leaf trees at orders 26 and 27. -/
theorem four_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 13) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hr : (internal T)ᶜ.card = 4) (hf : ¬T.IsContained G) :
    ∃ (s : Fin 13 → Bool) (H : SimpleGraph Host) (U : Finset Host),
      (∀ u v, T.Adj u v → s u ≠ s v) ∧ U.card = 13 ∧
      (∀ v ∈ U, (H.neighborFinset v).card = 13) ∧
      (∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ H.Adj x y) ∧ ¬T.IsContained H ∧
      ¬(core T).IsContained (H.induce (U : Set _)) ∧
      FourCases ((internal T)ᶜ.filter (fun v => s v = false)).card
        (side s true).card (H.induce (U : Set _)).edgeSet.ncard := by
  have hh := residual_of_missing G hG (by omega) T hT hf
  rw [hn,hr] at hh
  obtain ⟨s,H,U,hs,hU,hu,hi,hfree,hc,h⟩ := hh
  refine ⟨s,H,U,hs,hU,hu,hi,hfree,hc,?_⟩
  unfold FourCases
  by_cases hp : (side s true).card = 6
  · rw [hp] at h
    have := four_strict H U hU hu T hT hfree s hs hr hp h
    unfold Residual at h
    omega
  · unfold Residual at h
    omega

end Erdos580.Order26
