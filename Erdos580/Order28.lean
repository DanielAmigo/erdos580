import Erdos580.Order13

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.Order28

/-- At the equality threshold the cut must still be strictly smaller than 84.
At least one vertex outside the cycle has a neighbor across the cut, and
that neighbor can have at most five neighbors on the high-degree side. -/
private lemma strict_cut {b d c : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (hs : b+d = 9)
    (H : SimpleGraph (Fin 28)) (L : Finset (Fin 28)) (hL : L.card = 14)
    (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 14)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T 3 b d)
    (hf : ¬T.IsContained H) (hc : 9 ≤ c) (hu : c ≤ 13)
    (C : Fin c → Fin 28) (hC : Cycles.IsSimpleCycle H c C) (hin : ∀ i, C i ∈ L) :
    Bipartite.cutEdges H L Lᶜ < 84 := by
  let I := Finset.univ.image C
  have hi : I.card = c := by simp [I,Finset.card_image_of_injective _ hC.2.1]
  have hsub : I ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hin i
  have hdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hp : 0 < c := by omega
  have bound : ∀ s ∈ Lᶜ, (H.neighborFinset s ∩ L).card ≤ 6 ∧
      (6 ≤ (H.neighborFinset s ∩ L).card → H.neighborFinset s ∩ L ⊆ I) := by
    intro s hsc
    by_cases hm : ∃ i, H.Adj s (C i)
    · obtain ⟨i,hi'⟩ := hm
      have hinside : H.neighborFinset s ∩ L ⊆ I := by
        intro y hy
        obtain ⟨hadj,hyL⟩ := Finset.mem_inter.mp hy
        by_contra hn
        have hfree : y ∉ cycleCoreSet hp C i b d := by
          intro h
          rcases Finset.mem_union.mp h with h | h <;>
            obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h <;>
            exact hn (Finset.mem_image_of_mem C (Finset.mem_univ _))
        exact hf (embed_spider_from_cycle_bridge (k := 14) (Or.inr rfl) hb hd (by decide)
          (by omega) H L hdeg T hT D C hC hin i s y hsc hyL hfree hi'.symm
          ((mem_neighborFinset H s y).mp hadj))
      refine ⟨?_,fun _ => hinside⟩
      let A := Finset.univ.filter (fun j => H.Adj s (C j))
      have ha : H.neighborFinset s ∩ L ⊆ A.image C := by
        intro y hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hinside hy)
        exact Finset.mem_image_of_mem C (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(mem_neighborFinset H s _).mp (Finset.mem_inter.mp hy).1⟩)
      let f : Fin c → Fin c := fun j => ⟨(j.val+b)%c,Nat.mod_lt _ hp⟩
      have disj : Disjoint A (A.image f) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj'
        exact hf (embed_spider_from_cycle_bridge (k := 14) (Or.inr rfl) hb hd (by decide)
          (by omega) H L hdeg T hT D C hC hin l s (C (f l)) hsc (hin _)
          (shift_b_not_mem_cycleCoreSet hp hC.2.1 l (by omega) (by omega) (by omega))
          ((Finset.mem_filter.mp hl).2).symm (Finset.mem_filter.mp hj).2)
      have hsize := Finset.card_le_univ (A ∪ A.image f)
      rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ (fin_add_mod_injective hp b),
        Fintype.card_fin] at hsize
      have hle := (Finset.card_le_card ha).trans Finset.card_image_le
      omega
    · have hsmall : H.neighborFinset s ∩ L ⊆ L \ I := by
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2,?_⟩
        intro hy'
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy'
        exact hm ⟨j,(mem_neighborFinset H s _).mp (Finset.mem_inter.mp hy).1⟩
      have := Finset.card_le_card hsmall
      exact ⟨by omega,fun he => by omega⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (L \ I).card by omega)
  obtain ⟨hyL,hn⟩ := Finset.mem_sdiff.mp hy
  have hex : ¬ H.neighborFinset y ⊆ L := by
    intro h
    have hh := Finset.eq_of_subset_of_card_le h (by rw [hdeg y hyL,hL])
    exact H.loopless.irrefl y ((mem_neighborFinset H y y).mp (hh.symm ▸ hyL))
  obtain ⟨s,hsy,hsc⟩ := Finset.not_subset.mp hex
  have hS : Lᶜ.card = 14 := by
    have := Finset.card_compl_add_card L
    rw [Fintype.card_fin] at this
    omega
  rw [Bipartite.cutEdges_symm]
  calc
    _ < ∑ _s ∈ Lᶜ, 6 := by
      apply Finset.sum_lt_sum (fun s hs => (bound s hs).1)
      refine ⟨s,Finset.mem_compl.mpr hsc,?_⟩
      by_contra! h
      exact hn ((bound s (Finset.mem_compl.mpr hsc)).2 h
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset H s y).mpr
          ((mem_neighborFinset H y s).mp hsy).symm,hyL⟩))
    _ = 84 := by simp [hS]

/-- Edge bound for circumference at most eight, through order 14. -/
def bound8 (n : ℕ) : ℕ :=
  if n ≤ 8 then n*(n-1)/2 else 28 + (n-7)*(n-8)/2

private lemma split_bound : ∀ i j : Fin 15, i.val + j.val + 1 ≤ 14 →
    bound8 (i.val+1) + bound8 (j.val+1) ≤ bound8 (i.val+j.val+1) := by
  decide +kernel

theorem circumference_eight (n : ℕ) (hn : n ≤ 14) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hv : Fintype.card V = n)
    (hno : ∀ c (C : Fin c → V), 9 ≤ c → ¬ Cycles.IsSimpleCycle G c C) :
    G.edgeSet.ncard ≤ bound8 n := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h : n ≤ 8
    · have hh := Order25Structure.edgeSet_ncard_le_clique G
      rw [hv] at hh
      rw [bound8,if_pos h]
      omega
    by_cases h2 : Kopylov.IsTwoConnected G
    · have hh := KopylovGeneral.kopylov_2connected_no_C9 (by omega) G h2 hno
      rw [hv] at hh
      apply hh.trans
      have : 9 ≤ n := by omega
      interval_cases n <;> decide
    unfold Kopylov.IsTwoConnected at h2
    have hex : ¬ ∀ v : V, (G.induce {x : V | x ≠ v}).Connected :=
      fun hconn => h2 ⟨by omega,hconn⟩
    push Not at hex
    obtain ⟨v,hv'⟩ := hex
    obtain ⟨A,B,hA,hB,_,ha,hb,hs,_,he⟩ := Kopylov.split_at_cut_vertex (by omega) hv'
    have piece : ∀ S : Finset V, v ∉ S → S.card+1 < n →
        Kopylov.inducedDoubleEdges G (insert v S) ≤ 2 * bound8 (S.card+1) := by
      intro S hmem hlt
      let W := insert v S
      have hc : Fintype.card (W : Set V) = S.card+1 := by simp [W,hmem]
      have hsum : Kopylov.inducedDoubleEdges G W = 2*(G.induce (W : Set V)).edgeSet.ncard :=
        Bipartite.sum_internal_deg_eq_twice_edges G W
      rw [hsum]
      exact Nat.mul_le_mul_left 2 (ih _ hlt (by omega) _ hc
        (fun c C hl hC => hno c (Subtype.val ∘ C) hl
          (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)))
    have h1 := piece A hA (by omega)
    have h2' := piece B hB (by omega)
    have h3 : bound8 (A.card+1) + bound8 (B.card+1) ≤ bound8 n := by
      rw [← hv,← hs]
      exact split_bound ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by dsimp;omega)
    omega

/-- For either short arm, a missing spider rules out all cycles of length
at least nine and hence all edge counts above 49 in the high-degree set. -/
theorem short_arm_obstruction {a b d : ℕ} (ha : a = 2 ∨ a = 3)
    (hab : a ≤ b) (hbd : b ≤ d)
    (H : SimpleGraph (Fin 28)) (L : Finset (Fin 28)) (hL : L.card = 14)
    (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 14)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (he : (H.induce (L : Set _)).edgeSet.ncard ≤ 56)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T a b d)
    (hf : ¬T.IsContained H) :
    (H.induce (L : Set _)).edgeSet.ncard ≤ 49 ∧
    ∀ c (C : Fin c → (L : Set (Fin 28))), 9 ≤ c →
      ¬ Cycles.IsSimpleCycle (H.induce (L : Set _)) c C := by
  have hcard : Fintype.card (L : Set (Fin 28)) = 14 := by simp [hL]
  have hsum := D.hm
  have hlow := Bipartite.normalized_eL_lower (k := 14) (by decide) (by decide)
    H L hL hind hdeg T hT hf
  have proper : ∀ c (C : Fin c → (L : Set (Fin 28))), 9 ≤ c → c ≤ 13 →
      ¬ Cycles.IsSimpleCycle (H.induce (L : Set _)) c C := by
    intro c C hl hu hC
    have hc : Cycles.IsSimpleCycle H c (Subtype.val ∘ C) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC
    rcases ha with rfl | rfl
    · exact hf (spider_two_of_proper_cycle (k := 14) (by omega) (by omega) (by decide)
        (by omega) (by omega) H L hL hind hdeg T hT D _ hc (fun i => (C i).2))
    have ht := strict_cut (by omega) (by omega) (by omega) H L hL hdeg T hT D hf
      hl hu _ hc (fun i => (C i).2)
    have hh := Bipartite.normalized_handshake (k := 14) H L hL hdeg
    omega
  have no : ∀ c (C : Fin c → (L : Set (Fin 28))), 9 ≤ c →
      ¬ Cycles.IsSimpleCycle (H.induce (L : Set _)) c C := by
    intro c C hl hC
    by_cases h : c ≤ 13
    · exact proper c C hl h hC
    have hu := Fintype.card_le_of_injective C hC.2.1
    rw [Fintype.card_fin,hcard] at hu
    have h14 : c = 14 := by omega
    subst c
    obtain ⟨j,P,hj,hj',hP⟩ := Cycles.non_diagonal_cycle_of_even_edges
      (by decide) (by decide) hcard hC (by omega)
    exact proper j P (by omega) (by omega) hP
  exact ⟨circumference_eight 14 (by decide) _ hcard no,no⟩

private lemma even_leaves {m a b d : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (D : SpiderDecomp T a b d) (ea : Even a) (eb : Even b) (ed : Even d)
    (side : Fin m → Bool) (hbip : ∀ x y, T.Adj x y → side x ≠ side y)
    (R : Finset (Fin m)) (hr : ∀ x, T.degree x = 1 → x ∈ R) :
    ∃ c : Bool, 3 ≤ (R.filter (fun x => side x = c)).card := by
  have ha := D.ha
  have hb := D.hb
  have hd := D.hd
  let root := D.p₁ ⟨0, by omega⟩
  let l₁ := D.p₁ ⟨a, by omega⟩
  let l₂ := D.p₂ ⟨b, by omega⟩
  let l₃ := D.p₃ ⟨d, by omega⟩
  have h12 : l₁ ≠ l₂ := D.hdisj₁₂ ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h13 : l₁ ≠ l₃ := D.hdisj₁₃ ⟨a, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h23 : l₂ ≠ l₃ := D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hdeg1 : T.degree l₁ = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨D.p₁ ⟨a - 1, by omega⟩, by
        have h := (D.hp₁.2 ⟨a - 1, by omega⟩).symm
        convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₁_unique_adj hT⟩
  have hdeg2 : T.degree l₂ = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨D.p₂ ⟨b - 1, by omega⟩, by
        have h := (D.hp₂.2 ⟨b - 1, by omega⟩).symm
        convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₂_unique_adj hT⟩
  have hdeg3 : T.degree l₃ = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨D.p₃ ⟨d - 1, by omega⟩, by
        have h := (D.hp₃.2 ⟨d - 1, by omega⟩).symm
        convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₃_unique_adj hT⟩
  have hparity : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
      q ⟨0, by omega⟩ = root →
      ∀ t : Fin (r + 1), side (q t) = if Even t.1 then side root else !(side root) := by
    intro r q hq hq0 t
    induction t using Fin.induction with
    | zero =>
      have h0 : (0 : Fin (r + 1)) = ⟨0, by omega⟩ := rfl
      rw [h0, hq0]; simp
    | succ s ih =>
      have hne := hbip _ _ (hq.2 s)
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      have hev : Even (s.1 + 1) ↔ ¬ Even s.1 := by simp [Nat.even_add_one]
      by_cases hs : Even s.1
      · rw [if_pos hs] at ih; rw [if_neg (by simpa [hev] using hs)]
        cases h0 : side root <;> cases h1 : side (q s.succ) <;> simp_all
      · rw [if_neg hs] at ih; rw [if_pos (by simpa [hev] using hs)]
        cases h0 : side root <;> cases h1 : side (q s.succ) <;> simp_all
  have e₁ : side l₁ = side root := by
    unfold l₁
    rw [hparity a D.p₁ D.hp₁ rfl,if_pos ea]
  have e₂ : side l₂ = side root := by
    unfold l₂
    rw [hparity b D.p₂ D.hp₂ D.hroot₁₂.symm,if_pos eb]
  have e₃ : side l₃ = side root := by
    unfold l₃
    rw [hparity d D.p₃ D.hp₃ D.hroot₁₃.symm,if_pos ed]
  refine ⟨side root,?_⟩
  have hsub : ({l₁,l₂,l₃} : Finset _) ⊆ R.filter (fun x => side x = side root) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hr _ hdeg1,e₁⟩
    · exact Finset.mem_filter.mpr ⟨hr _ hdeg2,e₂⟩
    · exact Finset.mem_filter.mpr ⟨hr _ hdeg3,e₃⟩
  simpa [h12,h13,h23] using Finset.card_le_card hsub

/-- This covers the two sorted triples (2,2,8) and (2,4,6). -/
theorem erdos_580_fc_even_short {n b d : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (D : SpiderDecomp T 2 b d) (hb : 2 ≤ b) (hbd : b ≤ d) (eb : Even b) (ed : Even d) :
    T.IsContained G := by
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨s,H,L,hs,hL,hdeg,hind,hnH,_,hr⟩ := hh
  let R := (Order13.internal T)ᶜ
  have hmem : ∀ x, T.degree x = 1 → x ∈ R := by
    intro x hx
    simp [R,hx]
  obtain ⟨c,hc⟩ := even_leaves T hT D ⟨1,rfl⟩ eb ed s hs R hmem
  have hp := Quadratic.color_partition R s
  change Order13.Residual 14 R.card (R.filter (fun x => s x = false)).card _ _ at hr
  have he : 50 ≤ (H.induce (L : Set _)).edgeSet.ncard ∧ (H.induce (L : Set _)).edgeSet.ncard ≤ 56 := by
    rcases hr with ⟨hk,_⟩ | ⟨_,hr⟩ | ⟨hk,_⟩
    · omega
    · rcases hr with h | h | h <;> cases c <;> omega
    · omega
  have hh := short_arm_obstruction (Or.inl rfl) hb hbd H L hL hdeg hind he.2 T hT D hnH
  omega

end Erdos580.Order28
