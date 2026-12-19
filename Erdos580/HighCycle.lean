import Erdos580.Order25Structure

/-! Cycles covering a prescribed set. The closing argument follows the
shortest covering cycle method in section 4 of jagaroth-andromeda's
orders 32 and 33 manuscript. Here the order and set size are arbitrary. -/
open SimpleGraph Erdos580.Kopylov Erdos580.KopylovGeneral
open scoped Classical
namespace Erdos580.HighCycle

private lemma close_inside {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (Q : Fin (m+1) → V) (hQ_s : IsSPath H m Q) (hQ_surj : Function.Surjective Q)
    (hdeg_sum : m+1 ≤ H.degree (Q ⟨0,by omega⟩) + H.degree (Q ⟨m,by omega⟩)) :
    ∃ (c : ℕ) (C : Fin c → V), m+1 ≤ c ∧ Cycles.IsSimpleCycle H c C := by
  let A : Finset ℕ := (Finset.Ico 1 (m + 1)).filter (fun i =>
    ∃ hi : i ≤ m, H.Adj (Q ⟨0, by omega⟩) (Q ⟨i, by omega⟩))
  let B : Finset ℕ := (Finset.range m).filter (fun j =>
    ∃ hj : j < m, H.Adj (Q ⟨m, by omega⟩) (Q ⟨j, by omega⟩))
  have hA_card : H.degree (Q ⟨0, by omega⟩) ≤ A.card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w => (Classical.choose (hQ_surj w)).1) ?_ ?_
    · intro w hw
      let idx := Classical.choose (hQ_surj w)
      have hidx : Q idx = w := Classical.choose_spec (hQ_surj w)
      have hadj : H.Adj (Q ⟨0, by omega⟩) w := (mem_neighborFinset H _ w).mp hw
      have hpos : 1 ≤ idx.1 := by
        by_contra h0; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this] at hidx; exact hadj.ne hidx
      have hle : idx.1 ≤ m := Nat.lt_succ_iff.mp idx.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, idx.2⟩, ⟨hle, by rw [hidx]; exact hadj⟩⟩
    · intro w1 _ w2 _ heq
      rw [← Classical.choose_spec (hQ_surj w1), ← Classical.choose_spec (hQ_surj w2)]
      exact congrArg Q (Fin.ext heq)
  have hB_card : H.degree (Q ⟨m, by omega⟩) ≤ B.card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w => (Classical.choose (hQ_surj w)).1) ?_ ?_
    · intro w hw
      let idx := Classical.choose (hQ_surj w)
      have hidx : Q idx = w := Classical.choose_spec (hQ_surj w)
      have hadj : H.Adj (Q ⟨m, by omega⟩) w := (mem_neighborFinset H _ w).mp hw
      have hlt : idx.1 < m := by
        by_contra hge; have : idx = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this] at hidx; exact hadj.ne hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨hlt, by rw [hidx]; exact hadj⟩⟩
    · intro w1 _ w2 _ heq
      rw [← Classical.choose_spec (hQ_surj w1), ← Classical.choose_spec (hQ_surj w2)]
      exact congrArg Q (Fin.ext heq)
  have hcross : ∃ j ∈ B, ∃ i ∈ A, j < i := by
    let B' := B.image (· + 1)
    have hB'_card : B'.card = B.card := Finset.card_image_of_injective _ (fun a b h => by omega)
    have hA_sub : A ⊆ Finset.Ico 1 (m + 1) := Finset.filter_subset _ _
    have hB'_sub : B' ⊆ Finset.Ico 1 (m + 1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hnot_disj : ¬ Disjoint A B' := by
      intro hdisj
      have h1 := Finset.card_le_card (Finset.union_subset hA_sub hB'_sub)
      rw [Finset.card_union_of_disjoint hdisj, hB'_card, Nat.card_Ico] at h1
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨i, hiA, hiB'⟩ := hnot_disj
    obtain ⟨j, hjB, hij⟩ := Finset.mem_image.mp hiB'
    exact ⟨j, hjB, i, hiA, by omega⟩
  obtain ⟨c, C, hc_ge, hCcyc⟩ := path_cycle_of_overlap (by omega) hQ_s A B
    (fun i hi => ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩)
    (fun j hj => (Finset.mem_filter.mp hj).2) hcross
  exact ⟨c,C,by omega,hCcyc⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

def Covers (H : SimpleGraph V) (L : Finset V) (c : ℕ) : Prop :=
  ∃ C : Fin c → V, Cycles.IsSimpleCycle H c C ∧ ∀ x ∈ L, ∃ i, C i = x

private lemma close_path (H : SimpleGraph V) (L : Finset V) {m : ℕ} (hm : 2 ≤ m)
    (Q : Fin (m+1) → V) (hQ : IsSPath H m Q)
    (hc : ∀ x ∈ L, ∃ i, Q i = x)
    (hd : Fintype.card V ≤ H.degree (Q ⟨0,by omega⟩) + H.degree (Q ⟨m,by omega⟩)) :
    ∃ c, Covers H L c := by
  let W := Finset.univ.image Q
  let a : Fin (m+1) := ⟨0,by omega⟩
  let b : Fin (m+1) := ⟨m,by omega⟩
  by_cases outside : ∃ z ∉ W, H.Adj (Q a) z ∧ H.Adj (Q b) z
  · obtain ⟨z,hz,haz,hbz⟩ := outside
    have ne (i) : Q i ≠ z := fun e => hz (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
    let C (i : Fin (m+2)) := if hi : i.val < m+1 then Q ⟨i.val,hi⟩ else z
    refine ⟨m+2,C,⟨by omega,?_,?_⟩,?_⟩
    · intro i j e
      unfold C at e
      split_ifs at e
      · have hx := congrArg Fin.val (hQ.1 e)
        exact Fin.ext hx
      · exact (ne _ e).elim
      · exact (ne _ e.symm).elim
      · exact Fin.ext (by omega)
    · intro i
      by_cases h : i.val < m
      · have ht : i.val + 1 < m+2 := by omega
        simp only [C,Nat.mod_eq_of_lt ht,dif_pos (show i.val < m+1 by omega),
          dif_pos (show i.val+1 < m+1 by omega)]
        exact hQ.2 ⟨i.val,h⟩
      by_cases h' : i.val = m
      · have eq : i = ⟨m,by omega⟩ := Fin.ext h'
        rw [eq]
        simpa only [C,b,Nat.mod_eq_of_lt (show m+1 < m+2 by omega),
          dif_pos (show m < m+1 by omega),dif_neg (Nat.lt_irrefl (m+1))] using hbz
      have eq : i = ⟨m+1,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [eq]
      simpa only [C,a,Nat.mod_self,dif_neg (Nat.lt_irrefl (m+1)),
        dif_pos (show 0 < m+1 by omega)] using haz.symm
    · intro x hx
      obtain ⟨i,rfl⟩ := hc x hx
      exact ⟨⟨i.val,by omega⟩,by simp only [C,dif_pos i.isLt]⟩
  let G := H.comap Q
  let out (i) := H.neighborFinset (Q i) \ W
  have bound (i) : H.degree (Q i) ≤ G.degree i + (out i).card := by
    have sub : H.neighborFinset (Q i) ∩ W ⊆ (G.neighborFinset i).image Q := by
      intro x hx
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h2
      exact Finset.mem_image.mpr ⟨j,(mem_neighborFinset G _ _).mpr
        ((mem_neighborFinset H _ _).mp h1),rfl⟩
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    have he := Finset.card_sdiff_add_card_inter (H.neighborFinset (Q i)) W
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    unfold out
    omega
  have dis : Disjoint (out a) (out b) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hx',hxw⟩ := Finset.mem_sdiff.mp hx
    exact outside ⟨x,hxw,(mem_neighborFinset H _ _).mp hx',
      (mem_neighborFinset H _ _).mp (Finset.mem_sdiff.mp hy).1⟩
  have sub : out a ∪ out b ⊆ Wᶜ := by
    intro x hx
    apply Finset.mem_compl.mpr
    rcases Finset.mem_union.mp hx with h|h <;> exact (Finset.mem_sdiff.mp h).2
  have hi := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at hi
  have hw : W.card = m+1 := by simp [W,Finset.card_image_of_injective _ hQ.1]
  have hdeg : m+1 ≤ G.degree a + G.degree b := by
    change Fintype.card V ≤ H.degree (Q a) + H.degree (Q b) at hd
    have := Finset.card_compl_add_card W
    have := bound a
    have := bound b
    omega
  obtain ⟨c,C,hl,hC⟩ := close_inside G hm id ⟨Function.injective_id,hQ.2⟩
    Function.surjective_id hdeg
  have eq := Fintype.card_le_of_injective C hC.2.1
  simp only [Fintype.card_fin] at eq
  have sur := ((Fintype.bijective_iff_injective_and_card C).mpr
    ⟨hC.2.1,by simp only [Fintype.card_fin]; omega⟩).2
  refine ⟨c,Q ∘ C,Cycles.isSimpleCycle_map Q hQ.1 (fun _ _ h => h) hC,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := hc x hx
  obtain ⟨j,rfl⟩ := sur i
  exact ⟨j,rfl⟩

set_option maxHeartbeats 1200000 in
/-- Ore's degree-sum hypothesis restricted to a set forces a cycle covering it. -/
theorem ore_cover (G : SimpleGraph V) (L : Finset V) (hL : 3 ≤ L.card)
    (hore : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ G.Adj u v →
      Fintype.card V ≤ G.degree u + G.degree v) : ∃ c, Covers G L c := by
  let n := Fintype.card V
  suffices hmain : ∀ (d : ℕ) (H : SimpleGraph V),
      n * n - 2 * H.edgeSet.ncard = d →
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ H.Adj u v → n ≤ H.degree u + H.degree v) →
      ∃ c, Covers H L c by
    exact hmain _ G rfl hore
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H hd hHore
    by_contra hnoHam
    have hnonedge : ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ ¬ H.Adj u v := by
      by_contra hall
      push Not at hall
      let e := Fintype.equivFin (L : Set V)
      let N := Fintype.card (L : Set V)
      have hN3 : 3 ≤ N := by simpa [N] using hL
      let f : Fin N → V := Subtype.val ∘ e.symm
      have inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
      apply hnoHam
      refine ⟨N,f,⟨hN3,inj,?_⟩,?_⟩
      · intro i
        apply hall _ (e.symm i).2 _ (e.symm _).2
        intro heq
        have hfin := congrArg Fin.val (inj heq)
        change i.val = (i.val+1)%N at hfin
        by_cases hw : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt hw] at hfin; omega
        · have : i.val + 1 = N := by omega
          rw [this, Nat.mod_self] at hfin; omega
      · intro x hx
        exact ⟨e ⟨x,hx⟩,by simp [f]⟩
    obtain ⟨u,hu,v,hv,huv,hnadj⟩ := hnonedge
    let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hH_le : H ≤ H' := le_sup_left
    have hH'_ore : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ H'.Adj a b → n ≤ H'.degree a + H'.degree b := by
      intro a ha b hb hab hna
      have hnaH : ¬ H.Adj a b := fun h => hna (hH_le h)
      have hda : H.degree a ≤ H'.degree a := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset H' a w).mpr (hH_le ((mem_neighborFinset H a w).mp hw)))
      have hdb : H.degree b ≤ H'.degree b := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset H' b w).mpr (hH_le ((mem_neighborFinset H b w).mp hw)))
      have := hHore a ha b hb hab hnaH; omega
    have hmem_new : s(u, v) ∈ H'.edgeSet := by
      simp only [H', SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet]
      right; exact ⟨Set.mem_singleton _, huv⟩
    have hnmem_old : s(u, v) ∉ H.edgeSet := fun h => hnadj h
    have hlt_e : H.edgeSet.ncard < H'.edgeSet.ncard :=
      Set.ncard_lt_ncard ⟨SimpleGraph.edgeSet_mono hH_le, fun h => hnmem_old (h hmem_new)⟩ (Set.toFinite _)
    have hH'_ub : 2 * H'.edgeSet.ncard ≤ n * n := by
      have h1 := inducedDoubleEdges_univ H'
      have h2 := inducedDoubleEdges_le_clique H' Finset.univ
      rw [Finset.card_univ] at h2
      have h3 : Fintype.card V * (Fintype.card V - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    obtain ⟨N,f,hcyc,hcov⟩ := ih (n*n - 2*H'.edgeSet.ncard) (by omega) H' rfl
      (fun a ha b hb hab hna => by convert hH'_ore a ha b hb hab hna)
    have hN3 := hcyc.1
    have huses : ∃ i : Fin N, ¬ H.Adj (f i) (f ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
      by_contra hall; push Not at hall
      exact hnoHam ⟨N,f,⟨hcyc.1,hcyc.2.1,hall⟩,hcov⟩
    obtain ⟨i0, hi0⟩ := huses
    have hi0_adj := hcyc.2.2 i0
    simp only [H', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hi0_adj
    rcases hi0_adj with hH | ⟨heq, _⟩
    · exact hi0 hH
    · have hother : ∀ j : Fin N, j ≠ i0 → H.Adj (f j) (f ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
        intro j hj
        have hadj := hcyc.2.2 j
        simp only [H', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
        rcases hadj with hH | ⟨heq', _⟩
        · exact hH
        · have heq2 := heq'.trans heq.symm
          rcases Sym2.eq_iff.mp heq2 with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact (hj (hcyc.2.1 h1)).elim
          · have hj1 : j.1 = (i0.1 + 1) % N := congrArg Fin.val (hcyc.2.1 h1)
            have hi1 : (j.1 + 1) % N = i0.1 := congrArg Fin.val (hcyc.2.1 h2)
            have hmod2 : (i0.1 + 2) % N = i0.1 := by
              have hstep : ((i0.1 + 1) % N + 1) % N = (i0.1 + 2) % N := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [← hstep, ← hj1, hi1]
            by_cases hwrap : i0.1 + 2 < N
            · rw [Nat.mod_eq_of_lt hwrap] at hmod2; omega
            · have hmod : (i0.1 + 2) % N = i0.1 + 2 - N := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
      let m := N - 1
      have hm1 : m + 1 = N := by omega
      let Q : Fin (m + 1) → V := fun r => f ⟨(i0.1 + 1 + r.1) % N, Nat.mod_lt _ (by omega)⟩
      have hQ_inj : Function.Injective Q := by
        intro r1 r2 hr
        have h1 : (i0.1 + 1 + r1.1) % N = (i0.1 + 1 + r2.1) % N := congrArg Fin.val (hcyc.2.1 hr)
        have hd1 : (i0.1 + 1 + r1.1) % N = if i0.1 + 1 + r1.1 < N then i0.1 + 1 + r1.1 else i0.1 + 1 + r1.1 - N := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hd2 : (i0.1 + 1 + r2.1) % N = if i0.1 + 1 + r2.1 < N then i0.1 + 1 + r2.1 else i0.1 + 1 + r2.1 - N := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hd1, hd2] at h1
        split_ifs at h1 <;> exact Fin.ext (by omega)
      have hQ_adj : ∀ r : Fin m, H.Adj (Q r.castSucc) (Q r.succ) := by
        intro r
        let j : Fin N := ⟨(i0.1 + 1 + r.1) % N, Nat.mod_lt _ (by omega)⟩
        have hj_ne : j ≠ i0 := by
          intro h; have := congrArg Fin.val h; dsimp [j] at this
          by_cases hw : i0.1 + 1 + r.1 < N
          · rw [Nat.mod_eq_of_lt hw] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        have hstep := hother j hj_ne
        have hnext : (j.1 + 1) % N = (i0.1 + 1 + (r.1 + 1)) % N := by
          dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
        have harg2 : Q r.succ = f ⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
          congrArg f (Fin.ext hnext.symm)
        rw [harg2]; exact hstep
      have hQ_s : IsSPath H m Q := ⟨hQ_inj, hQ_adj⟩
      have hQcov : ∀ x ∈ L, ∃ i, Q i = x := by
        let r (i : Fin (m+1)) : Fin N := ⟨(i0.val+1+i.val)%N,Nat.mod_lt _ (by omega)⟩
        have ri : Function.Injective r := fun _ _ e => hQ_inj (congrArg f e)
        have rs := ((Fintype.bijective_iff_injective_and_card r).mpr
          ⟨ri,by simp [hm1]⟩).2
        intro x hx
        obtain ⟨j,rfl⟩ := hcov x hx
        obtain ⟨i,rfl⟩ := rs j
        exact ⟨i,rfl⟩
      apply hnoHam
      apply close_path H L (by omega : 2 ≤ m) Q hQ_s hQcov
      have hQ0 : Q ⟨0, by omega⟩ = f ⟨(i0.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := congrArg f (Fin.ext (by simp))
      have hQm : Q ⟨m, by omega⟩ = f i0 := by
        dsimp only [Q]; congr 1; apply Fin.ext; dsimp
        have : i0.1 + 1 + m = i0.1 + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.2]
      rw [hQ0,hQm]
      have hdeg := hHore u hu v hv huv hnadj
      rcases Sym2.eq_iff.mp heq with ⟨e1,e2⟩ | ⟨e1,e2⟩ <;> rw [e1,e2] <;> omega

/-- Choose a shortest covering cycle for the selected high vertices. -/
theorem shortest_high_cycle (G : SimpleGraph V) (L : Finset V) (hL : 3 ≤ L.card)
    (high : ∀ x ∈ L, Fintype.card V ≤ 2 * G.degree x) :
    ∃ c, Covers G L c ∧ ∀ d, Covers G L d → c ≤ d := by
  have he := ore_cover G L hL (fun u hu v hv _ _ => by
    have := high u hu
    have := high v hv
    omega)
  exact ⟨Nat.find he,Nat.find_spec he,fun _ h => Nat.find_min' he h⟩

end Erdos580.HighCycle
