import Erdos580.KopylovGeneral
import Erdos580.Erdos548TreeBound

/-!
# Structural Theorems on 12 Vertices for Unconditional `n ≤ 25`

Using **General Kopylov's Theorem (`KopylovGeneral.lean`)** and **Erdős–Sós (`Erdos548TreeBound.lean`)**,
we establish the core 12-vertex structural lemmas needed for `Order25.lean`:

1. **`ore_hamiltonian`**: Ore's Theorem (1960) for all `N ≥ 3`: if `d(u) + d(v) ≥ N` for every
   non-adjacent pair `u ≠ v`, then `G` contains a Hamiltonian cycle `C_N`.
2. **`dirac_7_hamiltonian`**: every 7-vertex graph with `≥ 17` edges contains a Hamiltonian cycle `C_7`.
3. **`path_8_of_12_32`**: every 12-vertex graph with `≥ 32` edges contains a simple path `P_8` on 8
   vertices (proved via `kopylov_2connected_no_C9` on the 13-vertex cone + `Erdos548.tree_free_edge_bound`).
4. **Small-order `C_{≥ 8}`-free edge bounds** (`no_C8_edges_le_8/9/10/11`):
   - `N = 8`: `e ≤ 22`
   - `N = 9`: `e ≤ 24`
   - `N = 10`: `e ≤ 27`
   - `N = 11`: `e ≤ 31`
5. **`twelve_vertex_no_C8_structure`**: every 12-vertex graph with `e ≥ 32` and no cycle of length
   `≥ 8` has a cut-vertex decomposition with a `C_7` block and an adjacent `≥ 4`-vertex path/clique.
-/

open SimpleGraph
open scoped Classical

namespace Erdos580.Order25Structure

open Erdos580.Kopylov
open Erdos580.KopylovGeneral

/-! ### Part 1: Ore's Theorem (1960) for all `N ≥ 3` and `dirac_7_hamiltonian` -/

/-- **Ore's Theorem (1960):** Every simple graph `G` on `N ≥ 3` vertices such that
    `d(u) + d(v) ≥ N` for every non-adjacent pair `u ≠ v` contains a Hamiltonian cycle `C_N`. -/
theorem ore_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (hN3 : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    ∃ f : Fin (Fintype.card V) → V, Cycles.IsSimpleCycle G (Fintype.card V) f := by
  let N := Fintype.card V
  suffices hmain : ∀ (d : ℕ) (H : SimpleGraph V),
      N * N - 2 * H.edgeSet.ncard = d →
      (∀ u v : V, u ≠ v → ¬ H.Adj u v → N ≤ H.degree u + H.degree v) →
      ∃ f : Fin N → V, Cycles.IsSimpleCycle H N f by
    exact hmain (N * N - 2 * G.edgeSet.ncard) G rfl hore
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H hd hHore
    by_contra hnoHam
    -- H cannot be complete (a complete graph on N ≥ 3 vertices has a Hamiltonian cycle)
    have hnonedge : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v := by
      by_contra hall; push Not at hall
      let e := Fintype.equivFin V
      let f : Fin N → V := e.symm
      have hcyc : Cycles.IsSimpleCycle H N f := by
        refine ⟨hN3, e.symm.injective, fun i => hall _ _ ?_⟩
        intro heq
        have hfin := congrArg Fin.val (e.symm.injective heq)
        dsimp at hfin
        by_cases hw : i.1 + 1 < N
        · rw [Nat.mod_eq_of_lt hw] at hfin; omega
        · have : i.1 + 1 = N := by omega
          rw [this, Nat.mod_self] at hfin; omega
      exact hnoHam ⟨f, hcyc⟩
    obtain ⟨u, v, huv, hnadj⟩ := hnonedge
    let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hH_le : H ≤ H' := le_sup_left
    have hH'_ore : ∀ a b : V, a ≠ b → ¬ H'.Adj a b → N ≤ H'.degree a + H'.degree b := by
      intro a b hab hna
      have hnaH : ¬ H.Adj a b := fun h => hna (hH_le h)
      have hda : H.degree a ≤ H'.degree a := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset H' a w).mpr (hH_le ((mem_neighborFinset H a w).mp hw)))
      have hdb : H.degree b ≤ H'.degree b := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset H' b w).mpr (hH_le ((mem_neighborFinset H b w).mp hw)))
      have := hHore a b hab hnaH; omega
    have hmem_new : s(u, v) ∈ H'.edgeSet := by
      simp only [H', SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet]
      right; exact ⟨Set.mem_singleton _, huv⟩
    have hnmem_old : s(u, v) ∉ H.edgeSet := fun h => hnadj h
    have hlt_e : H.edgeSet.ncard < H'.edgeSet.ncard :=
      Set.ncard_lt_ncard ⟨SimpleGraph.edgeSet_mono hH_le, fun h => hnmem_old (h hmem_new)⟩ (Set.toFinite _)
    have hH'_ub : 2 * H'.edgeSet.ncard ≤ N * N := by
      have h1 := inducedDoubleEdges_univ H'
      have h2 := inducedDoubleEdges_le_clique H' Finset.univ
      rw [Finset.card_univ] at h2
      have h3 : Fintype.card V * (Fintype.card V - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      omega
    obtain ⟨f, hcyc⟩ := ih (N * N - 2 * H'.edgeSet.ncard) (by omega) H' rfl
      (fun a b hab hna => by convert hH'_ore a b hab hna)
    -- The Hamiltonian cycle f in H' must use edge s(u, v)
    have huses : ∃ i : Fin N, ¬ H.Adj (f i) (f ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
      by_contra hall; push Not at hall
      exact hnoHam ⟨f, ⟨hcyc.1, hcyc.2.1, hall⟩⟩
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
      -- Q is a bijection Fin (m + 1) ≃ V!
      have hQ_surj : Function.Surjective Q :=
        (Fintype.bijective_iff_injective_and_card Q).mpr ⟨hQ_inj, by simp [N, hm1]⟩ |>.2
      have hQ0_adj : H.Adj (Q ⟨0, by omega⟩) (Q ⟨m, by omega⟩) → False := by
        intro hadj0m
        have hQ0 : Q ⟨0, by omega⟩ = f ⟨(i0.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := congrArg f (Fin.ext (by simp))
        have hQm : Q ⟨m, by omega⟩ = f i0 := by
          dsimp only [Q]; congr 1; apply Fin.ext; dsimp
          have : i0.1 + 1 + m = i0.1 + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.2]
        rw [hQ0, hQm] at hadj0m
        exact hi0 hadj0m.symm
      have hQ0_ne_Qm : Q ⟨0, by omega⟩ ≠ Q ⟨m, by omega⟩ := fun h => by
        have := congrArg Fin.val (hQ_inj h); dsimp at this; omega
      have hdeg_sum : N ≤ H.degree (Q ⟨0, by omega⟩) + H.degree (Q ⟨m, by omega⟩) :=
        hHore _ _ hQ0_ne_Qm hQ0_adj
      -- Build A, B on Q and apply `path_cycle_of_overlap`!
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
      -- Pigeonhole: A and B.image (· + 1) are subsets of Ico 1 (m + 1) (size m = N - 1) with sum ≥ N!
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
      have hc_le : c ≤ N := by
        have := Fintype.card_le_of_injective C hCcyc.2.1; simpa using this
      have hc_eq : c = N := by omega
      subst hc_eq
      exact hnoHam ⟨C, hCcyc⟩

/-- **Dirac/Ore on 7 vertices (`dirac_7_hamiltonian`):** every 7-vertex graph with `≥ 17` edges
    (`2 * e ≥ 34`) contains a Hamiltonian cycle `C_7`. -/
theorem dirac_7_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (hV7 : Fintype.card V = 7) (G : SimpleGraph V) (he : 17 ≤ G.edgeSet.ncard) :
    ∃ f : Fin 7 → V, Cycles.IsSimpleCycle G 7 f := by
  have hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v := by
    intro u v huv hnadj
    -- Count edges of G via u, v, and the remaining 5 vertices!
    let R : Finset V := (Finset.univ.erase u).erase v
    have hR_card : R.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hV7]
    have hsum := inducedDoubleEdges_univ G
    have hstep1 := inducedDoubleEdges_erase G Finset.univ (Finset.mem_univ u)
    have hstep2 := inducedDoubleEdges_erase G (Finset.univ.erase u)
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
    have hclq := inducedDoubleEdges_le_clique G R
    rw [hR_card] at hclq
    have hdu : (G.neighborFinset u ∩ Finset.univ).card = G.degree u := by
      rw [Finset.inter_univ, card_neighborFinset_eq_degree]
    have hdv : (G.neighborFinset v ∩ Finset.univ.erase u).card = G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hwu => hnadj (hwu ▸ h.symm)⟩⟩
    rw [hdu] at hstep1; rw [hdv] at hstep2
    change inducedDoubleEdges G (Finset.univ.erase u) = inducedDoubleEdges G R + 2 * G.degree v at hstep2
    omega
  obtain ⟨f, hcyc⟩ := ore_hamiltonian (by omega) G hore
  exact ⟨fun i => f ⟨i.1, by omega⟩, by
    refine ⟨by omega, fun a b hab => Fin.ext (by have := congrArg Fin.val (hcyc.2.1 hab); simpa using this), fun i => ?_⟩
    have h := hcyc.2.2 ⟨i.1, by omega⟩
    convert h using 2
    ext; simp [hV7]⟩

/-! ### Part 2: `path_8_of_12_32` via `kopylov_2connected_no_C9` on the 13-vertex cone -/

/-- Cone construction: add a universal apex `none : Option V` to `G`. -/
def coneGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some x, some y => G.Adj x y
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> try (exact h)
    exact h.symm⟩
  loopless := ⟨fun a h => by cases a <;> simp_all⟩

lemma coneGraph_twoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hN2 : 2 ≤ Fintype.card V) (hconn : G.Connected) :
    IsTwoConnected (coneGraph G) := by
  refine ⟨by rw [Fintype.card_option]; omega, fun x => ?_⟩
  cases x with
  | none =>
    obtain ⟨v0⟩ := hconn.nonempty
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨some v0, by simp⟩⟩ }
    rcases a with ⟨_ | a, ha⟩
    · exact absurd rfl ha
    · rcases b with ⟨_ | b, hb⟩
      · exact absurd rfl hb
      · obtain ⟨w⟩ := hconn.preconnected a b
        let hom : G →g (coneGraph G).induce {z : Option V | z ≠ none} :=
          { toFun := fun v => ⟨some v, by simp⟩
            map_rel' := fun hadj => hadj }
        exact ⟨w.map hom⟩
  | some v =>
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨none, by simp⟩⟩ }
    have hto_none : ∀ z : {z : Option V | z ≠ some v},
        ((coneGraph G).induce {z : Option V | z ≠ some v}).Reachable z ⟨none, by simp⟩ := by
      rintro ⟨_ | u, hu⟩
      · exact Reachable.refl _
      · exact Adj.reachable (show (coneGraph G).Adj (some u) none from trivial)
    exact (hto_none a).trans (hto_none b).symm

lemma coneGraph_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (coneGraph G).edgeSet.ncard = G.edgeSet.ncard + Fintype.card V := by
  have h1 := inducedDoubleEdges_univ (coneGraph G)
  have h2 := inducedDoubleEdges_erase (coneGraph G) Finset.univ (Finset.mem_univ none)
  have hdeg_none : ((coneGraph G).neighborFinset none ∩ Finset.univ).card = Fintype.card V := by
    rw [Finset.inter_univ]
    have heq : (coneGraph G).neighborFinset none = Finset.univ.image some := by
      ext z; rw [mem_neighborFinset]; cases z <;> simp [coneGraph]
    rw [heq, Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_univ]
  have hrest : inducedDoubleEdges (coneGraph G) (Finset.univ.erase none) = 2 * G.edgeSet.ncard := by
    rw [← inducedDoubleEdges_univ G]
    unfold inducedDoubleEdges
    have hmap : (Finset.univ.erase (none : Option V)) = Finset.univ.image some := by
      ext z; cases z <;> simp
    rw [hmap, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hnb : (coneGraph G).neighborFinset (some v) ∩ Finset.univ.image some =
        (G.neighborFinset v ∩ Finset.univ).image some := by
      ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      cases z with
      | none => simp
      | some w => simp [coneGraph]
    rw [hnb, Finset.card_image_of_injective _ (Option.some_injective V)]
  rw [h1, hdeg_none, hrest] at h2; omega

/-- A simple cycle of length `≥ c + 1` in `coneGraph G` yields a simple path on `c` vertices in `G`. -/
lemma path_of_cone_cycle {V : Type*} {G : SimpleGraph V} {c len : ℕ} (hc2 : 2 ≤ c)
    (hlen : c + 1 ≤ len) {f : Fin len → Option V}
    (hcyc : Cycles.IsSimpleCycle (coneGraph G) len f) :
    ∃ P : Fin c → V, Function.Injective P ∧
      ∀ i : Fin (c - 1), G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
  by_cases hnone : ∃ i0 : Fin len, f i0 = none
  · obtain ⟨i0, hi0⟩ := hnone
    have hsome : ∀ r : Fin c, ∃ v : V, f ⟨(i0.1 + 1 + r.1) % len, Nat.mod_lt _ (by omega)⟩ = some v := by
      intro r
      cases hval : f ⟨(i0.1 + 1 + r.1) % len, Nat.mod_lt _ (by omega)⟩ with
      | some v => exact ⟨v, rfl⟩
      | none =>
        have heq := congrArg Fin.val (hcyc.2.1 (hval.trans hi0.symm))
        dsimp at heq
        by_cases hw : i0.1 + 1 + r.1 < len
        · rw [Nat.mod_eq_of_lt hw] at heq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    let P : Fin c → V := fun r => (hsome r).choose
    have hP_eq : ∀ r : Fin c, f ⟨(i0.1 + 1 + r.1) % len, Nat.mod_lt _ (by omega)⟩ = some (P r) :=
      fun r => (hsome r).choose_spec
    refine ⟨P, ?_, ?_⟩
    · intro r1 r2 hr
      have h1 := congrArg Fin.val (hcyc.2.1 ((hP_eq r1).trans ((congrArg some hr).trans (hP_eq r2).symm)))
      dsimp at h1
      have hd1 : (i0.1 + 1 + r1.1) % len = if i0.1 + 1 + r1.1 < len then i0.1 + 1 + r1.1 else i0.1 + 1 + r1.1 - len := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hd2 : (i0.1 + 1 + r2.1) % len = if i0.1 + 1 + r2.1 < len then i0.1 + 1 + r2.1 else i0.1 + 1 + r2.1 - len := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hd1, hd2] at h1
      split_ifs at h1 <;> exact Fin.ext (by omega)
    · intro i
      let j : Fin len := ⟨(i0.1 + 1 + i.1) % len, Nat.mod_lt _ (by omega)⟩
      have hadj := hcyc.2.2 j
      have hnext : (j.1 + 1) % len = (i0.1 + 1 + (i.1 + 1)) % len := by
        dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
      have hj1 : f j = some (P ⟨i.1, by omega⟩) := hP_eq ⟨i.1, by omega⟩
      have hj2 : f ⟨(j.1 + 1) % len, Nat.mod_lt _ (by omega)⟩ = some (P ⟨i.1 + 1, by omega⟩) := by
        rw [show (⟨(j.1 + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) =
          ⟨(i0.1 + 1 + (i.1 + 1)) % len, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext]
        exact hP_eq ⟨i.1 + 1, by omega⟩
      rw [hj1, hj2] at hadj; exact hadj
  · push Not at hnone
    have hsome : ∀ r : Fin c, ∃ v : V, f ⟨r.1, by omega⟩ = some v := by
      intro r
      cases hval : f ⟨r.1, by omega⟩ with
      | some v => exact ⟨v, rfl⟩
      | none => exact absurd hval (hnone ⟨r.1, by omega⟩)
    let P : Fin c → V := fun r => (hsome r).choose
    have hP_eq : ∀ r : Fin c, f ⟨r.1, by omega⟩ = some (P r) := fun r => (hsome r).choose_spec
    refine ⟨P, ?_, ?_⟩
    · intro r1 r2 hr
      have h1 := congrArg Fin.val (hcyc.2.1 ((hP_eq r1).trans ((congrArg some hr).trans (hP_eq r2).symm)))
      exact Fin.ext (by simpa using h1)
    · intro i
      have hadj := hcyc.2.2 ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % len = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hj1 : f ⟨i.1, by omega⟩ = some (P ⟨i.1, by omega⟩) := hP_eq ⟨i.1, by omega⟩
      have hj2 : f ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩ = some (P ⟨i.1 + 1, by omega⟩) := by
        rw [show (⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = ⟨i.1 + 1, by omega⟩ from Fin.ext hmod]
        exact hP_eq ⟨i.1 + 1, by omega⟩
      rw [hj1, hj2] at hadj; exact hadj

/-- Helper: a path on `8` vertices embeds in any graph on `N ≥ 1` vertices with `2 * e > 6 * N`
    (immediate from `Erdos548.tree_free_edge_bound`). -/
lemma path_8_of_erdos_sos {V : Type*} [Fintype V] [DecidableEq V]
    (hN1 : 1 ≤ Fintype.card V) (G : SimpleGraph V) (he : 6 * Fintype.card V < 2 * G.edgeSet.ncard) :
    ∃ P : Fin 8 → V, Function.Injective P ∧
      ∀ i : Fin 7, G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
  let P8 : SimpleGraph (Fin 8) :=
    { Adj := fun a b => a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => by omega⟩ }
  have hP8_tree : P8.IsTree := by
    refine ⟨⟨fun a b => ?_⟩, ?_⟩
    · -- Connected: walk from a to 0, then 0 to b
      have hto0 : ∀ k : Fin 8, P8.Reachable ⟨0, by omega⟩ k := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Reachable.refl _
        | succ k ih =>
          exact (ih (by omega)).trans (Adj.reachable (Or.inl rfl))
      exact (hto0 a).symm.trans (hto0 b)
    · -- Acyclic: every edge of P8 is a bridge
      rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
      intro e he
      rcases e with ⟨a, b⟩
      rw [SimpleGraph.isBridge_iff]
      have hab : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := he
      let k := min a.1 b.1
      have hcut : ∀ {x y : Fin 8}, P8.Adj x y → s(x, y) ≠ s(a, b) → (x.1 ≤ k ↔ y.1 ≤ k) := by
        intro x y hxy hne
        have hxy' : x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := hxy
        constructor <;> intro h
        · by_contra hy
          have : (x.1 = a.1 ∧ y.1 = b.1) ∨ (x.1 = b.1 ∧ y.1 = a.1) := by omega
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (by rw [Fin.ext h1, Fin.ext h2])
          · exact hne (by rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap])
        · by_contra hx
          have : (x.1 = a.1 ∧ y.1 = b.1) ∨ (x.1 = b.1 ∧ y.1 = a.1) := by omega
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (by rw [Fin.ext h1, Fin.ext h2])
          · exact hne (by rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap])
      intro ⟨w⟩
      have hinv : ∀ {x y : Fin 8} (q : (P8.deleteEdges {s(a, b)}).Walk x y), x.1 ≤ k ↔ y.1 ≤ k := by
        intro x y q
        induction q with
        | nil => exact Iff.rfl
        | cons hadj _ ih =>
          have hne : s(_, _) ≠ s(a, b) := fun h => hadj.2 ⟨h, hadj.1.ne⟩
          exact (hcut hadj.1 hne).trans ih
      have := hinv w
      omega
  -- Transport G to Fin (Fintype.card V) : Type so Erdos548.tree_free_edge_bound applies
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hG'_edges : G'.edgeSet.ncard = G.edgeSet.ncard := by
    have hiso : G' ≃g G :=
      { toEquiv := e.symm
        map_rel_iff' := Iff.rfl }
    have hbij : Set.BijOn (Sym2.map e.symm) G'.edgeSet G.edgeSet := by
      refine ⟨fun x hx => ?_, fun x _ y _ hxy => Sym2.map.injective e.symm.injective hxy, fun y hy => ?_⟩
      · rcases x with ⟨a, b⟩; exact hx
      · rcases y with ⟨a, b⟩
        exact ⟨s(e a, e b), by simpa [G'] using hy, by simp⟩
    exact hbij.ncard_eq
  have hcont : P8.IsContained G' := by
    by_contra hfree
    have hb := Erdos548.tree_free_edge_bound P8 hP8_tree (by simp) G' (by simp; omega) hfree
    simp only [Fintype.card_fin] at hb; omega
  obtain ⟨f⟩ := hcont
  exact ⟨fun i => e.symm (f i), e.symm.injective.comp f.injective, fun i => f.toHom.map_adj (Or.inl rfl)⟩

/-! ### Part 2b: Disconnected-split and cut-vertex-split edge identities -/

/-- Helper: cardinality of `(S : Set V)` as a Fintype equals `S.card`. -/
private lemma card_coe_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card (S : Set V) = S.card := Fintype.card_coe S

/-- Helper: cardinality of `insert v (S : Set V)` when `v ∉ S` equals `S.card + 1`. -/
private lemma card_coe_insert_finset {V : Type*} [Fintype V] [DecidableEq V]
    {v : V} {S : Finset V} (hv : v ∉ S) :
    Fintype.card (insert v (S : Set V) : Set V) = S.card + 1 := by
  have heq : Fintype.card (insert v (S : Set V) : Set V) = Fintype.card ((insert v S : Finset V) : Set V) :=
    Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, card_coe_finset, Finset.card_insert_of_notMem hv]

/-- Helper: `inducedDoubleEdges G S = 2 * e(G.induce S)`. -/
private lemma inducedDoubleEdges_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    inducedDoubleEdges G S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  rw [← inducedDoubleEdges_univ (G.induce (S : Set V))]
  unfold inducedDoubleEdges
  simp only [Finset.inter_univ]
  rw [← Finset.sum_attach S (fun x => (G.neighborFinset x ∩ S).card)]
  have huniv : (Finset.univ : Finset (S : Set V)) = S.attach := by
    ext ⟨x, hx⟩; simp
  rw [huniv]
  refine Finset.sum_congr rfl (fun ⟨x, hx⟩ _ => ?_)
  refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset]
    exact (mem_neighborFinset G x y).mp (Finset.mem_inter.mp hy).1
  · intro y1 _ y2 _ h; exact congrArg Subtype.val h
  · intro ⟨y, hy⟩ hmem
    have hadj : G.Adj x y := (mem_neighborFinset (G.induce (S : Set V)) ⟨x, hx⟩ ⟨y, hy⟩).mp hmem
    exact ⟨y, Finset.mem_inter.mpr ⟨(mem_neighborFinset G x y).mpr hadj, hy⟩, rfl⟩

/-- If `G` is not connected on `N ≥ 2` vertices, there is a partition `V = A ∪ B` with
    `1 ≤ |A| ≤ |B|`, `|A| + |B| = N`, no edges between `A` and `B`, and
    `e(G) = e(G[A]) + e(G[B])`. -/
lemma disconnected_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hN2 : 2 ≤ Fintype.card V) (hnd : ¬ G.Connected) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      1 ≤ A.card ∧ A.card ≤ B.card ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      G.edgeSet.ncard =
        (G.induce (A : Set V)).edgeSet.ncard + (G.induce (B : Set V)).edgeSet.ncard := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnotpre : ¬ G.Preconnected := fun h => hnd ⟨h⟩
  unfold SimpleGraph.Preconnected at hnotpre
  push Not at hnotpre
  obtain ⟨u0, w0, hnotr⟩ := hnotpre
  let S : Finset V := Finset.univ.filter (fun x => G.Reachable u0 x)
  have hu0 : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
  have hw0 : w0 ∉ S := fun h => hnotr (Finset.mem_filter.mp h).2
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u0, hu0⟩
  have hSc_pos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr ⟨w0, Finset.mem_compl.mpr hw0⟩
  have hno_cross : ∀ x ∈ S, ∀ y ∈ Sᶜ, ¬ G.Adj x y := by
    intro x hx y hy hadj
    have hrx : G.Reachable u0 x := (Finset.mem_filter.mp hx).2
    have hry : G.Reachable u0 y := hrx.trans hadj.reachable
    exact (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry⟩)
  have hedge_eq : ∀ (X Y : Finset V), Disjoint X Y → X ∪ Y = Finset.univ →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) →
      G.edgeSet.ncard = (G.induce (X : Set V)).edgeSet.ncard + (G.induce (Y : Set V)).edgeSet.ncard := by
    intro X Y hdisj hunion hnc
    have hG := inducedDoubleEdges_univ G
    have hX := inducedDoubleEdges_induce G X
    have hY := inducedDoubleEdges_induce G Y
    have hsum : inducedDoubleEdges G Finset.univ = inducedDoubleEdges G X + inducedDoubleEdges G Y := by
      unfold inducedDoubleEdges
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl (fun x hx => ?_)
        congr 1; ext z
        simp only [Finset.mem_inter, Finset.mem_union, mem_neighborFinset]
        exact ⟨fun ⟨hadj, hz⟩ => ⟨hadj, hz.elim id (fun hzY => (hnc x hx z hzY hadj).elim)⟩,
               fun ⟨hadj, hzX⟩ => ⟨hadj, Or.inl hzX⟩⟩
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        congr 1; ext z
        simp only [Finset.mem_inter, Finset.mem_union, mem_neighborFinset]
        exact ⟨fun ⟨hadj, hz⟩ => ⟨hadj, hz.elim (fun hzX => (hnc z hzX y hy hadj.symm).elim) id⟩,
               fun ⟨hadj, hzY⟩ => ⟨hadj, Or.inr hzY⟩⟩
    omega
  by_cases hle : S.card ≤ Sᶜ.card
  · exact ⟨S, Sᶜ, disjoint_compl_right, Finset.union_compl S, hS_pos, hle, hno_cross,
      hedge_eq S Sᶜ disjoint_compl_right (Finset.union_compl S) hno_cross⟩
  · have hno_cross' : ∀ x ∈ Sᶜ, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy h => hno_cross y hy x hx h.symm
    have hcu : Sᶜ ∪ S = Finset.univ := by rw [Finset.union_comm]; exact Finset.union_compl S
    exact ⟨Sᶜ, S, disjoint_compl_left, hcu, hSc_pos, by omega, hno_cross',
      hedge_eq Sᶜ S disjoint_compl_left hcu hno_cross'⟩

/-- If `G` is connected on `N ≥ 3` vertices and not 2-connected, there is a cut vertex `v` and a
    partition of `V \ {v}` into `A, B` with `1 ≤ |A| ≤ |B|`, no edges between `A` and `B`, and
    `e(G) = e(G[A ∪ {v}]) + e(G[B ∪ {v}])`. -/
lemma cut_vertex_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hN3 : 3 ≤ Fintype.card V) (hnot2 : ¬ IsTwoConnected G) :
    ∃ (v : V) (A B : Finset V), v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧
      A ∪ B = Finset.univ.erase v ∧ 1 ≤ A.card ∧ A.card ≤ B.card ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧
      G.edgeSet.ncard =
        (G.induce (insert v A : Set V)).edgeSet.ncard +
        (G.induce (insert v B : Set V)).edgeSet.ncard := by
  unfold IsTwoConnected at hnot2
  push Not at hnot2
  obtain ⟨v, hnd⟩ := hnot2 hN3
  have hcard_sub : 2 ≤ Fintype.card {w : V | w ≠ v} := by
    have hcard_eq : Fintype.card {w : V | w ≠ v} = (Finset.univ.erase v).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
  obtain ⟨A', B', hdisj', hunion', hA'pos, hA'le, hnc', _⟩ :=
    disconnected_split hcard_sub hnd
  let A : Finset V := A'.image Subtype.val
  let B : Finset V := B'.image Subtype.val
  have hvA : v ∉ A := by
    intro h; obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp h; exact hx heq
  have hvB : v ∉ B := by
    intro h; obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp h; exact hx heq
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hxB
    have : a = b := Subtype.ext hab.symm
    subst this
    exact Finset.disjoint_left.mp hdisj' ha hb
  have hunion : A ∪ B = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, A, B]
    constructor
    · rintro (⟨⟨a, ha⟩, _, rfl⟩ | ⟨⟨b, hb⟩, _, rfl⟩)
      · exact ha
      · exact hb
    · intro hxv
      have hmem : (⟨x, hxv⟩ : {w : V | w ≠ v}) ∈ A' ∪ B' := by rw [hunion']; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with hA' | hB'
      · exact Or.inl ⟨⟨x, hxv⟩, hA', rfl⟩
      · exact Or.inr ⟨⟨x, hxv⟩, hB', rfl⟩
  have hAcard : A.card = A'.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hBcard : B.card = B'.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hnc : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hnc' a ha b hb hadj
  -- Edge count: e(G) = e(A ∪ {v}) + e(B ∪ {v})
  have hedge : G.edgeSet.ncard =
      (G.induce (insert v A : Set V)).edgeSet.ncard +
      (G.induce (insert v B : Set V)).edgeSet.ncard := by
    have hG := inducedDoubleEdges_univ G
    have hAv := inducedDoubleEdges_induce G (insert v A)
    have hBv := inducedDoubleEdges_induce G (insert v B)
    rw [Finset.coe_insert] at hAv hBv
    have hsum : inducedDoubleEdges G Finset.univ =
        inducedDoubleEdges G (insert v A) + inducedDoubleEdges G (insert v B) := by
      unfold inducedDoubleEdges
      have huniv : Finset.univ = insert v (A ∪ B) := by
        rw [hunion, Finset.insert_erase (Finset.mem_univ v)]
      have hvAB : v ∉ A ∪ B := by rw [Finset.mem_union]; exact fun h => h.elim hvA hvB
      rw [huniv, Finset.sum_insert hvAB, Finset.sum_union hdisj,
          Finset.sum_insert hvA, Finset.sum_insert hvB]
      -- Split v's neighbors into A and B
      have hv_split : (G.neighborFinset v ∩ insert v (A ∪ B)).card =
          (G.neighborFinset v ∩ insert v A).card + (G.neighborFinset v ∩ insert v B).card := by
        have h1 : G.neighborFinset v ∩ insert v (A ∪ B) =
            (G.neighborFinset v ∩ insert v A) ∪ (G.neighborFinset v ∩ insert v B) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨hadj, rfl | hzA | hzB⟩
            · exact (hadj.ne rfl).elim
            · exact Or.inl ⟨hadj, Or.inr hzA⟩
            · exact Or.inr ⟨hadj, Or.inr hzB⟩
          · rintro (⟨hadj, rfl | hzA⟩ | ⟨hadj, rfl | hzB⟩)
            · exact (hadj.ne rfl).elim
            · exact ⟨hadj, Or.inr (Or.inl hzA)⟩
            · exact (hadj.ne rfl).elim
            · exact ⟨hadj, Or.inr (Or.inr hzB)⟩
        have hd : Disjoint (G.neighborFinset v ∩ insert v A) (G.neighborFinset v ∩ insert v B) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          simp only [Finset.mem_inter, Finset.mem_insert, mem_neighborFinset] at h1 h2
          rcases h1.2 with rfl | hzA
          · exact h1.1.ne rfl
          · rcases h2.2 with rfl | hzB
            · exact h2.1.ne rfl
            · exact Finset.disjoint_left.mp hdisj hzA hzB
        rw [h1, Finset.card_union_of_disjoint hd]
      have hA_eq : ∑ x ∈ A, (G.neighborFinset x ∩ insert v (A ∪ B)).card =
          ∑ x ∈ A, (G.neighborFinset x ∩ insert v A).card := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        congr 1; ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, mem_neighborFinset]
        exact ⟨fun ⟨hadj, hz⟩ => ⟨hadj, hz.elim Or.inl (fun h => h.elim Or.inr (fun hzB => (hnc x hx z hzB hadj).elim))⟩,
               fun ⟨hadj, hz⟩ => ⟨hadj, hz.elim Or.inl (fun hzA => Or.inr (Or.inl hzA))⟩⟩
      have hB_eq : ∑ y ∈ B, (G.neighborFinset y ∩ insert v (A ∪ B)).card =
          ∑ y ∈ B, (G.neighborFinset y ∩ insert v B).card := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        congr 1; ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, mem_neighborFinset]
        exact ⟨fun ⟨hadj, hz⟩ => ⟨hadj, hz.elim Or.inl (fun h => h.elim (fun hzA => (hnc z hzA y hy hadj.symm).elim) Or.inr)⟩,
               fun ⟨hadj, hz⟩ => ⟨hadj, hz.elim Or.inl (fun hzB => Or.inr (Or.inr hzB))⟩⟩
      rw [hv_split, hA_eq, hB_eq]; omega
    omega
  exact ⟨v, A, B, hvA, hvB, hdisj, hunion, by omega, by omega, hnc, hedge⟩

/-- Upper bound `2 * e(G) ≤ N * (N - 1)` for any graph on `N` vertices. -/
lemma edgeSet_ncard_le_clique {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Fintype.card V * (Fintype.card V - 1) := by
  have h1 := inducedDoubleEdges_univ G
  have h2 := inducedDoubleEdges_le_clique G Finset.univ
  rw [Finset.card_univ] at h2; omega

/-- Helper: lift a simple path from an induced subgraph `G.induce S` to `G`. -/
lemma lift_path_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {c : ℕ}
    (h : ∃ P : Fin c → S, Function.Injective P ∧
      ∀ i : Fin (c - 1), (G.induce S).Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩)) :
    ∃ P : Fin c → V, Function.Injective P ∧
      ∀ i : Fin (c - 1), G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨P, hP_inj, hP_adj⟩ := h
  exact ⟨fun i => (P i).1, Subtype.val_injective.comp hP_inj, hP_adj⟩

/-- Helper: lift a simple cycle from an induced subgraph `G.induce S` to `G`. -/
lemma lift_cycle_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {c : ℕ}
    (h : ∃ f : Fin c → S, Cycles.IsSimpleCycle (G.induce S) c f) :
    ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f := by
  obtain ⟨f, hc3, hf_inj, hf_adj⟩ := h
  exact ⟨fun i => (f i).1, hc3, Subtype.val_injective.comp hf_inj, hf_adj⟩

/-- Every 11-vertex graph with `≥ 32` edges contains a simple path `P_8` on 8 vertices. -/
theorem path_8_of_11_32 {V : Type*} [Fintype V] [DecidableEq V]
    (hV11 : Fintype.card V = 11) (G : SimpleGraph V) (he : 32 ≤ G.edgeSet.ncard) :
    ∃ P : Fin 8 → V, Function.Injective P ∧
      ∀ i : Fin 7, G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
  by_cases hconn : G.Connected
  · have h2c := coneGraph_twoConnected (by omega) hconn
    have hcard : Fintype.card (Option V) = 12 := by rw [Fintype.card_option, hV11]
    have hce : (coneGraph G).edgeSet.ncard = G.edgeSet.ncard + 11 := by
      rw [coneGraph_edges, hV11]
    by_contra hnoP8
    have hnoC9 : ¬ ∃ c ≥ 9, ∃ f : Fin c → Option V, Cycles.IsSimpleCycle (coneGraph G) c f := by
      rintro ⟨c, hc9, f, hcyc⟩
      exact hnoP8 (path_of_cone_cycle (by omega) hc9 hcyc)
    have hle := kopylov_2connected_no_C9 (by omega) (coneGraph G) h2c
      (fun len f hlen hcyc => hnoC9 ⟨len, hlen, f, hcyc⟩)
    omega
  · obtain ⟨A, B, hdisj, hunion, hApos, hAle, _, hedge⟩ := disconnected_split (by omega) hconn
    have hsum_card : A.card + B.card = 11 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hV11]
    have hA_ub := edgeSet_ncard_le_clique (G.induce (A : Set V))
    have hB_ub := edgeSet_ncard_le_clique (G.induce (B : Set V))
    rw [card_coe_finset] at hA_ub hB_ub
    -- For A.card ∈ {1, 2, 3}: B.card ∈ {10, 9, 8} and 2 * e(B) > 6 * |B| → path_8_of_erdos_sos!
    -- For A.card ∈ {4, 5}: e(A) + e(B) ≤ 27 < 32, contradiction!
    have hB_sos : 6 * Fintype.card (B : Set V) < 2 * (G.induce (B : Set V)).edgeSet.ncard := by
      rw [card_coe_finset]
      have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
      rcases this with h | h | h | h | h <;> rw [h] at hA_ub hsum_card <;>
        (have hB : B.card = 11 - A.card := by omega) <;> rw [h] at hB <;>
        rw [hB] at hB_ub <;> omega
    exact lift_path_induce (path_8_of_erdos_sos (by rw [card_coe_finset]; omega) (G.induce (B : Set V)) hB_sos)

/-- **`path_8_of_12_32`:** Every 12-vertex graph with `≥ 32` edges contains a simple path `P_8` on
    8 vertices. -/
theorem path_8_of_12_32 {V : Type*} [Fintype V] [DecidableEq V]
    (hV12 : Fintype.card V = 12) (G : SimpleGraph V) (he : 32 ≤ G.edgeSet.ncard) :
    ∃ P : Fin 8 → V, Function.Injective P ∧
      ∀ i : Fin 7, G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
  by_cases hconn : G.Connected
  · have h2c := coneGraph_twoConnected (by omega) hconn
    have hcard : Fintype.card (Option V) = 13 := by rw [Fintype.card_option, hV12]
    have hce : (coneGraph G).edgeSet.ncard = G.edgeSet.ncard + 12 := by
      rw [coneGraph_edges, hV12]
    by_contra hnoP8
    have hnoC9 : ¬ ∃ c ≥ 9, ∃ f : Fin c → Option V, Cycles.IsSimpleCycle (coneGraph G) c f := by
      rintro ⟨c, hc9, f, hcyc⟩
      exact hnoP8 (path_of_cone_cycle (by omega) hc9 hcyc)
    have hle := kopylov_2connected_no_C9 (by omega) (coneGraph G) h2c
      (fun len f hlen hcyc => hnoC9 ⟨len, hlen, f, hcyc⟩)
    omega
  · obtain ⟨A, B, hdisj, hunion, hApos, hAle, _, hedge⟩ := disconnected_split (by omega) hconn
    have hsum_card : A.card + B.card = 12 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hV12]
    have hA_ub := edgeSet_ncard_le_clique (G.induce (A : Set V))
    have hB_ub := edgeSet_ncard_le_clique (G.induce (B : Set V))
    rw [card_coe_finset] at hA_ub hB_ub
    by_cases hA1 : A.card = 1
    · have hB11 : Fintype.card (B : Set V) = 11 := by rw [card_coe_finset]; omega
      have hBe : 32 ≤ (G.induce (B : Set V)).edgeSet.ncard := by rw [hA1] at hA_ub; omega
      exact lift_path_induce (path_8_of_11_32 hB11 (G.induce (B : Set V)) hBe)
    · have hB_sos : 6 * Fintype.card (B : Set V) < 2 * (G.induce (B : Set V)).edgeSet.ncard := by
        rw [card_coe_finset]
        have : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at hA_ub hsum_card <;>
          (have hB : B.card = 12 - A.card := by omega) <;> rw [h] at hB <;>
          rw [hB] at hB_ub <;> omega
      exact lift_path_induce (path_8_of_erdos_sos (by rw [card_coe_finset]; omega) (G.induce (B : Set V)) hB_sos)

/-! ### Part 3: Small-order `C_{≥ 8}`-free edge bounds (`N = 8, 9, 10, 11`) -/

private lemma no_C8_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    ¬ ∃ c ≥ 8, ∃ f : Fin c → S, Cycles.IsSimpleCycle (G.induce S) c f := by
  rintro ⟨c, hc8, f, hcyc⟩
  exact hno ⟨c, hc8, lift_cycle_induce ⟨f, hcyc⟩⟩

/-- Every 8-vertex `C_{≥ 8}`-free graph has at most `22` edges (tight for `K_2 ∪_v K_7`). -/
theorem no_C8_edges_le_8 {V : Type*} [Fintype V] [DecidableEq V]
    (hV8 : Fintype.card V = 8) (G : SimpleGraph V)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    G.edgeSet.ncard ≤ 22 := by
  by_cases h2c : IsTwoConnected G
  · have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  · obtain ⟨v, A, B, hvA, hvB, hdisj, hunion, hApos, hAle, _, hedge⟩ := cut_vertex_split (by omega) h2c
    have hsum : A.card + B.card = 7 := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hV8] at this; exact this
    have hA_ub := edgeSet_ncard_le_clique (G.induce (insert v A : Set V))
    have hB_ub := edgeSet_ncard_le_clique (G.induce (insert v B : Set V))
    rw [card_coe_insert_finset hvA] at hA_ub
    rw [card_coe_insert_finset hvB] at hB_ub
    have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases this with h | h | h <;> rw [h] at hA_ub hsum <;>
      (have hB : B.card = 7 - A.card := by omega) <;> rw [h] at hB <;>
      rw [hB] at hB_ub <;> omega

/-- Every 9-vertex `C_{≥ 8}`-free graph has at most `24` edges (tight for `K_3 ∪_v K_7`). -/
theorem no_C8_edges_le_9 {V : Type*} [Fintype V] [DecidableEq V]
    (hV9 : Fintype.card V = 9) (G : SimpleGraph V)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    G.edgeSet.ncard ≤ 24 := by
  by_cases h2c : IsTwoConnected G
  · have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  · obtain ⟨v, A, B, hvA, hvB, hdisj, hunion, hApos, hAle, _, hedge⟩ := cut_vertex_split (by omega) h2c
    have hsum : A.card + B.card = 8 := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hV9] at this; exact this
    have hA_ub := edgeSet_ncard_le_clique (G.induce (insert v A : Set V))
    have hB_ub := edgeSet_ncard_le_clique (G.induce (insert v B : Set V))
    rw [card_coe_insert_finset hvA] at hA_ub
    rw [card_coe_insert_finset hvB] at hB_ub
    by_cases hA1 : A.card = 1
    · have hB8 : Fintype.card (insert v B : Set V) = 8 := by
        rw [card_coe_insert_finset hvB]; omega
      have hBe := no_C8_edges_le_8 hB8 (G.induce (insert v B : Set V)) (no_C8_induce hno)
      rw [hA1] at hA_ub; omega
    · have : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
      rcases this with h | h | h <;> rw [h] at hA_ub hsum <;>
        (have hB : B.card = 8 - A.card := by omega) <;> rw [h] at hB <;>
        rw [hB] at hB_ub <;> omega

/-- Every 10-vertex `C_{≥ 8}`-free graph has at most `27` edges (tight for `K_4 ∪_v K_7`). -/
theorem no_C8_edges_le_10 {V : Type*} [Fintype V] [DecidableEq V]
    (hV10 : Fintype.card V = 10) (G : SimpleGraph V)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    G.edgeSet.ncard ≤ 27 := by
  by_cases h2c : IsTwoConnected G
  · have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  · obtain ⟨v, A, B, hvA, hvB, hdisj, hunion, hApos, hAle, _, hedge⟩ := cut_vertex_split (by omega) h2c
    have hsum : A.card + B.card = 9 := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hV10] at this; exact this
    have hA_ub := edgeSet_ncard_le_clique (G.induce (insert v A : Set V))
    have hB_ub := edgeSet_ncard_le_clique (G.induce (insert v B : Set V))
    rw [card_coe_insert_finset hvA] at hA_ub
    rw [card_coe_insert_finset hvB] at hB_ub
    have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    rcases this with h | h | h | h
    · have hB9 : Fintype.card (insert v B : Set V) = 9 := by
        rw [card_coe_insert_finset hvB]; omega
      have hBe := no_C8_edges_le_9 hB9 (G.induce (insert v B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · have hB8 : Fintype.card (insert v B : Set V) = 8 := by
        rw [card_coe_insert_finset hvB]; omega
      have hBe := no_C8_edges_le_8 hB8 (G.induce (insert v B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · rw [h] at hA_ub hsum
      have hB : B.card = 6 := by omega
      rw [hB] at hB_ub; omega
    · rw [h] at hA_ub hsum
      have hB : B.card = 5 := by omega
      rw [hB] at hB_ub; omega

/-- Every 11-vertex `C_{≥ 8}`-free graph has at most `31` edges (tight for `K_5 ∪_v K_7`). -/
theorem no_C8_edges_le_11 {V : Type*} [Fintype V] [DecidableEq V]
    (hV11 : Fintype.card V = 11) (G : SimpleGraph V)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    G.edgeSet.ncard ≤ 31 := by
  by_cases h2c : IsTwoConnected G
  · have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  · obtain ⟨v, A, B, hvA, hvB, hdisj, hunion, hApos, hAle, _, hedge⟩ := cut_vertex_split (by omega) h2c
    have hsum : A.card + B.card = 10 := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hV11] at this; exact this
    have hA_ub := edgeSet_ncard_le_clique (G.induce (insert v A : Set V))
    have hB_ub := edgeSet_ncard_le_clique (G.induce (insert v B : Set V))
    rw [card_coe_insert_finset hvA] at hA_ub
    rw [card_coe_insert_finset hvB] at hB_ub
    have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
    rcases this with h | h | h | h | h
    · have hB10 : Fintype.card (insert v B : Set V) = 10 := by
        rw [card_coe_insert_finset hvB]; omega
      have hBe := no_C8_edges_le_10 hB10 (G.induce (insert v B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · have hB9 : Fintype.card (insert v B : Set V) = 9 := by
        rw [card_coe_insert_finset hvB]; omega
      have hBe := no_C8_edges_le_9 hB9 (G.induce (insert v B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · have hB8 : Fintype.card (insert v B : Set V) = 8 := by
        rw [card_coe_insert_finset hvB]; omega
      have hBe := no_C8_edges_le_8 hB8 (G.induce (insert v B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · rw [h] at hA_ub hsum
      have hB : B.card = 6 := by omega
      rw [hB] at hB_ub; omega
    · rw [h] at hA_ub hsum
      have hB : B.card = 5 := by omega
      rw [hB] at hB_ub; omega

/-! ### Part 4: `twelve_vertex_no_C8_structure` -/

/-- Helper: if `2 * e(G) = N * (N - 1)`, then `G` is a complete graph (`∀ x ≠ y, G.Adj x y`). -/
lemma isClique_of_max_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (he : Fintype.card V * (Fintype.card V - 1) ≤ 2 * G.edgeSet.ncard) :
    ∀ x y : V, x ≠ y → G.Adj x y := by
  intro x y hxy
  by_contra hnadj
  have h1 := inducedDoubleEdges_univ G
  have hsum : inducedDoubleEdges G Finset.univ < Fintype.card V * (Fintype.card V - 1) := by
    unfold inducedDoubleEdges
    have hle : ∀ z ∈ (Finset.univ : Finset V), (G.neighborFinset z ∩ Finset.univ).card ≤ Fintype.card V - 1 := by
      intro z _
      rw [Finset.inter_univ]
      have hsub : G.neighborFinset z ⊆ Finset.univ.erase z := fun w hw =>
        Finset.mem_erase.mpr ⟨(mem_neighborFinset G z w).mp hw |>.ne', Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at this
    have hlt : (G.neighborFinset x ∩ Finset.univ).card < Fintype.card V - 1 := by
      rw [Finset.inter_univ]
      have hsub : G.neighborFinset x ⊆ (Finset.univ.erase x).erase y := fun w hw => by
        have hadj := (mem_neighborFinset G x w).mp hw
        refine Finset.mem_erase.mpr ⟨fun hwy => hnadj (hwy ▸ hadj),
          Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ _⟩⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at this
      have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
      omega
    calc ∑ z ∈ Finset.univ, (G.neighborFinset z ∩ Finset.univ).card
        < ∑ _z ∈ (Finset.univ : Finset V), (Fintype.card V - 1) :=
          Finset.sum_lt_sum hle ⟨x, Finset.mem_univ x, hlt⟩
      _ = Fintype.card V * (Fintype.card V - 1) := by simp
  omega

/-- Every 8-vertex `C_{≥ 8}`-free graph with `22` edges is `K_2 ∪_w K_7`: a 7-clique `K` and a
    pendant vertex `z ∉ K` adjacent to a unique vertex `w ∈ K`. -/
lemma eight_vertex_no_C8_22 {V : Type*} [Fintype V] [DecidableEq V]
    (hV8 : Fintype.card V = 8) (G : SimpleGraph V) (he : 22 ≤ G.edgeSet.ncard)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    ∃ (w z : V) (K : Finset V), w ∈ K ∧ z ∉ K ∧ K.card = 7 ∧ G.Adj w z ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) := by
  have hnot2 : ¬ IsTwoConnected G := fun h2c => by
    have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  obtain ⟨w, A, B, hwA, hwB, hdisj, hunion, hApos, hAle, _, hedge⟩ := cut_vertex_split (by omega) hnot2
  have hsum : A.card + B.card = 7 := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ, hV8] at this; exact this
  have hA_ub := edgeSet_ncard_le_clique (G.induce (insert w A : Set V))
  have hB_ub := edgeSet_ncard_le_clique (G.induce (insert w B : Set V))
  rw [card_coe_insert_finset hwA] at hA_ub
  rw [card_coe_insert_finset hwB] at hB_ub
  have hA1 : A.card = 1 := by
    have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases this with h | h | h
    · exact h
    · rw [h] at hA_ub hsum
      have hB : B.card = 5 := by omega
      rw [hB] at hB_ub; omega
    · rw [h] at hA_ub hsum
      have hB : B.card = 4 := by omega
      rw [hB] at hB_ub; omega
  have hB6 : B.card = 6 := by omega
  rw [hA1] at hA_ub; rw [hB6] at hB_ub
  have hAe1 : (G.induce (insert w A : Set V)).edgeSet.ncard = 1 := by omega
  have hBe21 : (G.induce (insert w B : Set V)).edgeSet.ncard = 21 := by omega
  obtain ⟨z, hzA⟩ := Finset.card_eq_one.mp hA1
  have hzw : z ≠ w := fun h => hwA (by rw [hzA]; simp [h])
  have hwz_adj : G.Adj w z := by
    have hclq := isClique_of_max_edges (G := G.induce (insert w A : Set V)) (by
      rw [card_coe_insert_finset hwA, hA1, hAe1])
    exact hclq ⟨w, Set.mem_insert _ _⟩ ⟨z, Set.mem_insert_of_mem _ (by rw [hzA]; simp)⟩
      (fun h => hzw (congrArg Subtype.val h).symm)
  have hKclq : ∀ x ∈ insert w B, ∀ y ∈ insert w B, x ≠ y → G.Adj x y := by
    have hclq := isClique_of_max_edges (G := G.induce (insert w B : Set V)) (by
      rw [card_coe_insert_finset hwB, hB6, hBe21])
    intro x hx y hy hxy
    have hx' : x ∈ insert w (B : Set V) := by simpa using hx
    have hy' : y ∈ insert w (B : Set V) := by simpa using hy
    exact hclq ⟨x, hx'⟩ ⟨y, hy'⟩ (fun h => hxy (congrArg Subtype.val h))
  have hzK : z ∉ insert w B := by
    rw [Finset.mem_insert]; push Not
    exact ⟨hzw, fun hzB => Finset.disjoint_left.mp hdisj (by rw [hzA]; simp) hzB⟩
  exact ⟨w, z, insert w B, Finset.mem_insert_self _ _, hzK,
    by rw [Finset.card_insert_of_notMem hwB, hB6], hwz_adj, hKclq⟩

/-- Every 11-vertex `C_{≥ 8}`-free graph with `31` edges is `K_5 ∪_w K_7`. -/
lemma eleven_vertex_no_C8_31 {V : Type*} [Fintype V] [DecidableEq V]
    (hV11 : Fintype.card V = 11) (G : SimpleGraph V) (he : 31 ≤ G.edgeSet.ncard)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    ∃ (w : V) (K5 K7 : Finset V), w ∈ K5 ∧ w ∈ K7 ∧ K5 ∩ K7 = {w} ∧
      K5.card = 5 ∧ K7.card = 7 ∧
      (∀ x ∈ K5, ∀ y ∈ K5, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ K7, ∀ y ∈ K7, x ≠ y → G.Adj x y) := by
  have hnot2 : ¬ IsTwoConnected G := fun h2c => by
    have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  obtain ⟨w, A, B, hwA, hwB, hdisj, hunion, hApos, hAle, _, hedge⟩ := cut_vertex_split (by omega) hnot2
  have hsum : A.card + B.card = 10 := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ, hV11] at this; exact this
  have hA_ub := edgeSet_ncard_le_clique (G.induce (insert w A : Set V))
  have hB_ub := edgeSet_ncard_le_clique (G.induce (insert w B : Set V))
  rw [card_coe_insert_finset hwA] at hA_ub
  rw [card_coe_insert_finset hwB] at hB_ub
  have hA4 : A.card = 4 := by
    have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
    rcases this with h | h | h | h | h
    · have hB10 : Fintype.card (insert w B : Set V) = 10 := by rw [card_coe_insert_finset hwB]; omega
      have := no_C8_edges_le_10 hB10 (G.induce (insert w B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · have hB9 : Fintype.card (insert w B : Set V) = 9 := by rw [card_coe_insert_finset hwB]; omega
      have := no_C8_edges_le_9 hB9 (G.induce (insert w B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · have hB8 : Fintype.card (insert w B : Set V) = 8 := by rw [card_coe_insert_finset hwB]; omega
      have := no_C8_edges_le_8 hB8 (G.induce (insert w B : Set V)) (no_C8_induce hno)
      rw [h] at hA_ub; omega
    · exact h
    · rw [h] at hA_ub hsum
      have hB : B.card = 5 := by omega
      rw [hB] at hB_ub; omega
  have hB6 : B.card = 6 := by omega
  rw [hA4] at hA_ub; rw [hB6] at hB_ub
  have hAe10 : (G.induce (insert w A : Set V)).edgeSet.ncard = 10 := by omega
  have hBe21 : (G.induce (insert w B : Set V)).edgeSet.ncard = 21 := by omega
  have hK5 : ∀ x ∈ insert w A, ∀ y ∈ insert w A, x ≠ y → G.Adj x y := by
    have hclq := isClique_of_max_edges (G := G.induce (insert w A : Set V)) (by
      rw [card_coe_insert_finset hwA, hA4, hAe10])
    intro x hx y hy hxy
    have hx' : x ∈ insert w (A : Set V) := by simpa using hx
    have hy' : y ∈ insert w (A : Set V) := by simpa using hy
    exact hclq ⟨x, hx'⟩ ⟨y, hy'⟩ (fun h => hxy (congrArg Subtype.val h))
  have hK7 : ∀ x ∈ insert w B, ∀ y ∈ insert w B, x ≠ y → G.Adj x y := by
    have hclq := isClique_of_max_edges (G := G.induce (insert w B : Set V)) (by
      rw [card_coe_insert_finset hwB, hB6, hBe21])
    intro x hx y hy hxy
    have hx' : x ∈ insert w (B : Set V) := by simpa using hx
    have hy' : y ∈ insert w (B : Set V) := by simpa using hy
    exact hclq ⟨x, hx'⟩ ⟨y, hy'⟩ (fun h => hxy (congrArg Subtype.val h))
  have hinter : insert w A ∩ insert w B = {w} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxA, h2⟩
      · rfl
      · rcases h2 with rfl | hxB
        · rfl
        · exact (Finset.disjoint_left.mp hdisj hxA hxB).elim
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  exact ⟨w, insert w A, insert w B, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
    hinter, by rw [Finset.card_insert_of_notMem hwA, hA4],
    by rw [Finset.card_insert_of_notMem hwB, hB6], hK5, hK7⟩

/-- **`twelve_vertex_no_C8_structure`:** Every 12-vertex `C_{≥ 8}`-free graph with `e ≥ 32` edges
    falls into one of two tight structural cases:
    - **Case 1 (`5 + 6` cut):** a cut vertex `v` separating `A` (`|A| = 5`) and `B` (`|B| = 6`)
      with `e(A ∪ {v}) ≥ 11` and `e(B ∪ {v}) ≥ 17` (hence `B ∪ {v}` has a Hamiltonian `C_7`
      through `v` by `dirac_7_hamiltonian`); OR
    - **Case 2 (`K_5 ∪_w K_7`):** `G` contains a 5-clique `K5` and a 7-clique `K7` intersecting
      in a single vertex `w`. -/
theorem twelve_vertex_no_C8_structure {V : Type*} [Fintype V] [DecidableEq V]
    (hV12 : Fintype.card V = 12) (G : SimpleGraph V) (he : 32 ≤ G.edgeSet.ncard)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    (∃ (v : V) (A B : Finset V), v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧
      A.card = 5 ∧ B.card = 6 ∧
      11 ≤ (G.induce (insert v A : Set V)).edgeSet.ncard ∧
      17 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard ∧
      G.edgeSet.ncard ≤ (G.induce (insert v A : Set V)).edgeSet.ncard +
        (G.induce (insert v B : Set V)).edgeSet.ncard ∧
      (∃ f : Fin 7 → (insert v B : Set V), Cycles.IsSimpleCycle (G.induce (insert v B : Set V)) 7 f)) ∨
    (∃ (w : V) (K5 K7 : Finset V), w ∈ K5 ∧ w ∈ K7 ∧ K5 ∩ K7 = {w} ∧
      K5.card = 5 ∧ K7.card = 7 ∧
      (∀ x ∈ K5, ∀ y ∈ K5, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ K7, ∀ y ∈ K7, x ≠ y → G.Adj x y)) := by
  have hnot2 : ¬ IsTwoConnected G := fun h2c => by
    have := kopylov_2connected_no_C8 (by omega) G h2c (fun len f hlen hcyc => hno ⟨len, hlen, f, hcyc⟩); omega
  obtain ⟨v, A, B, hvA, hvB, hdisj, hunion, hApos, hAle, hnc, hedge⟩ := cut_vertex_split (by omega) hnot2
  have hsum : A.card + B.card = 11 := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hV12] at this; exact this
  have hA_ub := edgeSet_ncard_le_clique (G.induce (insert v A : Set V))
  have hB_ub := edgeSet_ncard_le_clique (G.induce (insert v B : Set V))
  rw [card_coe_insert_finset hvA] at hA_ub
  rw [card_coe_insert_finset hvB] at hB_ub
  have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
  rcases hcases with hA1 | hA2 | hA3 | hA4 | hA5
  · -- A.card = 1, B.card = 10: B ∪ {v} has 11 vertices and ≥ 31 edges → K_5 ∪_w K_7!
    have hB11 : Fintype.card (insert v B : Set V) = 11 := by rw [card_coe_insert_finset hvB]; omega
    rw [hA1] at hA_ub
    have hBe31 : 31 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard := by omega
    obtain ⟨w, K5', K7', hw5, hw7, hinter', h5c, h7c, hK5', hK7'⟩ :=
      eleven_vertex_no_C8_31 hB11 (G.induce (insert v B : Set V)) hBe31 (no_C8_induce hno)
    right
    let K5 : Finset V := K5'.image Subtype.val
    let K7 : Finset V := K7'.image Subtype.val
    refine ⟨w.1, K5, K7, Finset.mem_image_of_mem _ hw5, Finset.mem_image_of_mem _ hw7, ?_,
      by rw [Finset.card_image_of_injective _ Subtype.val_injective, h5c],
      by rw [Finset.card_image_of_injective _ Subtype.val_injective, h7c], ?_, ?_⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton, K5, K7]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
        have heq : a = b := Subtype.ext hab.symm
        subst heq
        have : a ∈ K5' ∩ K7' := Finset.mem_inter.mpr ⟨ha, hb⟩
        rw [hinter', Finset.mem_singleton] at this
        exact congrArg Subtype.val this
      · rintro rfl; exact ⟨⟨w, hw5, rfl⟩, ⟨w, hw7, rfl⟩⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hK5' a ha b hb (fun h => hxy (congrArg Subtype.val h))
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hK7' a ha b hb (fun h => hxy (congrArg Subtype.val h))
  · -- A.card = 2, B.card = 9: e ≤ 3 + 27 = 30 < 32
    have hB10 : Fintype.card (insert v B : Set V) = 10 := by rw [card_coe_insert_finset hvB]; omega
    have := no_C8_edges_le_10 hB10 (G.induce (insert v B : Set V)) (no_C8_induce hno)
    rw [hA2] at hA_ub; omega
  · -- A.card = 3, B.card = 8: e ≤ 6 + 24 = 30 < 32
    have hB9 : Fintype.card (insert v B : Set V) = 9 := by rw [card_coe_insert_finset hvB]; omega
    have := no_C8_edges_le_9 hB9 (G.induce (insert v B : Set V)) (no_C8_induce hno)
    rw [hA3] at hA_ub; omega
  · -- A.card = 4, B.card = 7: A ∪ {v} is K_5 (10 edges), B ∪ {v} is K_2 ∪_w K_7 (22 edges)!
    have hB8 : Fintype.card (insert v B : Set V) = 8 := by rw [card_coe_insert_finset hvB]; omega
    rw [hA4] at hA_ub
    have hBe22 : 22 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard := by omega
    have hAe10 : (G.induce (insert v A : Set V)).edgeSet.ncard = 10 := by
      have := no_C8_edges_le_8 hB8 (G.induce (insert v B : Set V)) (no_C8_induce hno); omega
    have hK5_clq : ∀ x ∈ insert v A, ∀ y ∈ insert v A, x ≠ y → G.Adj x y := by
      have hclq := isClique_of_max_edges (G := G.induce (insert v A : Set V)) (by
        rw [card_coe_insert_finset hvA, hA4, hAe10])
      intro x hx y hy hxy
      have hx' : x ∈ insert v (A : Set V) := by simpa using hx
      have hy' : y ∈ insert v (A : Set V) := by simpa using hy
      exact hclq ⟨x, hx'⟩ ⟨y, hy'⟩ (fun h => hxy (congrArg Subtype.val h))
    obtain ⟨w', z', K7', hw'7, hz'7, hK7'card, hw'z', hK7'clq⟩ :=
      eight_vertex_no_C8_22 hB8 (G.induce (insert v B : Set V)) hBe22 (no_C8_induce hno)
    let K7 : Finset V := K7'.image Subtype.val
    have hK7_card : K7.card = 7 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hK7'card]
    have hK7_clq : ∀ x ∈ K7, ∀ y ∈ K7, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hK7'clq a ha b hb (fun h => hxy (congrArg Subtype.val h))
    by_cases hvK7 : v ∈ K7
    · -- v ∈ K7: then insert v A (K_5) and K7 (K_7) intersect in {v} → Case 2!
      right
      refine ⟨v, insert v A, K7, Finset.mem_insert_self _ _, hvK7, ?_,
        by rw [Finset.card_insert_of_notMem hvA, hA4], hK7_card, hK5_clq, hK7_clq⟩
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxA, hxK7⟩
        · rfl
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxK7
          rcases Set.mem_insert_iff.mp b.2 with hbv | hbB
          · exact hbv
          · exact (Finset.disjoint_left.mp hdisj hxA (Finset.mem_coe.mp hbB)).elim
      · rintro rfl; exact ⟨Or.inl rfl, hvK7⟩
    · -- v ∉ K7: then v = z', so w' ∈ K7 is a cut vertex separating A' = insert v A (|A'| = 5, e(A' ∪ {w'}) = 11)
      -- and B' = K7.erase w' (|B'| = 6, e(B' ∪ {w'}) = 21 ≥ 17) → Case 1!
      left
      have hv_eq_z' : v = z'.1 := by
        -- Since insert v B has 8 elements and K7' has 7, the unique element outside K7' is z'
        have hsub : insert z' K7' = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem hz'7, hK7'card, hB8]
        have hmem : (⟨v, Set.mem_insert _ _⟩ : (insert v B : Set V)) ∈ insert z' K7' := by
          rw [hsub]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hmem with h | h
        · exact congrArg Subtype.val h
        · exact (hvK7 (Finset.mem_image_of_mem _ h)).elim
      let w : V := w'.1
      have hwK7 : w ∈ K7 := Finset.mem_image_of_mem _ hw'7
      have hwA' : w ∉ insert v A := by
        intro h; rcases Finset.mem_insert.mp h with hwv | hwA_mem
        · exact hvK7 (hwv ▸ hwK7)
        · rcases Set.mem_insert_iff.mp w'.2 with h2 | hwB_mem
          · exact hvK7 (h2 ▸ hwK7)
          · exact Finset.disjoint_left.mp hdisj hwA_mem (Finset.mem_coe.mp hwB_mem)
      let A' : Finset V := insert v A
      let B' : Finset V := K7.erase w
      have hwB' : w ∉ B' := Finset.notMem_erase w K7
      have hdisj' : Disjoint A' B' := by
        rw [Finset.disjoint_left]
        intro x hxA' hxB'
        have hxK7 : x ∈ K7 := Finset.mem_of_mem_erase hxB'
        rcases Finset.mem_insert.mp hxA' with rfl | hxA
        · exact hvK7 hxK7
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxK7
          rcases Set.mem_insert_iff.mp b.2 with h2 | hbB
          · exact hvA (h2 ▸ hxA)
          · exact Finset.disjoint_left.mp hdisj hxA (Finset.mem_coe.mp hbB)
      have hA'c : A'.card = 5 := by rw [Finset.card_insert_of_notMem hvA, hA4]
      have hB'c : B'.card = 6 := by rw [Finset.card_erase_of_mem hwK7, hK7_card]
      have hB'eq : insert w B' = K7 := Finset.insert_erase hwK7
      -- e(insert w A') ≥ 11: all 10 edges of A' (K_5) plus the edge s(w, v)!
      have heA' : 11 ≤ (G.induce (insert w A' : Set V)).edgeSet.ncard := by
        have h1 := inducedDoubleEdges_induce G (insert w A')
        rw [Finset.coe_insert] at h1
        have h2 := inducedDoubleEdges_erase G (insert w A') (Finset.mem_insert_self w A')
        rw [Finset.erase_insert hwA'] at h2
        have h3 := inducedDoubleEdges_induce G (insert v A)
        rw [Finset.coe_insert] at h3
        change inducedDoubleEdges G (insert w A') = inducedDoubleEdges G (insert v A) + 2 * (G.neighborFinset w ∩ insert w A').card at h2
        have hdegw : 1 ≤ (G.neighborFinset w ∩ insert w A').card := by
          refine Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
          rw [mem_neighborFinset, hv_eq_z']; exact hw'z'
        omega
      have heB'_21 : (G.induce (insert w B' : Set V)).edgeSet.ncard = 21 := by
        have h1 := inducedDoubleEdges_induce G (insert w B')
        rw [Finset.coe_insert] at h1
        have hclq_sum : inducedDoubleEdges G (insert w B') = 42 := by
          rw [hB'eq]; unfold inducedDoubleEdges
          have heach : ∀ x ∈ K7, (G.neighborFinset x ∩ K7).card = 6 := by
            intro x hx
            have heq : G.neighborFinset x ∩ K7 = K7.erase x := by
              ext y; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
              exact ⟨fun ⟨hadj, hy⟩ => ⟨hadj.ne', hy⟩, fun ⟨hyx, hy⟩ => ⟨hK7_clq x hx y hy hyx.symm, hy⟩⟩
            rw [heq, Finset.card_erase_of_mem hx, hK7_card]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, hK7_card]; rfl
        omega
      have heB' : 17 ≤ (G.induce (insert w B' : Set V)).edgeSet.ncard := by omega
      have hG_le32 : G.edgeSet.ncard ≤ 32 := by
        have := no_C8_edges_le_8 hB8 (G.induce (insert v B : Set V)) (no_C8_induce hno); omega
      have hcard7 : Fintype.card (insert w B' : Set V) = 7 := by
        rw [card_coe_insert_finset hwB', hB'c]
      exact ⟨w, A', B', hwA', hwB', hdisj', hA'c, hB'c, heA', heB', by omega,
        dirac_7_hamiltonian hcard7 _ heB'⟩
  · -- A.card = 5, B.card = 6: Case 1 directly!
    left
    have hB6 : B.card = 6 := by omega
    rw [hA5] at hA_ub; rw [hB6] at hB_ub
    have hAe11 : 11 ≤ (G.induce (insert v A : Set V)).edgeSet.ncard := by omega
    have hBe17 : 17 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard := by omega
    have hcard7 : Fintype.card (insert v B : Set V) = 7 := by
      rw [card_coe_insert_finset hvB, hB6]
    exact ⟨v, A, B, hvA, hvB, hdisj, hA5, hB6, hAe11, hBe17, by omega,
      dirac_7_hamiltonian hcard7 _ hBe17⟩

end Erdos580.Order25Structure
