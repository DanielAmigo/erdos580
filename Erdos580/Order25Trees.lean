import Erdos580.Order25Structure
import Erdos580.Spiders

/-!
# Order-8 Internal Tree Embeddings in 12-Vertex Graphs with `e ≥ 32`

Using `Order25Structure.lean`, we prove the structural embedding lemmas for the order-8
internal trees that arise at `m = 12, f = 8` (`n ≤ 25`):

1. **`exists_tree_centroid` & `embed_any_order8_of_K5_K7`**:
   Every tree `T0` on `8` vertices embeds into any graph containing `K_5 ∪_w K_7`
   (Case 2 of `twelve_vertex_no_C8_structure`), proved universally via the tree centroid!
2. **`six_vertex_11_traceable`**:
   Every 6-vertex graph with `≥ 11` edges has a Hamiltonian path `P_6` starting at any
   prescribed vertex `v`.
3. **`longest_cycle_has_deg6`**:
   If `C` is a longest cycle of length `c ≥ 8` in a 12-vertex graph `G` with `e ≥ 32`,
   then some vertex on `C` has `deg_G ≥ 6`.
4. **Universal cycle embeddings**:
   - From any cycle `C` of length `c ≥ 8` and a vertex `C[0]` with `deg_G(C[0]) ≥ 6`,
     we embed `S(1,1,5)`, `S(1,2,4)`, `S(1,3,3)`, `S(1,1,1,4)`, and `S(1,1,2,3)`.
   - From any cycle `C` of length `c ≥ 8` with a chord of length `3 ≤ d ≤ c / 2`,
     we embed `S(2,2,3)`.
-/

open SimpleGraph
open scoped Classical BigOperators

namespace Erdos580.Order25Trees

open Erdos580.Kopylov
open Erdos580.KopylovGeneral
open Erdos580.Order25Structure

/-! ### Part 1: Universal Tree Centroid and `embed_any_order8_of_K5_K7` -/

/-- In a tree `T`, the branch of `v` away from `u` consists of all vertices `x` whose unique
    path from `v` does not pass through `u`. -/
private noncomputable def treeBranch {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (u v : W) : Finset W :=
  Finset.univ.filter (fun x => u ∉ (hT.existsUnique_path v x).choose.support)

private lemma mem_treeBranch_iff {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {u v x : W} :
    x ∈ treeBranch hT u v ↔ ∃ p : T.Walk v x, u ∉ p.support := by
  simp only [treeBranch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨(hT.existsUnique_path v x).choose, h⟩
  · rintro ⟨p, hp⟩
    let q : T.Path v x := ⟨p.bypass, p.bypass_isPath⟩
    have huniq := (hT.existsUnique_path v x).choose_spec.2 q.1 q.2
    rw [← huniq]
    exact fun h => hp (Walk.support_bypass_subset_support p h)

private lemma treeBranch_disjoint_compl {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {u v : W} (huv : T.Adj u v) :
    Disjoint (treeBranch hT u v) (treeBranch hT v u) ∧
    treeBranch hT u v ∪ treeBranch hT v u = Finset.univ := by
  constructor
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_treeBranch_iff] at hx1 hx2
    obtain ⟨p1, hp1⟩ := hx1
    obtain ⟨p2, hp2⟩ := hx2
    let q1 : T.Path v x := ⟨p1.bypass, p1.bypass_isPath⟩
    let q2 : T.Path u x := ⟨p2.bypass, p2.bypass_isPath⟩
    have hq1_no : u ∉ q1.1.support := fun h => hp1 (Walk.support_bypass_subset_support p1 h)
    let q1' : T.Path u x := ⟨Walk.cons huv q1.1, Walk.IsPath.cons q1.2 hq1_no⟩
    have hsub := hT.isAcyclic.subsingleton_path u x
    have heq : q1' = q2 := @Subsingleton.elim _ hsub q1' q2
    have hv_in : v ∈ q1'.1.support := by simp [q1']
    rw [heq] at hv_in
    exact hp2 (Walk.support_bypass_subset_support p2 hv_in)
  · ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_treeBranch_iff]
    let p := (hT.existsUnique_path v x).choose
    have hp_path : p.IsPath := (hT.existsUnique_path v x).choose_spec.1
    by_cases hu : u ∈ p.support
    · right
      refine ⟨p.dropUntil u hu, ?_⟩
      intro hv
      have htake := p.take_spec hu
      have hnodup := hp_path.support_nodup
      have hne : v ≠ u := huv.ne.symm
      have hlen : 0 < (p.takeUntil u hu).length := by
        by_contra h0; push Not at h0
        have heq := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
        exact hne heq
      have hdrop_ne : v ∉ (p.dropUntil u hu).support := by
        intro hv_in
        have hperm := Walk.support_append (p.takeUntil u hu) (p.dropUntil u hu)
        rw [htake] at hperm
        rw [hperm] at hnodup
        have hv_left : v ∈ (p.takeUntil u hu).support := Walk.start_mem_support _
        have hv_right : v ∈ (p.dropUntil u hu).support.tail := by
          cases hds : (p.dropUntil u hu).support with
          | nil => exact (Walk.support_ne_nil _ hds).elim
          | cons a tl =>
            have ha : a = u := by
              have h0 := Walk.head_support (p.dropUntil u hu)
              simp [hds] at h0; exact h0
            rw [hds, ha, List.mem_cons] at hv_in
            exact hv_in.elim (fun h => (hne h).elim) id
        exact (List.nodup_append.mp hnodup).2.2 v hv_left v hv_right rfl
      exact hdrop_ne hv
    · left; exact ⟨p, hu⟩

/-- **Tree Centroid Theorem (`exists_tree_centroid`):** Every tree `T` on `|W| ≥ 2` vertices has a
    centroid vertex `c` and a split `V \ {c} = A ∪ B` with no edges between `A` and `B` and
    `1 ≤ |A| ≤ |W| / 2`. -/
theorem exists_tree_centroid {W : Type*} [Fintype W] [DecidableEq W]
    (hW2 : 2 ≤ Fintype.card W) (T : SimpleGraph W) (hT : T.IsTree) :
    ∃ (c : W) (A B : Finset W), c ∉ A ∧ c ∉ B ∧ Disjoint A B ∧
      A ∪ B = Finset.univ.erase c ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ T.Adj x y) ∧
      1 ≤ A.card ∧ A.card ≤ Fintype.card W / 2 := by
  let maxBr (u : W) : ℕ := (T.neighborFinset u).sup (fun v => (treeBranch hT u v).card)
  have huniv_ne : (Finset.univ : Finset W).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ maxBr huniv_ne
  -- Claim: every neighbor v of c has (treeBranch hT c v).card ≤ Fintype.card W / 2!
  have hc_le : ∀ v, T.Adj c v → (treeBranch hT c v).card ≤ Fintype.card W / 2 := by
    intro v hcv
    by_contra hgt; push Not at hgt
    have hmax_ge : (treeBranch hT c v).card ≤ maxBr c :=
      Finset.le_sup (f := fun w => (treeBranch hT c w).card) ((mem_neighborFinset T c v).mpr hcv)
    have hmax_v_lt : maxBr v < (treeBranch hT c v).card := by
      dsimp only [maxBr]
      have hnb_ne : (T.neighborFinset v).Nonempty := ⟨c, (mem_neighborFinset T v c).mpr hcv.symm⟩
      rw [Finset.sup_lt_iff (by omega : 0 < (treeBranch hT c v).card)]
      intro w hw
      have hvw : T.Adj v w := (mem_neighborFinset T v w).mp hw
      by_cases hwc : w = c
      · rw [hwc]
        obtain ⟨hdisj, hunion⟩ := treeBranch_disjoint_compl hT hcv
        have hsum : (treeBranch hT c v).card + (treeBranch hT v c).card = Fintype.card W := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        omega
      · -- w ≠ c: treeBranch hT v w ⊂ treeBranch hT c v (strictly since v ∈ treeBranch hT c v \ treeBranch hT v w)
        have hsub : treeBranch hT v w ⊂ treeBranch hT c v := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · rw [mem_treeBranch_iff] at hx ⊢
            obtain ⟨p, hp⟩ := hx
            -- v ∉ p.support and w ≠ c; if c ∈ p.support then takeUntil c + (c-v) gives a cycle in T!
            have hc_not : c ∉ p.support := by
              intro hc_in
              let q := (p.takeUntil c hc_in).bypass
              have hq_path : q.IsPath := (p.takeUntil c hc_in).bypass_isPath
              have hv_not_q : v ∉ q.support := fun hv_in =>
                hp (Walk.support_takeUntil_subset_support p hc_in (Walk.support_bypass_subset_support _ hv_in))
              let q1 : T.Path v c := ⟨Walk.cons hvw q, Walk.IsPath.cons hq_path hv_not_q⟩
              let q2 : T.Path v c := ⟨Walk.cons hcv.symm Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hcv.ne.symm])⟩
              have hsub_p := hT.isAcyclic.subsingleton_path v c
              have heq_p : q1 = q2 := @Subsingleton.elim _ hsub_p q1 q2
              have hlen1 : 2 ≤ q1.1.length := by
                have hq_pos : 1 ≤ q.length := by
                  by_contra h0; push Not at h0
                  exact hwc (Walk.eq_of_length_eq_zero (show q.length = 0 by omega))
                simp [q1]; omega
              have hlen2 : q2.1.length = 1 := rfl
              rw [heq_p] at hlen1; omega
            exact ⟨Walk.cons hvw p, fun hc_in => by
              simp only [Walk.support_cons, List.mem_cons] at hc_in
              exact hc_in.elim hcv.ne hc_not⟩
          · have hv_in : v ∈ treeBranch hT c v := (mem_treeBranch_iff hT).mpr ⟨Walk.nil, by simp [hcv.ne]⟩
            rw [← heq, mem_treeBranch_iff] at hv_in
            obtain ⟨p, hp⟩ := hv_in
            exact hp (Walk.end_mem_support p)
        exact Finset.card_lt_card hsub
    have := hc_min v (Finset.mem_univ v)
    omega
  -- Pick any neighbor v0 of c!
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v0, hcv0⟩ := hT.connected.preconnected.exists_adj_of_nontrivial c
  let A := treeBranch hT c v0
  let B := (Finset.univ.erase c) \ A
  have hcA : c ∉ A := by
    rw [mem_treeBranch_iff]; rintro ⟨p, hp⟩; exact hp (Walk.end_mem_support p)
  have hcB : c ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hA_sub : A ⊆ Finset.univ.erase c := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hxc => hcA (hxc ▸ hx), Finset.mem_univ _⟩
  have hunion : A ∪ B = Finset.univ.erase c := Finset.union_sdiff_of_subset hA_sub
  have hno_cross : ∀ x ∈ A, ∀ y ∈ B, ¬ T.Adj x y := by
    intro x hx y hy hxy
    have hyc : y ≠ c := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
    have hy_inA : y ∈ A := by
      rw [mem_treeBranch_iff] at hx ⊢
      obtain ⟨p, hp⟩ := hx
      exact ⟨p.append (Walk.cons hxy Walk.nil), fun hc_in => by
        rw [Walk.support_append] at hc_in
        rcases List.mem_append.mp hc_in with h1 | h2
        · exact hp h1
        · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
          exact hyc h2.symm⟩
    exact (Finset.mem_sdiff.mp hy).2 hy_inA
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v0, (mem_treeBranch_iff hT).mpr ⟨Walk.nil, by simp [hcv0.ne]⟩⟩
  exact ⟨c, A, B, hcA, hcB, hdisj, hunion, hno_cross, hA_pos, hc_le v0 hcv0⟩

/-- **Universal `K_5 ∪_w K_7` embedding (`embed_any_order8_of_K5_K7`):**
    EVERY tree `T0` on `8` vertices embeds into ANY graph `G` containing a 5-clique `K5` and
    a 7-clique `K7` intersecting in a single vertex `w`. -/
theorem embed_any_order8_of_K5_K7 {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (hW8 : Fintype.card W = 8) (T0 : SimpleGraph W) (hT0 : T0.IsTree)
    (G : SimpleGraph V) (w : V) (K5 K7 : Finset V)
    (hw5 : w ∈ K5) (hw7 : w ∈ K7) (hinter : K5 ∩ K7 = {w})
    (hK5c : K5.card = 5) (hK7c : K7.card = 7)
    (hK5 : ∀ x ∈ K5, ∀ y ∈ K5, x ≠ y → G.Adj x y)
    (hK7 : ∀ x ∈ K7, ∀ y ∈ K7, x ≠ y → G.Adj x y) :
    T0.IsContained G := by
  obtain ⟨c, A, B, hcA, hcB, hdisj, hunion, hno_cross, hApos, hAle⟩ :=
    exists_tree_centroid (by omega) T0 hT0
  have hAB_sum : A.card + B.card = 7 := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, hW8] at this; exact this
  have hA_le4 : A.card ≤ 4 := by omega
  have hB_le6 : B.card ≤ 6 := by omega
  let K5' := K5.erase w
  let K7' := K7.erase w
  have hK5'_card : K5'.card = 4 := by rw [Finset.card_erase_of_mem hw5, hK5c]
  have hK7'_card : K7'.card = 6 := by rw [Finset.card_erase_of_mem hw7, hK7c]
  have hdisjK : Disjoint K5' K7' := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have hmem : z ∈ K5 ∩ K7 := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp h1).1 hmem
  -- Injections A ↪ K5' and B ↪ K7'
  have hexA : ∃ fA : A → K5', Function.Injective fA := by
    have hcard : Fintype.card A ≤ Fintype.card K5' := by simp [hK5'_card, hA_le4]
    exact Function.Embedding.nonempty_of_card_le hcard |>.elim (fun e => ⟨e, e.injective⟩)
  have hexB : ∃ fB : B → K7', Function.Injective fB := by
    have hcard : Fintype.card B ≤ Fintype.card K7' := by simp [hK7'_card, hB_le6]
    exact Function.Embedding.nonempty_of_card_le hcard |>.elim (fun e => ⟨e, e.injective⟩)
  obtain ⟨fA, hfA⟩ := hexA
  obtain ⟨fB, hfB⟩ := hexB
  let φ : W → V := fun x =>
    if hxA : x ∈ A then (fA ⟨x, hxA⟩).1
    else if hxB : x ∈ B then (fB ⟨x, hxB⟩).1
    else w
  have hφ_c : φ c = w := by simp [φ, hcA, hcB]
  have hφ_inK5' : ∀ x (hx : x ∈ A), φ x ∈ K5' := fun x hx => by simp [φ, hx]
  have hφ_inK7' : ∀ x (hx : x ∈ B), φ x ∈ K7' := fun x hx => by
    have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hdisj h hx
    simp [φ, hxA, hx]
  have hcover : ∀ x : W, x = c ∨ x ∈ A ∨ x ∈ B := fun x => by
    by_cases hxc : x = c
    · exact Or.inl hxc
    · have : x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ _⟩
      exact Or.inr (Finset.mem_union.mp this)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    rcases hcover x with rfl | hxA | hxB <;> rcases hcover y with rfl | hyA | hyB
    · rfl
    · rw [hφ_c] at hxy; exact ((Finset.mem_erase.mp (hφ_inK5' y hyA)).1 hxy.symm).elim
    · rw [hφ_c] at hxy; exact ((Finset.mem_erase.mp (hφ_inK7' y hyB)).1 hxy.symm).elim
    · rw [hφ_c] at hxy; exact ((Finset.mem_erase.mp (hφ_inK5' x hxA)).1 hxy).elim
    · simp only [φ, dif_pos hxA, dif_pos hyA] at hxy
      exact congrArg Subtype.val (hfA (Subtype.ext hxy))
    · exact (Finset.disjoint_left.mp hdisjK (hφ_inK5' x hxA) (hxy ▸ hφ_inK7' y hyB)).elim
    · rw [hφ_c] at hxy; exact ((Finset.mem_erase.mp (hφ_inK7' x hxB)).1 hxy).elim
    · exact (Finset.disjoint_left.mp hdisjK (hxy ▸ hφ_inK5' y hyA) (hφ_inK7' x hxB)).elim
    · have hxnA : x ∉ A := fun h => Finset.disjoint_left.mp hdisj h hxB
      have hynA : y ∉ A := fun h => Finset.disjoint_left.mp hdisj h hyB
      simp only [φ, dif_neg hxnA, dif_pos hxB, dif_neg hynA, dif_pos hyB] at hxy
      exact congrArg Subtype.val (hfB (Subtype.ext hxy))
  refine ⟨⟨⟨φ, fun {x y} hadj => ?_⟩, hφ_inj⟩⟩
  have hne : φ x ≠ φ y := fun h => hadj.ne (hφ_inj h)
  rcases hcover x with rfl | hxA | hxB <;> rcases hcover y with rfl | hyA | hyB
  · exact (hadj.ne rfl).elim
  · rw [hφ_c]; exact hK5 w hw5 _ (Finset.mem_of_mem_erase (hφ_inK5' y hyA)) (hφ_c ▸ hne)
  · rw [hφ_c]; exact hK7 w hw7 _ (Finset.mem_of_mem_erase (hφ_inK7' y hyB)) (hφ_c ▸ hne)
  · rw [hφ_c]; exact hK5 _ (Finset.mem_of_mem_erase (hφ_inK5' x hxA)) w hw5 (hφ_c ▸ hne)
  · exact hK5 _ (Finset.mem_of_mem_erase (hφ_inK5' x hxA)) _ (Finset.mem_of_mem_erase (hφ_inK5' y hyA)) hne
  · exact (hno_cross x hxA y hyB hadj).elim
  · rw [hφ_c]; exact hK7 _ (Finset.mem_of_mem_erase (hφ_inK7' x hxB)) w hw7 (hφ_c ▸ hne)
  · exact (hno_cross y hyA x hxB hadj.symm).elim
  · exact hK7 _ (Finset.mem_of_mem_erase (hφ_inK7' x hxB)) _ (Finset.mem_of_mem_erase (hφ_inK7' y hyB)) hne

/-! ### Part 2: `six_vertex_11_traceable` (6 vertices, `e ≥ 11` → `P_6` starting at any `v`) -/

/-- Helper: in a complete graph on `N ≥ 1` vertices (every pair `x ≠ y` adjacent), any prescribed
    vertex `v` starts a Hamiltonian path, and any two distinct prescribed vertices `v ≠ u` are the
    first and last vertices of a Hamiltonian path. -/
lemma clique_path_between {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hclq : ∀ x y : V, x ≠ y → G.Adj x y)
    {v u : V} (hvu : v ≠ u) :
    ∃ P : Fin (Fintype.card V) → V, Function.Injective P ∧
      P ⟨0, Fintype.card_pos_iff.mpr ⟨v⟩⟩ = v ∧
      P ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)⟩ = u ∧
      ∀ i : Fin (Fintype.card V - 1), G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
  let N := Fintype.card V
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨v, u, hvu⟩
  let R : Finset V := (Finset.univ.erase v).erase u
  have hR_card : R.card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
  let eR' : Fin (N - 2) ≃ R := (Fintype.equivFinOfCardEq (by simp [hR_card])).symm
  let P : Fin N → V := fun i =>
    if h0 : i.1 = 0 then v
    else if hlast : i.1 = N - 1 then u
    else (eR' ⟨i.1 - 1, by omega⟩).1
  have hP_inj : Function.Injective P := by
    intro a b hab
    dsimp only [P] at hab
    split_ifs at hab with ha0 hb0 hbl haL hb0' hbL'
    · exact Fin.ext (by omega)
    · exact (hvu hab).elim
    · exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eR' _).2)).1 hab.symm).elim
    · exact (hvu hab.symm).elim
    · exact Fin.ext (by omega)
    · exact ((Finset.mem_erase.mp (eR' _).2).1 hab.symm).elim
    · exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eR' _).2)).1 hab).elim
    · exact ((Finset.mem_erase.mp (eR' _).2).1 hab).elim
    · have h1 := congrArg Fin.val (eR'.injective (Subtype.ext hab))
      dsimp at h1; exact Fin.ext (by omega)
  refine ⟨P, hP_inj, by simp [P], by simp [P, N, show Fintype.card V - 1 ≠ 0 by omega], fun i => ?_⟩
  exact hclq _ _ (fun h => by have := congrArg Fin.val (hP_inj h); dsimp at this; omega)

/-- **`six_vertex_11_traceable_or_K5`:** Every 6-vertex graph with `≥ 11` edges and a prescribed
    vertex `v` EITHER has a Hamiltonian path `P_6` starting at `v`, OR contains a 5-clique `K5`
    containing `v` (and has exactly `11` edges, forcing `B ∪ {v} = K_7` in Case 1 of
    `twelve_vertex_no_C8_structure`!). -/
theorem six_vertex_11_traceable_or_K5 {V : Type*} [Fintype V] [DecidableEq V]
    (hV6 : Fintype.card V = 6) (G : SimpleGraph V) (he : 11 ≤ G.edgeSet.ncard) (v : V) :
    (∃ P : Fin 6 → V, Function.Injective P ∧ P ⟨0, by omega⟩ = v ∧
      ∀ i : Fin 5, G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩)) ∨
    (G.edgeSet.ncard = 11 ∧ ∃ K5 : Finset V, v ∈ K5 ∧ K5.card = 5 ∧
      ∀ a ∈ K5, ∀ b ∈ K5, a ≠ b → G.Adj a b) := by
  -- Helper: a Hamiltonian cycle C_6 immediately gives a P_6 starting at v!
  have of_C6 : (∃ f : Fin 6 → V, Cycles.IsSimpleCycle G 6 f) →
      ∃ P : Fin 6 → V, Function.Injective P ∧ P ⟨0, by omega⟩ = v ∧
        ∀ i : Fin 5, G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩) := by
    rintro ⟨f, hcyc⟩
    have hsurj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hcyc.2.1, by simp [hV6]⟩ |>.2
    obtain ⟨i0, hi0⟩ := hsurj v
    let P : Fin 6 → V := fun r => f ⟨(i0.1 + r.1) % 6, Nat.mod_lt _ (by omega)⟩
    refine ⟨P, ?_, ?_, ?_⟩
    · intro a b hab
      have h1 := congrArg Fin.val (hcyc.2.1 hab)
      dsimp at h1
      have hd1 : (i0.1 + a.1) % 6 = if i0.1 + a.1 < 6 then i0.1 + a.1 else i0.1 + a.1 - 6 := by
        split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
      have hd2 : (i0.1 + b.1) % 6 = if i0.1 + b.1 < 6 then i0.1 + b.1 else i0.1 + b.1 - 6 := by
        split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
      rw [hd1, hd2] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
    · dsimp [P]; rw [← hi0]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i0.2)
    · intro i
      have hstep := hcyc.2.2 ⟨(i0.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩
      have hnext : ((i0.1 + i.1) % 6 + 1) % 6 = (i0.1 + (i.1 + 1)) % 6 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
      convert hstep using 2; exact Fin.ext hnext.symm
  -- Check Ore's condition on G!
  by_cases hore : ∀ a b : V, a ≠ b → ¬ G.Adj a b → 6 ≤ G.degree a + G.degree b
  · left
    obtain ⟨f, hcyc⟩ := ore_hamiltonian (by omega) G (fun a b hab hna => by rw [hV6]; exact hore a b hab hna)
    exact of_C6 ⟨fun i => f ⟨i.1, by omega⟩, by
      refine ⟨by omega, fun a b hab => Fin.ext (by have := congrArg Fin.val (hcyc.2.1 hab); simpa using this), fun i => ?_⟩
      have h := hcyc.2.2 ⟨i.1, by omega⟩
      convert h using 2; ext; simp [hV6]⟩
  · push Not at hore
    obtain ⟨x, y, hxy, hnadj, hsum_lt⟩ := hore
    -- Count edges via x, y, and R = univ \ {x, y} (4 vertices, ≤ 6 edges)!
    let R : Finset V := (Finset.univ.erase x).erase y
    have hR_card : R.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hV6]
    have hG_sum := inducedDoubleEdges_univ G
    have hstep1 := inducedDoubleEdges_erase G Finset.univ (Finset.mem_univ x)
    have hstep2 := inducedDoubleEdges_erase G (Finset.univ.erase x)
      (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
    have hR_ub := inducedDoubleEdges_le_clique G R
    rw [hR_card] at hR_ub
    have hdx : (G.neighborFinset x ∩ Finset.univ).card = G.degree x := by
      rw [Finset.inter_univ, card_neighborFinset_eq_degree]
    have hdy : (G.neighborFinset y ∩ Finset.univ.erase x).card = G.degree y := by
      rw [← card_neighborFinset_eq_degree]; congr 1; ext w
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hwx => hnadj (hwx ▸ h.symm)⟩⟩
    rw [hdx] at hstep1; rw [hdy] at hstep2
    change inducedDoubleEdges G (Finset.univ.erase x) = inducedDoubleEdges G R + 2 * G.degree y at hstep2
    have hsum5 : G.degree x + G.degree y = 5 := by omega
    have he11 : G.edgeSet.ncard = 11 := by omega
    have hR12 : inducedDoubleEdges G R = 12 := by omega
    have hR_clq : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → G.Adj a b := by
      have h1 : inducedDoubleEdges G R = 2 * (G.induce (R : Set V)).edgeSet.ncard := by
        rw [← inducedDoubleEdges_univ (G.induce (R : Set V))]
        unfold inducedDoubleEdges
        simp only [Finset.inter_univ]
        rw [← Finset.sum_attach R (fun z => (G.neighborFinset z ∩ R).card)]
        have huniv : (Finset.univ : Finset (R : Set V)) = R.attach := by ext ⟨z, hz⟩; simp
        rw [huniv]
        refine Finset.sum_congr rfl (fun ⟨z, hz⟩ _ => ?_)
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
        · intro w hw; rw [mem_neighborFinset]; exact (mem_neighborFinset G z w).mp (Finset.mem_inter.mp hw).1
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨w, hw⟩ hmem
          have hadj : G.Adj z w := (mem_neighborFinset (G.induce (R : Set V)) ⟨z, hz⟩ ⟨w, hw⟩).mp hmem
          exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hadj, hw⟩, rfl⟩
      have hclq := isClique_of_max_edges (G := G.induce (R : Set V))
        (by rw [show Fintype.card (R : Set V) = R.card from Fintype.card_coe R, hR_card]; omega)
      intro a ha b hb hab
      exact hclq ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h))
    have hNx_sub : G.neighborFinset x ⊆ R := fun w hw => by
      have hadj := (mem_neighborFinset G x w).mp hw
      exact Finset.mem_erase.mpr ⟨fun hwy => hnadj (hwy ▸ hadj), Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ _⟩⟩
    have hNy_sub : G.neighborFinset y ⊆ R := fun w hw => by
      have hadj := (mem_neighborFinset G y w).mp hw
      exact Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_erase.mpr ⟨fun hwx => hnadj (hwx ▸ hadj.symm), Finset.mem_univ _⟩⟩
    have hdx_le4 : G.degree x ≤ 4 := by
      rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hNx_sub).trans (by rw [hR_card])
    have hdy_le4 : G.degree y ≤ 4 := by
      rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hNy_sub).trans (by rw [hR_card])
    -- Subcase A: d(x) ≥ 2 and d(y) ≥ 2 → C_6!
    by_cases hboth2 : 2 ≤ G.degree x ∧ 2 ≤ G.degree y
    · left
      have hinter_ne : (G.neighborFinset x ∩ G.neighborFinset y).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint (G.neighborFinset x) (G.neighborFinset y) := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have h1 := Finset.card_le_card (Finset.union_subset hNx_sub hNy_sub)
        rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hR_card] at h1
        omega
      obtain ⟨w, hw⟩ := hinter_ne
      have hwx : G.Adj x w := (mem_neighborFinset G x w).mp (Finset.mem_inter.mp hw).1
      have hwy : G.Adj y w := (mem_neighborFinset G y w).mp (Finset.mem_inter.mp hw).2
      have hwR : w ∈ R := hNx_sub (Finset.mem_inter.mp hw).1
      have hex_ab : ∃ a b : V, a ∈ G.neighborFinset x ∧ b ∈ G.neighborFinset y ∧ a ≠ w ∧ b ≠ w ∧ a ≠ b := by
        by_cases hx3 : 3 ≤ G.degree x
        · have hy2 : 1 ≤ (G.neighborFinset y |>.erase w).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hw).2, card_neighborFinset_eq_degree]; omega
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hy2
          have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
          have hbN : b ∈ G.neighborFinset y := (Finset.mem_erase.mp hb).2
          have hx_rem : 1 ≤ ((G.neighborFinset x |>.erase w).erase b).card := by
            have h1 : (G.neighborFinset x |>.erase w).card = G.degree x - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hw).1, card_neighborFinset_eq_degree]
            have h3 : ((G.neighborFinset x).erase w).card - 1 ≤ (((G.neighborFinset x).erase w).erase b).card := by
              by_cases hbm : b ∈ (G.neighborFinset x).erase w
              · rw [Finset.card_erase_of_mem hbm]
              · rw [Finset.erase_eq_of_notMem hbm]; omega
            omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hx_rem
          exact ⟨a, b, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2, hbN,
            (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1, hbw, (Finset.mem_erase.mp ha).1⟩
        · have hy3 : 3 ≤ G.degree y := by omega
          have hx2 : 1 ≤ (G.neighborFinset x |>.erase w).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hw).1, card_neighborFinset_eq_degree]; omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hx2
          have haw : a ≠ w := (Finset.mem_erase.mp ha).1
          have haN : a ∈ G.neighborFinset x := (Finset.mem_erase.mp ha).2
          have hy_rem : 1 ≤ ((G.neighborFinset y |>.erase w).erase a).card := by
            have h1 : (G.neighborFinset y |>.erase w).card = G.degree y - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hw).2, card_neighborFinset_eq_degree]
            have h3 : ((G.neighborFinset y).erase w).card - 1 ≤ (((G.neighborFinset y).erase w).erase a).card := by
              by_cases ham : a ∈ (G.neighborFinset y).erase w
              · rw [Finset.card_erase_of_mem ham]
              · rw [Finset.erase_eq_of_notMem ham]; omega
            omega
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hy_rem
          exact ⟨a, b, haN, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2,
            haw, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1, (Finset.mem_erase.mp hb).1.symm⟩
      obtain ⟨a, b, haN, hbN, haw, hbw, hab⟩ := hex_ab
      have haR : a ∈ R := hNx_sub haN
      have hbR : b ∈ R := hNy_sub hbN
      have hd_pos : 1 ≤ (((R.erase w).erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbw, hbR⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨haw, haR⟩),
            Finset.card_erase_of_mem hwR, hR_card]
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hd_pos
      have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      have hdw : d ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
      have hdR : d ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
      have hnot_xy : ∀ z ∈ R, z ≠ x ∧ z ≠ y := fun z hz =>
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1, (Finset.mem_erase.mp hz).1⟩
      let f : Fin 6 → V := ![x, a, d, b, y, w]
      have hf_inj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
        all_goals first | rfl | exact absurd hij hxy | exact absurd hij.symm hxy |
          exact absurd hij haw | exact absurd hij.symm haw |
          exact absurd hij hbw | exact absurd hij.symm hbw |
          exact absurd hij hab | exact absurd hij.symm hab |
          exact absurd hij hda | exact absurd hij.symm hda |
          exact absurd hij hdb | exact absurd hij.symm hdb |
          exact absurd hij hdw | exact absurd hij.symm hdw |
          exact absurd hij (hnot_xy a haR).1.symm | exact absurd hij (hnot_xy a haR).1 |
          exact absurd hij (hnot_xy a haR).2.symm | exact absurd hij (hnot_xy a haR).2 |
          exact absurd hij (hnot_xy b hbR).1.symm | exact absurd hij (hnot_xy b hbR).1 |
          exact absurd hij (hnot_xy b hbR).2.symm | exact absurd hij (hnot_xy b hbR).2 |
          exact absurd hij (hnot_xy d hdR).1.symm | exact absurd hij (hnot_xy d hdR).1 |
          exact absurd hij (hnot_xy d hdR).2.symm | exact absurd hij (hnot_xy d hdR).2 |
          exact absurd hij (hnot_xy w hwR).1.symm | exact absurd hij (hnot_xy w hwR).1 |
          exact absurd hij (hnot_xy w hwR).2.symm | exact absurd hij (hnot_xy w hwR).2
      have hf_adj : ∀ i : Fin 6, G.Adj (f i) (f ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩) := by
        intro i; fin_cases i <;> simp only [f]
        · exact (mem_neighborFinset G x a).mp haN
        · exact hR_clq a haR d hdR hda.symm
        · exact hR_clq d hdR b hbR hdb
        · exact ((mem_neighborFinset G y b).mp hbN).symm
        · exact hwy
        · exact hwx.symm
      exact of_C6 ⟨f, by omega, hf_inj, hf_adj⟩
    · -- Subcase B: one of x, y has degree 1 and the other has degree 4 (so V \ {deg-1 vertex} is K_5!)
      have hex_pq : ∃ p : V, G.degree p = 1 ∧
          (∀ a ∈ (Finset.univ.erase p), ∀ b ∈ (Finset.univ.erase p), a ≠ b → G.Adj a b) := by
        have h14 : (G.degree x = 1 ∧ G.degree y = 4) ∨ (G.degree y = 1 ∧ G.degree x = 4) := by omega
        rcases h14 with ⟨hx1, hy4⟩ | ⟨hy1, hx4⟩
        · refine ⟨x, hx1, fun a ha b hb hab => ?_⟩
          have hNy_eq : G.neighborFinset y = R := Finset.eq_of_subset_of_card_le hNy_sub (by rw [card_neighborFinset_eq_degree, hR_card, hy4])
          by_cases hay : a = y
          · rw [hay] at hab ⊢
            exact (mem_neighborFinset G y b).mp (hNy_eq ▸
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_univ _⟩⟩)
          · by_cases hby : b = y
            · rw [hby] at hab ⊢
              exact ((mem_neighborFinset G y a).mp (hNy_eq ▸
                Finset.mem_erase.mpr ⟨hab, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ _⟩⟩)).symm
            · exact hR_clq a (Finset.mem_erase.mpr ⟨hay, ha⟩) b (Finset.mem_erase.mpr ⟨hby, hb⟩) hab
        · refine ⟨y, hy1, fun a ha b hb hab => ?_⟩
          have hNx_eq : G.neighborFinset x = R := Finset.eq_of_subset_of_card_le hNx_sub (by rw [card_neighborFinset_eq_degree, hR_card, hx4])
          by_cases hax : a = x
          · rw [hax] at hab ⊢
            exact (mem_neighborFinset G x b).mp (hNx_eq ▸
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩)
          · by_cases hbx : b = x
            · rw [hbx] at hab ⊢
              exact ((mem_neighborFinset G x a).mp (hNx_eq ▸
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩⟩)).symm
            · exact hR_clq a (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_erase.mpr ⟨hax, Finset.mem_univ _⟩⟩)
                b (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩⟩) hab
      obtain ⟨p, hp1, hK5⟩ := hex_pq
      let K5 : Finset V := Finset.univ.erase p
      have hK5_card : K5.card = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hV6]
      by_cases hvp : v = p
      · -- v = p: start p → u → rest of K5!
        left
        obtain ⟨u, hpu, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hp1
        have huK5 : u ∈ K5 := Finset.mem_erase.mpr ⟨hpu.ne.symm, Finset.mem_univ _⟩
        have hz_pos : 1 ≤ (K5.erase u).card := by rw [Finset.card_erase_of_mem huK5, hK5_card]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hz_pos
        have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
        have hzK5 : z ∈ K5 := (Finset.mem_erase.mp hz).2
        have hK5_fcard : Fintype.card (K5 : Set V) = 5 := by
          rw [show Fintype.card (K5 : Set V) = K5.card from Fintype.card_coe K5, hK5_card]
        obtain ⟨Q, hQ_inj, hQ0, _, hQ_adj⟩ := clique_path_between
          (G := G.induce (K5 : Set V)) (fun a b hab => hK5 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h)))
          (v := ⟨u, huK5⟩) (u := ⟨z, hzK5⟩) (fun h => hzu (congrArg Subtype.val h).symm)
        let P : Fin 6 → V := fun i =>
          if h0 : i.1 = 0 then p else (Q ⟨i.1 - 1, by rw [hK5_fcard]; omega⟩).1
        refine ⟨P, ?_, by simp [P, hvp], fun i => ?_⟩
        · intro a b hab; dsimp only [P] at hab
          split_ifs at hab with ha0 hb0 hb0'
          · exact Fin.ext (by omega)
          · exact ((Finset.mem_erase.mp (Q _).2).1 hab.symm).elim
          · exact ((Finset.mem_erase.mp (Q _).2).1 hab).elim
          · have h1 := congrArg Fin.val (hQ_inj (Subtype.ext hab)); dsimp at h1; exact Fin.ext (by omega)
        · by_cases hi0 : i.1 = 0
          · simp only [P, hi0, ↓reduceDIte, show ¬ (0 + 1 = 0) by omega]
            have : (⟨0 + 1 - 1, by rw [hK5_fcard]; omega⟩ : Fin (Fintype.card (K5 : Set V))) = ⟨0, by rw [hK5_fcard]; omega⟩ := Fin.ext rfl
            rw [this, hQ0]; exact hpu
          · simp only [P, hi0, ↓reduceDIte, show ¬ (i.1 + 1 = 0) by omega]
            have hstep := hQ_adj ⟨i.1 - 1, by rw [hK5_fcard]; omega⟩
            have hidx : (⟨i.1 - 1 + 1, by rw [hK5_fcard]; omega⟩ : Fin (Fintype.card (K5 : Set V))) =
                ⟨i.1 + 1 - 1, by rw [hK5_fcard]; omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hidx]; exact hstep
      · -- v ≠ p: v ∈ K5, so K5 is a 5-clique containing v and e(G) = 11!
        right
        exact ⟨he11, K5, Finset.mem_erase.mpr ⟨hvp, Finset.mem_univ _⟩, hK5_card, hK5⟩

/-- **`twelve_vertex_no_C8_refined`:** Combining `twelve_vertex_no_C8_structure` and
    `six_vertex_11_traceable_or_K5`: every 12-vertex `C_{≥ 8}`-free graph with `e ≥ 32` edges
    falls into one of two ultra-clean cases:
    - **Case 1 (`P_6 ∪_v C_7`):** a cut vertex `v` separating disjoint `A` (`|A| = 5`) and
      `B` (`|B| = 6`) with a Hamiltonian path `P : Fin 6 → V` of `insert v A` (`P 0 = v`),
      a Hamiltonian cycle `C7 : Fin 7 → V` of `insert v B` (`C7 0 = v`), and `17 ≤ e(insert v B)`;
    - **Case 2 (`K_5 ∪_w K_7`):** a 5-clique `K5` and a 7-clique `K7` intersecting in `{w}`. -/
theorem twelve_vertex_no_C8_refined {V : Type*} [Fintype V] [DecidableEq V]
    (hV12 : Fintype.card V = 12) (G : SimpleGraph V) (he : 32 ≤ G.edgeSet.ncard)
    (hno : ¬ ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f) :
    (∃ (v : V) (A B : Finset V) (P : Fin 6 → V) (C7 : Fin 7 → V),
      v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 6 ∧
      Function.Injective P ∧ P ⟨0, by omega⟩ = v ∧
      (∀ i : Fin 6, P i ∈ insert v A) ∧
      (∀ i : Fin 5, G.Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩)) ∧
      Cycles.IsSimpleCycle G 7 C7 ∧ C7 ⟨0, by omega⟩ = v ∧
      (∀ i : Fin 7, C7 i ∈ insert v B) ∧
      11 ≤ (G.induce (insert v A : Set V)).edgeSet.ncard ∧
      17 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard ∧
      G.edgeSet.ncard ≤ (G.induce (insert v A : Set V)).edgeSet.ncard +
        (G.induce (insert v B : Set V)).edgeSet.ncard) ∨
    (∃ (w : V) (K5 K7 : Finset V), w ∈ K5 ∧ w ∈ K7 ∧ K5 ∩ K7 = {w} ∧
      K5.card = 5 ∧ K7.card = 7 ∧
      (∀ x ∈ K5, ∀ y ∈ K5, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ K7, ∀ y ∈ K7, x ≠ y → G.Adj x y)) := by
  rcases twelve_vertex_no_C8_structure hV12 G he hno with
    ⟨v, A, B, hvA, hvB, hdisj, hA5, hB6, heA, heB, heSum, ⟨f7, hf7⟩⟩ | hK5K7
  · have hcard6 : Fintype.card (insert v (A : Set V) : Set V) = 6 := by
      have heq : Fintype.card (insert v (A : Set V) : Set V) = Fintype.card ((insert v A : Finset V) : Set V) :=
        Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, show Fintype.card ((insert v A : Finset V) : Set V) = (insert v A).card from Fintype.card_coe (insert v A),
          Finset.card_insert_of_notMem hvA, hA5]
    have hcard7 : Fintype.card (insert v (B : Set V) : Set V) = 7 := by
      have heq : Fintype.card (insert v (B : Set V) : Set V) = Fintype.card ((insert v B : Finset V) : Set V) :=
        Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, show Fintype.card ((insert v B : Finset V) : Set V) = (insert v B).card from Fintype.card_coe (insert v B),
          Finset.card_insert_of_notMem hvB, hB6]
    rcases six_vertex_11_traceable_or_K5 hcard6 (G.induce (insert v A : Set V)) heA ⟨v, Set.mem_insert _ _⟩ with
      ⟨P', hP'_inj, hP'0, hP'_adj⟩ | ⟨heA11, K5', hvK5', hK5'c, hK5'clq⟩
    · -- Case 1: P_6 starting at v AND rotate C_7 to start at v!
      left
      have hf7_surj : Function.Surjective f7 :=
        (Fintype.bijective_iff_injective_and_card f7).mpr ⟨hf7.2.1, by simp [hcard7]⟩ |>.2
      obtain ⟨i0, hi0⟩ := hf7_surj ⟨v, Set.mem_insert _ _⟩
      let C7 : Fin 7 → V := fun r => (f7 ⟨(i0.1 + r.1) % 7, Nat.mod_lt _ (by omega)⟩).1
      have hC7_cyc : Cycles.IsSimpleCycle G 7 C7 := by
        refine ⟨by omega, ?_, ?_⟩
        · intro a b hab
          have h1 := congrArg Fin.val (hf7.2.1 (Subtype.ext hab))
          dsimp at h1
          have hd1 : (i0.1 + a.1) % 7 = if i0.1 + a.1 < 7 then i0.1 + a.1 else i0.1 + a.1 - 7 := by
            split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
          have hd2 : (i0.1 + b.1) % 7 = if i0.1 + b.1 < 7 then i0.1 + b.1 else i0.1 + b.1 - 7 := by
            split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
          rw [hd1, hd2] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
        · intro r
          have hstep := hf7.2.2 ⟨(i0.1 + r.1) % 7, Nat.mod_lt _ (by omega)⟩
          have hnext : ((i0.1 + r.1) % 7 + 1) % 7 = (i0.1 + (r.1 + 1) % 7) % 7 := by omega
          have harg : (⟨(i0.1 + (r.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
              ⟨((i0.1 + r.1) % 7 + 1) % 7, Nat.mod_lt _ (by omega)⟩ := Fin.ext hnext.symm
          change G.Adj (f7 _).1 (f7 ⟨(i0.1 + (r.1 + 1) % 7) % 7, _⟩).1
          rw [harg]; exact hstep
      have hC7_0 : C7 ⟨0, by omega⟩ = v := by
        dsimp [C7]
        have heq : (⟨i0.1 % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i0 := Fin.ext (by dsimp; omega)
        rw [heq, hi0]
      exact ⟨v, A, B, fun i => (P' i).1, C7, hvA, hvB, hdisj, hA5, hB6,
        Subtype.val_injective.comp hP'_inj, congrArg Subtype.val hP'0,
        fun i => Finset.mem_insert.mpr ((Set.mem_insert_iff.mp (P' i).2).imp_right Finset.mem_coe.mp), hP'_adj,
        hC7_cyc, hC7_0,
        fun i => Finset.mem_insert.mpr ((Set.mem_insert_iff.mp (f7 ⟨(i0.1 + i.1) % 7, Nat.mod_lt _ (by omega)⟩).2).imp_right Finset.mem_coe.mp),
        heA, heB, heSum⟩
    · -- Case 2: e(A ∪ {v}) = 11 ⇒ e(B ∪ {v}) ≥ 21 ⇒ B ∪ {v} is K_7 ⇒ K_5 ∪_v K_7!
      right
      have heB21 : 21 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard := by omega
      have hK7_clq : ∀ x ∈ insert v B, ∀ y ∈ insert v B, x ≠ y → G.Adj x y := by
        have hclq := isClique_of_max_edges (G := G.induce (insert v B : Set V)) (by rw [hcard7]; omega)
        intro x hx y hy hxy
        exact hclq ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ (fun h => hxy (congrArg Subtype.val h))
      let K5 : Finset V := K5'.image Subtype.val
      have hvK5 : v ∈ K5 := Finset.mem_image.mpr ⟨⟨v, Set.mem_insert _ _⟩, hvK5', rfl⟩
      have hK5_card : K5.card = 5 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hK5'c]
      have hK5_clq : ∀ x ∈ K5, ∀ y ∈ K5, x ≠ y → G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hK5'clq a ha b hb (fun h => hxy (congrArg Subtype.val h))
      have hinter : K5 ∩ insert v B = {v} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, K5]
        constructor
        · rintro ⟨⟨a, _, rfl⟩, h2⟩
          rcases h2 with hxv | hxB
          · exact hxv
          · rcases Set.mem_insert_iff.mp a.2 with hav | haA
            · exact hav
            · exact (Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp haA) hxB).elim
        · intro hxv; rw [hxv]; exact ⟨⟨⟨v, Set.mem_insert _ _⟩, hvK5', rfl⟩, Or.inl rfl⟩
      exact ⟨v, K5, insert v B, hvK5, Finset.mem_insert_self _ _, hinter,
        hK5_card, by rw [Finset.card_insert_of_notMem hvB, hB6], hK5_clq, hK7_clq⟩
  · right; exact hK5K7

/-! ### Part 3: `longest_cycle_has_deg6` and universal cycle-plus-deg-6 embeddings -/

/-- Helper: if `C` is a longest cycle in `G` (no cycle of length `> c`), then no vertex `z ∉ C`
    can be adjacent to two consecutive vertices of `C`, so `z` has at most `c / 2` neighbors on `C`. -/
lemma outside_deg_le_half_longest_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : ℕ} {C : Fin c → V}
    (hC : Cycles.IsSimpleCycle G c C)
    (hmax : ∀ c' > c, ∀ f : Fin c' → V, ¬ Cycles.IsSimpleCycle G c' f)
    {z : V} (hz : ∀ i : Fin c, C i ≠ z) :
    (G.neighborFinset z ∩ Finset.univ.image C).card ≤ c / 2 := by
  have hc3 : 3 ≤ c := hC.1
  have hno_consec : ∀ i : Fin c, ¬ (G.Adj z (C i) ∧ G.Adj z (C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩)) := by
    intro i ⟨h1, h2⟩
    -- Inserting z between C[i] and C[(i+1)%c] gives a simple cycle of length c + 1!
    let f : Fin (c + 1) → V := fun r =>
      if hr : r.1 = c then z
      else C ⟨(i.1 + 1 + r.1) % c, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab; dsimp only [f] at hab
      split_ifs at hab with ha hb hb'
      · exact Fin.ext (by omega)
      · exact (hz _ hab.symm).elim
      · exact (hz _ hab).elim
      · have h1' := congrArg Fin.val (hC.2.1 hab); dsimp at h1'
        have hd1 : (i.1 + 1 + a.1) % c = if i.1 + 1 + a.1 < c then i.1 + 1 + a.1 else i.1 + 1 + a.1 - c := by
          split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
        have hd2 : (i.1 + 1 + b.1) % c = if i.1 + 1 + b.1 < c then i.1 + 1 + b.1 else i.1 + 1 + b.1 - c := by
          split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
        rw [hd1, hd2] at h1'; split_ifs at h1' <;> exact Fin.ext (by omega)
    have hf_adj : ∀ r : Fin (c + 1), G.Adj (f r) (f ⟨(r.1 + 1) % (c + 1), Nat.mod_lt _ (by omega)⟩) := by
      intro r
      by_cases hrc : r.1 = c
      · simp only [f, hrc, ↓reduceDIte, Nat.mod_self, show ¬ (0 = c) by omega]
        rw [show (⟨(i.1 + 1 + 0) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ from Fin.ext rfl]
        exact h2
      · by_cases hrm : r.1 + 1 = c
        · have hmod : (r.1 + 1) % (c + 1) = c := by rw [hrm]; exact Nat.mod_eq_of_lt (by omega)
          simp only [f, hrc, ↓reduceDIte, hmod]
          have heq : (i.1 + 1 + r.1) % c = i.1 := by
            have : i.1 + 1 + r.1 = i.1 + c := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          rw [show (⟨(i.1 + 1 + r.1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i from Fin.ext heq]
          exact h1.symm
        · have hmod : (r.1 + 1) % (c + 1) = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [f, hrc, ↓reduceDIte, hmod, hrm]
          have hstep := hC.2.2 ⟨(i.1 + 1 + r.1) % c, Nat.mod_lt _ (by omega)⟩
          have hnext : ((i.1 + 1 + r.1) % c + 1) % c = (i.1 + 1 + (r.1 + 1)) % c := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
          rw [show (⟨(i.1 + 1 + (r.1 + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨((i.1 + 1 + r.1) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
          exact hstep
    exact hmax (c + 1) (by omega) f ⟨by omega, hf_inj, hf_adj⟩
  -- Let I = {i : Fin c | G.Adj z (C i)}. Then I and I.image (· + 1 mod c) are disjoint subsets of Fin c!
  let I : Finset (Fin c) := Finset.univ.filter (fun i => G.Adj z (C i))
  have hI_eq : (G.neighborFinset z ∩ Finset.univ.image C).card = I.card := by
    refine Finset.card_bij (fun w hw => ?_) ?_ ?_ ?_
    · exact (Finset.mem_image.mp (Finset.mem_inter.mp hw).2).choose
    · intro w hw
      have hspec := (Finset.mem_image.mp (Finset.mem_inter.mp hw).2).choose_spec.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm ▸ (mem_neighborFinset G z w).mp (Finset.mem_inter.mp hw).1⟩
    · intro w1 hw1 w2 hw2 heq
      have h1 := (Finset.mem_image.mp (Finset.mem_inter.mp hw1).2).choose_spec.2
      have h2 := (Finset.mem_image.mp (Finset.mem_inter.mp hw2).2).choose_spec.2
      rw [← h1, ← h2, heq]
    · intro i hi
      refine ⟨C i, Finset.mem_inter.mpr ⟨(mem_neighborFinset G z (C i)).mpr (Finset.mem_filter.mp hi).2,
        Finset.mem_image_of_mem C (Finset.mem_univ i)⟩, ?_⟩
      exact hC.2.1 (Finset.mem_image.mp (Finset.mem_image_of_mem C (Finset.mem_univ i))).choose_spec.2
  let shift : Fin c → Fin c := fun i => ⟨(i.1 + 1) % c, Nat.mod_lt _ (by have := hC.1; omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro a b hab; have h1 := congrArg Fin.val hab; dsimp [shift] at h1
    by_cases ha : a.1 + 1 < c <;> by_cases hb : b.1 + 1 < c
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
    · have : b.1 + 1 = c := by omega
      rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at h1; omega
    · have : a.1 + 1 = c := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at h1; omega
    · exact Fin.ext (by omega)
  have hdisj : Disjoint I (I.image shift) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2
    exact hno_consec i ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj1).2⟩
  have hle := Finset.card_le_univ (I ∪ I.image shift)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift_inj, Fintype.card_fin] at hle
  omega

/-- Helper: if `C` is a longest cycle of length `8` in `G` and `z1 ~ z2` are adjacent outside `C`,
    then `deg_C(z1) + deg_C(z2) ≤ 4` (since `z1` and `z2` cannot have neighbors at distance 1 or 2
    on `C_8`). -/
lemma outside_adj_pair_deg_le_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Fin 8 → V}
    (hC : Cycles.IsSimpleCycle G 8 C)
    (hmax : ∀ c' > 8, ∀ f : Fin c' → V, ¬ Cycles.IsSimpleCycle G c' f)
    {z1 z2 : V} (hz1 : ∀ i : Fin 8, C i ≠ z1) (hz2 : ∀ i : Fin 8, C i ≠ z2) (hadj : G.Adj z1 z2) :
    (G.neighborFinset z1 ∩ Finset.univ.image C).card +
    (G.neighborFinset z2 ∩ Finset.univ.image C).card ≤ 4 := by
  have hz12 : z1 ≠ z2 := hadj.ne
  -- No pair i : Fin 8 can have z1 ~ C[i] and z2 ~ C[(i+1)%8] (gives C_10) or z2 ~ C[(i+2)%8] (gives C_9)!
  have hno_dist2 : ∀ i : Fin 8, ¬ (G.Adj z1 (C i) ∧ G.Adj z2 (C ⟨(i.1 + 2) % 8, Nat.mod_lt _ (by omega)⟩)) := by
    intro i ⟨h1, h2⟩
    -- Replace C[i+1] by z1 - z2: cycle of length 9!
    -- Order: z1, z2, C[i+2], C[i+3], C[i+4], C[i+5], C[i+6], C[i+7], C[i]
    let f : Fin 9 → V := fun r =>
      if h0 : r.1 = 0 then z1
      else if h1' : r.1 = 1 then z2
      else C ⟨(i.1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab; dsimp only [f] at hab
      split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1'
      · exact Fin.ext (by omega)
      · exact (hz12 hab).elim
      · exact (hz1 _ hab.symm).elim
      · exact (hz12 hab.symm).elim
      · exact Fin.ext (by omega)
      · exact (hz2 _ hab.symm).elim
      · exact (hz1 _ hab).elim
      · exact (hz2 _ hab).elim
      · have h1' := congrArg Fin.val (hC.2.1 hab); dsimp at h1'
        -- a.1, b.1 ∈ {2..8}, so a.1 - 2, b.1 - 2 ∈ {0..6} (7 distinct values mod 8!)
        have : (i.1 + a.1) % 8 = (i.1 + b.1) % 8 := h1'
        have ha_r : 2 ≤ a.1 ∧ a.1 ≤ 8 := by omega
        have hb_r : 2 ≤ b.1 ∧ b.1 ≤ 8 := by omega
        have hdiff : a.1 = b.1 := by omega
        exact Fin.ext hdiff
    have hf_adj : ∀ r : Fin 9, G.Adj (f r) (f ⟨(r.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩) := by
      intro r
      by_cases h0 : r.1 = 0
      · simp only [f, h0, ↓reduceDIte, show (0 + 1) % 9 = 1 by decide]; exact hadj
      · by_cases h1' : r.1 = 1
        · simp only [f, h1', ↓reduceDIte, show (1 + 1) % 9 = 2 by decide]; exact h2
        · by_cases h8 : r.1 = 8
          · simp only [f, h8, ↓reduceDIte, show (8 + 1) % 9 = 0 by decide]
            rw [show (⟨(i.1 + 8) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]
            exact h1.symm
          · have hmod : (r.1 + 1) % 9 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, h0, h1', ↓reduceDIte, hmod, show ¬ (r.1 + 1 = 0) by omega, show ¬ (r.1 + 1 = 1) by omega]
            have hstep := hC.2.2 ⟨(i.1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
            have hnext : ((i.1 + r.1) % 8 + 1) % 8 = (i.1 + (r.1 + 1)) % 8 := by omega
            rw [show (⟨(i.1 + (r.1 + 1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                ⟨((i.1 + r.1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
            exact hstep
    exact hmax 9 (by omega) f ⟨by omega, hf_inj, hf_adj⟩
  have hno_dist1 : ∀ i : Fin 8, ¬ (G.Adj z1 (C i) ∧ G.Adj z2 (C ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩)) := by
    intro i ⟨h1, h2⟩
    -- Insert z1 - z2 between C[i] and C[i+1]: cycle of length 10!
    let f : Fin 10 → V := fun r =>
      if h0 : r.1 = 0 then z1
      else if h1' : r.1 = 1 then z2
      else C ⟨(i.1 + r.1 - 1) % 8, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab; dsimp only [f] at hab
      split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1'
      · exact Fin.ext (by omega)
      · exact (hz12 hab).elim
      · exact (hz1 _ hab.symm).elim
      · exact (hz12 hab.symm).elim
      · exact Fin.ext (by omega)
      · exact (hz2 _ hab.symm).elim
      · exact (hz1 _ hab).elim
      · exact (hz2 _ hab).elim
      · have h1' := congrArg Fin.val (hC.2.1 hab); dsimp at h1'
        have : a.1 = b.1 := by omega
        exact Fin.ext this
    have hf_adj : ∀ r : Fin 10, G.Adj (f r) (f ⟨(r.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
      intro r
      by_cases h0 : r.1 = 0
      · simp only [f, h0, ↓reduceDIte, show (0 + 1) % 10 = 1 by decide]; exact hadj
      · by_cases h1' : r.1 = 1
        · simp only [f, h1', ↓reduceDIte, show (1 + 1) % 10 = 2 by decide]
          rw [show (⟨(i.1 + 2 - 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
              ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext (show (i.1 + 2 - 1) % 8 = (i.1 + 1) % 8 by omega)]
          exact h2
        · by_cases h9 : r.1 = 9
          · simp only [f, h9, ↓reduceDIte, show (9 + 1) % 10 = 0 by decide]
            rw [show (⟨(i.1 + 9 - 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]
            exact h1.symm
          · have hmod : (r.1 + 1) % 10 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, h0, h1', ↓reduceDIte, hmod, show ¬ (r.1 + 1 = 0) by omega, show ¬ (r.1 + 1 = 1) by omega]
            have hstep := hC.2.2 ⟨(i.1 + r.1 - 1) % 8, Nat.mod_lt _ (by omega)⟩
            have hnext : ((i.1 + r.1 - 1) % 8 + 1) % 8 = (i.1 + (r.1 + 1) - 1) % 8 := by omega
            rw [show (⟨(i.1 + (r.1 + 1) - 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                ⟨((i.1 + r.1 - 1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
            exact hstep
    exact hmax 10 (by omega) f ⟨by omega, hf_inj, hf_adj⟩
  let I1 : Finset (Fin 8) := Finset.univ.filter (fun i => G.Adj z1 (C i))
  let I2 : Finset (Fin 8) := Finset.univ.filter (fun i => G.Adj z2 (C i))
  have h1_eq : (G.neighborFinset z1 ∩ Finset.univ.image C).card = I1.card := by
    refine Finset.card_bij (fun w hw => (Finset.mem_image.mp (Finset.mem_inter.mp hw).2).choose) ?_ ?_ ?_
    · intro w hw
      have hspec := (Finset.mem_image.mp (Finset.mem_inter.mp hw).2).choose_spec.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm ▸ (mem_neighborFinset G z1 w).mp (Finset.mem_inter.mp hw).1⟩
    · intro w1 hw1 w2 hw2 heq
      rw [← (Finset.mem_image.mp (Finset.mem_inter.mp hw1).2).choose_spec.2,
          ← (Finset.mem_image.mp (Finset.mem_inter.mp hw2).2).choose_spec.2, heq]
    · intro i hi
      refine ⟨C i, Finset.mem_inter.mpr ⟨(mem_neighborFinset G z1 (C i)).mpr (Finset.mem_filter.mp hi).2,
        Finset.mem_image_of_mem C (Finset.mem_univ i)⟩, ?_⟩
      exact hC.2.1 (Finset.mem_image.mp (Finset.mem_image_of_mem C (Finset.mem_univ i))).choose_spec.2
  have h2_eq : (G.neighborFinset z2 ∩ Finset.univ.image C).card = I2.card := by
    refine Finset.card_bij (fun w hw => (Finset.mem_image.mp (Finset.mem_inter.mp hw).2).choose) ?_ ?_ ?_
    · intro w hw
      have hspec := (Finset.mem_image.mp (Finset.mem_inter.mp hw).2).choose_spec.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm ▸ (mem_neighborFinset G z2 w).mp (Finset.mem_inter.mp hw).1⟩
    · intro w1 hw1 w2 hw2 heq
      rw [← (Finset.mem_image.mp (Finset.mem_inter.mp hw1).2).choose_spec.2,
          ← (Finset.mem_image.mp (Finset.mem_inter.mp hw2).2).choose_spec.2, heq]
    · intro i hi
      refine ⟨C i, Finset.mem_inter.mpr ⟨(mem_neighborFinset G z2 (C i)).mpr (Finset.mem_filter.mp hi).2,
        Finset.mem_image_of_mem C (Finset.mem_univ i)⟩, ?_⟩
      exact hC.2.1 (Finset.mem_image.mp (Finset.mem_image_of_mem C (Finset.mem_univ i))).choose_spec.2
  rw [h1_eq, h2_eq]
  by_cases hI1 : I1.card = 0
  · have := outside_deg_le_half_longest_cycle hC hmax hz2; omega
  · by_cases hI2 : I2.card = 0
    · have := outside_deg_le_half_longest_cycle hC hmax hz1; omega
    · -- Both I1 and I2 are nonempty! Every i ∈ I1 forbids i+1, i+2, i-1, i-2 from I2!
      -- Pick i0 ∈ I1: then I2 ⊆ {i0, i0+3, i0+4, i0+5}, and since I2 has no consecutive elements,
      -- I2 can contain at most 2 of {i0, i0+3, i0+4, i0+5} (Wait: {i0, i0+3, i0+5} has size 3!
      -- If i0+3 ∈ I2 and i0+5 ∈ I2, then I1 can ONLY be {i0} since i0+3 forbids i0+1,i0+2,i0+4,i0+5 and i0+5 forbids i0+3,i0+4,i0+6,i0+7!
      -- So |I1| = 1 and |I2| ≤ 3 ⇒ |I1| + |I2| ≤ 4!)
      -- Even simpler: let's prove `∀ i ∈ I1, ∀ j ∈ I2, (j.1 + 8 - i.1) % 8 ∉ {1, 2, 6, 7}`!
      have hforb : ∀ i ∈ I1, ∀ j ∈ I2,
          (j.1 + 8 - i.1) % 8 = 0 ∨ (j.1 + 8 - i.1) % 8 = 3 ∨
          (j.1 + 8 - i.1) % 8 = 4 ∨ (j.1 + 8 - i.1) % 8 = 5 := by
        intro i hi j hj
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 := (Finset.mem_filter.mp hj).2
        have hrem : (j.1 + 8 - i.1) % 8 < 8 := Nat.mod_lt _ (by omega)
        by_contra hbad
        have hcases : (j.1 + 8 - i.1) % 8 = 1 ∨ (j.1 + 8 - i.1) % 8 = 2 ∨
                      (j.1 + 8 - i.1) % 8 = 6 ∨ (j.1 + 8 - i.1) % 8 = 7 := by omega
        rcases hcases with h | h | h | h
        · have hj_eq : j = ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          exact hno_dist1 i ⟨h1, hj_eq ▸ h2⟩
        · have hj_eq : j = ⟨(i.1 + 2) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          exact hno_dist2 i ⟨h1, hj_eq ▸ h2⟩
        · -- Symmetry: swap z1 and z2! (i = j + 2 mod 8)
          have hno_d2' : ¬ (G.Adj z2 (C j) ∧ G.Adj z1 (C ⟨(j.1 + 2) % 8, Nat.mod_lt _ (by omega)⟩)) := by
            intro ⟨ha', hb'⟩
            -- Same 9-cycle with z2, z1 swapped!
            let f : Fin 9 → V := fun r =>
              if h0 : r.1 = 0 then z2 else if h1' : r.1 = 1 then z1
              else C ⟨(j.1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
            have hf_inj : Function.Injective f := by
              intro a b hab; dsimp only [f] at hab
              split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1'
              · exact Fin.ext (by omega)
              · exact (hz12 hab.symm).elim
              · exact (hz2 _ hab.symm).elim
              · exact (hz12 hab).elim
              · exact Fin.ext (by omega)
              · exact (hz1 _ hab.symm).elim
              · exact (hz2 _ hab).elim
              · exact (hz1 _ hab).elim
              · have := congrArg Fin.val (hC.2.1 hab); dsimp at this; exact Fin.ext (by omega)
            have hf_adj : ∀ r : Fin 9, G.Adj (f r) (f ⟨(r.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩) := by
              intro r
              by_cases h0 : r.1 = 0
              · simp only [f, h0, ↓reduceDIte, show (0 + 1) % 9 = 1 by decide]; exact hadj.symm
              · by_cases h1' : r.1 = 1
                · simp only [f, h1', ↓reduceDIte, show (1 + 1) % 9 = 2 by decide]; exact hb'
                · by_cases h8 : r.1 = 8
                  · simp only [f, h8, ↓reduceDIte, show (8 + 1) % 9 = 0 by decide]
                    rw [show (⟨(j.1 + 8) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j from Fin.ext (by dsimp; omega)]
                    exact ha'.symm
                  · have hmod : (r.1 + 1) % 9 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
                    simp only [f, h0, h1', ↓reduceDIte, hmod, show ¬ (r.1 + 1 = 0) by omega, show ¬ (r.1 + 1 = 1) by omega]
                    have hstep := hC.2.2 ⟨(j.1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
                    have hnext : ((j.1 + r.1) % 8 + 1) % 8 = (j.1 + (r.1 + 1)) % 8 := by omega
                    rw [show (⟨(j.1 + (r.1 + 1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                        ⟨((j.1 + r.1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
                    exact hstep
            exact hmax 9 (by omega) f ⟨by omega, hf_inj, hf_adj⟩
          have hi_eq : i = ⟨(j.1 + 2) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          exact hno_d2' ⟨h2, hi_eq ▸ h1⟩
        · -- i = j + 1 mod 8: 10-cycle with z2, z1 swapped!
          have hno_d1' : ¬ (G.Adj z2 (C j) ∧ G.Adj z1 (C ⟨(j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩)) := by
            intro ⟨ha', hb'⟩
            let f : Fin 10 → V := fun r =>
              if h0 : r.1 = 0 then z2 else if h1' : r.1 = 1 then z1
              else C ⟨(j.1 + r.1 - 1) % 8, Nat.mod_lt _ (by omega)⟩
            have hf_inj : Function.Injective f := by
              intro a b hab; dsimp only [f] at hab
              split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1'
              · exact Fin.ext (by omega)
              · exact (hz12 hab.symm).elim
              · exact (hz2 _ hab.symm).elim
              · exact (hz12 hab).elim
              · exact Fin.ext (by omega)
              · exact (hz1 _ hab.symm).elim
              · exact (hz2 _ hab).elim
              · exact (hz1 _ hab).elim
              · have := congrArg Fin.val (hC.2.1 hab); dsimp at this; exact Fin.ext (by omega)
            have hf_adj : ∀ r : Fin 10, G.Adj (f r) (f ⟨(r.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩) := by
              intro r
              by_cases h0 : r.1 = 0
              · simp only [f, h0, ↓reduceDIte, show (0 + 1) % 10 = 1 by decide]; exact hadj.symm
              · by_cases h1' : r.1 = 1
                · simp only [f, h1', ↓reduceDIte, show (1 + 1) % 10 = 2 by decide]
                  rw [show (⟨(j.1 + 2 - 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                      ⟨(j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext (show (j.1 + 2 - 1) % 8 = (j.1 + 1) % 8 by omega)]
                  exact hb'
                · by_cases h9 : r.1 = 9
                  · simp only [f, h9, ↓reduceDIte, show (9 + 1) % 10 = 0 by decide]
                    rw [show (⟨(j.1 + 9 - 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j from Fin.ext (by dsimp; omega)]
                    exact ha'.symm
                  · have hmod : (r.1 + 1) % 10 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
                    simp only [f, h0, h1', ↓reduceDIte, hmod, show ¬ (r.1 + 1 = 0) by omega, show ¬ (r.1 + 1 = 1) by omega]
                    have hstep := hC.2.2 ⟨(j.1 + r.1 - 1) % 8, Nat.mod_lt _ (by omega)⟩
                    have hnext : ((j.1 + r.1 - 1) % 8 + 1) % 8 = (j.1 + (r.1 + 1) - 1) % 8 := by omega
                    rw [show (⟨(j.1 + (r.1 + 1) - 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                        ⟨((j.1 + r.1 - 1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
                    exact hstep
            exact hmax 10 (by omega) f ⟨by omega, hf_inj, hf_adj⟩
          have hi_eq : i = ⟨(j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          exact hno_d1' ⟨h2, hi_eq ▸ h1⟩
      have hno_c2 : ∀ j : Fin 8, ¬ (j ∈ I2 ∧ (⟨(j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ I2) := by
        intro j ⟨hj1, hj2⟩
        let f : Fin 9 → V := fun r =>
          if hr : r.1 = 8 then z2 else C ⟨(j.1 + 1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
        have hf_inj : Function.Injective f := by
          intro a b hab; dsimp only [f] at hab
          split_ifs at hab with ha hb hb'
          · exact Fin.ext (by omega)
          · exact (hz2 _ hab.symm).elim
          · exact (hz2 _ hab).elim
          · have := congrArg Fin.val (hC.2.1 hab); dsimp at this; exact Fin.ext (by omega)
        have hf_adj : ∀ r : Fin 9, G.Adj (f r) (f ⟨(r.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩) := by
          intro r
          by_cases h8 : r.1 = 8
          · simp only [f, h8, ↓reduceDIte, show (8 + 1) % 9 = 0 by decide]
            rw [show (⟨(j.1 + 1 + 0) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                ⟨(j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext rfl]
            exact (Finset.mem_filter.mp hj2).2
          · by_cases h7 : r.1 = 7
            · simp only [f, h7, ↓reduceDIte, show (7 + 1) % 9 = 8 by decide]
              rw [show (⟨(j.1 + 1 + 7) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j from Fin.ext (by dsimp; omega)]
              exact (Finset.mem_filter.mp hj1).2.symm
            · have hmod : (r.1 + 1) % 9 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [f, h8, ↓reduceDIte, hmod, show ¬ (r.1 + 1 = 8) by omega]
              have hstep := hC.2.2 ⟨(j.1 + 1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
              have hnext : ((j.1 + 1 + r.1) % 8 + 1) % 8 = (j.1 + 1 + (r.1 + 1)) % 8 := by omega
              rw [show (⟨(j.1 + 1 + (r.1 + 1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                  ⟨((j.1 + 1 + r.1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
              exact hstep
        exact hmax 9 (by omega) f ⟨by omega, hf_inj, hf_adj⟩
      have hno_c1 : ∀ i : Fin 8, ¬ (i ∈ I1 ∧ (⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ I1) := by
        intro i ⟨hi1, hi2⟩
        let f : Fin 9 → V := fun r =>
          if hr : r.1 = 8 then z1 else C ⟨(i.1 + 1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
        have hf_inj : Function.Injective f := by
          intro a b hab; dsimp only [f] at hab
          split_ifs at hab with ha hb hb'
          · exact Fin.ext (by omega)
          · exact (hz1 _ hab.symm).elim
          · exact (hz1 _ hab).elim
          · have := congrArg Fin.val (hC.2.1 hab); dsimp at this; exact Fin.ext (by omega)
        have hf_adj : ∀ r : Fin 9, G.Adj (f r) (f ⟨(r.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩) := by
          intro r
          by_cases h8 : r.1 = 8
          · simp only [f, h8, ↓reduceDIte, show (8 + 1) % 9 = 0 by decide]
            rw [show (⟨(i.1 + 1 + 0) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext rfl]
            exact (Finset.mem_filter.mp hi2).2
          · by_cases h7 : r.1 = 7
            · simp only [f, h7, ↓reduceDIte, show (7 + 1) % 9 = 8 by decide]
              rw [show (⟨(i.1 + 1 + 7) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]
              exact (Finset.mem_filter.mp hi1).2.symm
            · have hmod : (r.1 + 1) % 9 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [f, h8, ↓reduceDIte, hmod, show ¬ (r.1 + 1 = 8) by omega]
              have hstep := hC.2.2 ⟨(i.1 + 1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
              have hnext : ((i.1 + 1 + r.1) % 8 + 1) % 8 = (i.1 + 1 + (r.1 + 1)) % 8 := by omega
              rw [show (⟨(i.1 + 1 + (r.1 + 1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                  ⟨((i.1 + 1 + r.1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
              exact hstep
        exact hmax 9 (by omega) f ⟨by omega, hf_inj, hf_adj⟩
      -- Pure Fin 8 combinatorics!
      have hfin8 : ∀ (A B : Finset (Fin 8)), A.Nonempty → B.Nonempty →
          (∀ i : Fin 8, ¬ (i ∈ A ∧ ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ ∈ A)) →
          (∀ j : Fin 8, ¬ (j ∈ B ∧ ⟨(j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ ∈ B)) →
          (∀ i ∈ A, ∀ j ∈ B, (j.1 + 8 - i.1) % 8 = 0 ∨ (j.1 + 8 - i.1) % 8 = 3 ∨
            (j.1 + 8 - i.1) % 8 = 4 ∨ (j.1 + 8 - i.1) % 8 = 5) →
          A.card + B.card ≤ 4 := by
        intro A B hAne hBne hAc hBc hAB
        -- If |A| = 1, pick a ∈ A; B ⊆ {a, a+3, a+4, a+5}, and {a+3, a+4} cannot both be in B → |B| ≤ 3!
        -- If |B| = 1, symmetrically |A| ≤ 3!
        -- If |A| ≥ 2 and |B| ≥ 2: pick a1 ≠ a2 in A; then B ⊆ allowed(a1) ∩ allowed(a2), which has size ≤ 2!
        -- Symmetrically |A| ≤ 2, so |A| + |B| ≤ 4!
        let allow (a : Fin 8) : Finset (Fin 8) :=
          Finset.univ.filter (fun j => (j.1 + 8 - a.1) % 8 = 0 ∨ (j.1 + 8 - a.1) % 8 = 3 ∨
            (j.1 + 8 - a.1) % 8 = 4 ∨ (j.1 + 8 - a.1) % 8 = 5)
        have hB_sub : ∀ a ∈ A, B ⊆ allow a := fun a ha j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB a ha j hj⟩
        have hA_sub : ∀ b ∈ B, A ⊆ allow b := fun b hb i hi => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := hAB i hi b hb; omega
        by_cases hA1 : A.card = 1
        · obtain ⟨a, ha⟩ := hAne
          have hcard_al : (allow a).card = 4 := by fin_cases a <;> decide
          have hnot_sub : ¬ (allow a ⊆ B) := by
            intro hsub
            have h3 : (⟨(a.1 + 3) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ allow a := by
              simp only [allow, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have h4 : (⟨(a.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ allow a := by
              simp only [allow, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hnext : (⟨((a.1 + 3) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                ⟨(a.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
            exact hBc ⟨(a.1 + 3) % 8, Nat.mod_lt _ (by omega)⟩ ⟨hsub h3, hnext ▸ hsub h4⟩
          have hlt : B.card < (allow a).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub a ha, fun h => hnot_sub (h ▸ Finset.Subset.rfl)⟩)
          omega
        · by_cases hB1 : B.card = 1
          · obtain ⟨b, hb⟩ := hBne
            have hcard_al : (allow b).card = 4 := by fin_cases b <;> decide
            have hnot_sub : ¬ (allow b ⊆ A) := by
              intro hsub
              have h3 : (⟨(b.1 + 3) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ allow b := by
                simp only [allow, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have h4 : (⟨(b.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ allow b := by
                simp only [allow, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hnext : (⟨((b.1 + 3) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                  ⟨(b.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
              exact hAc ⟨(b.1 + 3) % 8, Nat.mod_lt _ (by omega)⟩ ⟨hsub h3, hnext ▸ hsub h4⟩
            have hlt : A.card < (allow b).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub b hb, fun h => hnot_sub (h ▸ Finset.Subset.rfl)⟩)
            omega
          · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
            have hB2 : 2 ≤ B.card := by have := Finset.card_pos.mpr hBne; omega
            obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
            obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
            have hinter_le2 : ∀ x y : Fin 8, x ≠ y → (allow x ∩ allow y).card ≤ 2 := by
              intro x y hxy; fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
            have hBle2 : B.card ≤ 2 := (Finset.card_le_card (Finset.subset_inter (hB_sub a1 ha1) (hB_sub a2 ha2))).trans (hinter_le2 a1 a2 ha12)
            have hAle2 : A.card ≤ 2 := (Finset.card_le_card (Finset.subset_inter (hA_sub b1 hb1) (hA_sub b2 hb2))).trans (hinter_le2 b1 b2 hb12)
            omega
      exact hfin8 I1 I2 (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hno_c1 hno_c2 hforb

/-- **`longest_cycle_has_deg6`:** If `C` is a longest cycle of length `c ≥ 8` in a 12-vertex graph
    `G` with `e ≥ 32` edges, then some vertex on `C` has degree `≥ 6` in `G`. -/
theorem longest_cycle_has_deg6 {V : Type*} [Fintype V] [DecidableEq V]
    (hV12 : Fintype.card V = 12) (G : SimpleGraph V) (he : 32 ≤ G.edgeSet.ncard)
    {c : ℕ} (hc8 : 8 ≤ c) {C : Fin c → V} (hC : Cycles.IsSimpleCycle G c C)
    (hmax : ∀ c' > c, ∀ f : Fin c' → V, ¬ Cycles.IsSimpleCycle G c' f) :
    ∃ i : Fin c, 6 ≤ G.degree (C i) := by
  by_contra hall; push Not at hall
  -- Let S = image C (size c), R = univ \ S (size 12 - c).
  let S : Finset V := Finset.univ.image C
  let R : Finset V := Finset.univ \ S
  have hS_card : S.card = c := by rw [Finset.card_image_of_injective _ hC.2.1, Finset.card_fin]
  have hR_card : R.card = 12 - c := by
    have h1 : R.card + S.card = (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, hV12, hS_card] at h1; omega
  have hc_le12 : c ≤ 12 := by
    have := Finset.card_le_univ S; rw [hS_card, hV12] at this; exact this
  -- Sum of degrees in G is 2 * e ≥ 64, and equals ∑_{v ∈ S} d(v) + ∑_{z ∈ R} d(z)!
  have hsum_deg : ∑ v ∈ S, G.degree v + ∑ z ∈ R, G.degree z = 2 * G.edgeSet.ncard := by
    have hdisj : Disjoint S R := Finset.disjoint_sdiff
    have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [← Finset.sum_union hdisj, hunion, ← inducedDoubleEdges_univ G]
    unfold inducedDoubleEdges
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.inter_univ, card_neighborFinset_eq_degree]
  have hS_sum : ∑ v ∈ S, G.degree v ≤ 5 * c := by
    calc ∑ v ∈ S, G.degree v
        ≤ ∑ _v ∈ S, 5 := Finset.sum_le_sum (fun v hv => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; have := hall i; omega)
      _ = 5 * c := by rw [Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
  -- For each z ∈ R, d(z) = d_S(z) + d_R(z), where d_S(z) ≤ c / 2!
  have hR_split : ∑ z ∈ R, G.degree z =
      ∑ z ∈ R, (G.neighborFinset z ∩ S).card + inducedDoubleEdges G R := by
    unfold inducedDoubleEdges
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset z ∩ S) (G.neighborFinset z ∩ R) :=
      Finset.disjoint_left.mpr (fun w h1 h2 =>
        Finset.disjoint_left.mp Finset.disjoint_sdiff (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2)
    have hunion : (G.neighborFinset z ∩ S) ∪ (G.neighborFinset z ∩ R) = G.neighborFinset z := by
      rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.inter_univ]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hz_notS : ∀ z ∈ R, ∀ i : Fin c, C i ≠ z := fun z hz i h =>
    (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ i))
  have hR_cross_ub : ∑ z ∈ R, (G.neighborFinset z ∩ S).card ≤ R.card * (c / 2) := by
    calc ∑ z ∈ R, (G.neighborFinset z ∩ S).card
        ≤ ∑ _z ∈ R, (c / 2) := Finset.sum_le_sum (fun z hz => outside_deg_le_half_longest_cycle hC hmax (hz_notS z hz))
      _ = R.card * (c / 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hR_int_ub := inducedDoubleEdges_le_clique G R
  -- For c ∈ {9, 10, 11, 12}: 5*c + (12-c)*(c/2) + (12-c)*(11-c) < 64!
  by_cases hc9 : 9 ≤ c
  · have : c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> (rw [hR_card] at hR_cross_ub hR_int_ub; omega)
  · -- c = 8: R has 4 vertices. If inducedDoubleEdges G R = 0, then 5*8 + 4*4 + 0 = 56 < 64!
    -- If there is an edge z1 ~ z2 in R, by outside_adj_pair_deg_le_4, d_S(z1) + d_S(z2) ≤ 4!
    -- Even simpler: if e(R) ≥ 1, then d_S(z1) + d_S(z2) ≤ 4, and the other 2 vertices of R have d_S ≤ 4 each,
    -- so ∑_{z ∈ R} d_S(z) ≤ 4 + 4 + 4 = 12, and inducedDoubleEdges G R ≤ 12, giving 5*8 + 12 + 12 = 64...
    -- Wait: 40 + 12 + 12 = 64! When can inducedDoubleEdges G R = 12 (R = K_4)?
    -- If R = K_4 (or even has 2 disjoint edges z1~z2, z3~z4!), then ∑_{z ∈ R} d_S(z) ≤ 4 + 4 = 8,
    -- so 40 + 8 + 12 = 60 < 64!!
    -- And if R has NO 2 disjoint edges (so R is a star or triangle + isolated vertex, e(R) ≤ 3):
    -- inducedDoubleEdges G R ≤ 6, so 40 + 12 + 6 = 58 < 64!!
    have hc8_eq : c = 8 := by omega
    subst hc8_eq
    by_cases hR0 : inducedDoubleEdges G R = 0
    · rw [hR_card] at hR_cross_ub; omega
    · -- R has at least one edge z1 ~ z2!
      have hex_edge : ∃ z1 ∈ R, ∃ z2 ∈ R, G.Adj z1 z2 := by
        by_contra hno_e; push Not at hno_e
        apply hR0; unfold inducedDoubleEdges
        refine Finset.sum_eq_zero (fun z hz => ?_)
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hno_e z hz w (Finset.mem_inter.mp hw).2 ((mem_neighborFinset G z w).mp (Finset.mem_inter.mp hw).1)
      obtain ⟨z1, hz1R, z2, hz2R, hz12⟩ := hex_edge
      have hne12 : z1 ≠ z2 := hz12.ne
      let R' : Finset V := (R.erase z1).erase z2
      have hR'_card : R'.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, hz2R⟩),
            Finset.card_erase_of_mem hz1R, hR_card]
      obtain ⟨z3, z4, hz34, hR'_eq⟩ := Finset.card_eq_two.mp hR'_card
      have hz3R' : z3 ∈ R' := by rw [hR'_eq]; simp
      have hz4R' : z4 ∈ R' := by rw [hR'_eq]; simp
      have hz3R : z3 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz3R')
      have hz4R : z4 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz4R')
      have hR_eq : R = {z1, z2, z3, z4} := by
        ext x; constructor
        · intro hx
          by_cases hx1 : x = z1
          · simp [hx1]
          · by_cases hx2 : x = z2
            · simp [hx2]
            · have : x ∈ R' := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
              rw [hR'_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl <;> simp
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have h13 : z1 ≠ z3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz3R')).1.symm
      have h14 : z1 ≠ z4 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz4R')).1.symm
      have h23 : z2 ≠ z3 := (Finset.mem_erase.mp hz3R').1.symm
      have h24 : z2 ≠ z4 := (Finset.mem_erase.mp hz4R').1.symm
      have hcross_sum : ∑ z ∈ R, (G.neighborFinset z ∩ S).card =
          (G.neighborFinset z1 ∩ S).card + (G.neighborFinset z2 ∩ S).card +
          (G.neighborFinset z3 ∩ S).card + (G.neighborFinset z4 ∩ S).card := by
        rw [hR_eq, Finset.sum_insert (by simp [hne12, h13, h14]),
            Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair hz34]; omega
      have h12_le4 : (G.neighborFinset z1 ∩ S).card + (G.neighborFinset z2 ∩ S).card ≤ 4 :=
        outside_adj_pair_deg_le_4 hC hmax (hz_notS z1 hz1R) (hz_notS z2 hz2R) hz12
      by_cases hadj34 : G.Adj z3 z4
      · -- Two disjoint edges in R ⇒ ∑ d_S ≤ 4 + 4 = 8 ⇒ 40 + 8 + 12 = 60 < 64!
        have h34_le4 : (G.neighborFinset z3 ∩ S).card + (G.neighborFinset z4 ∩ S).card ≤ 4 :=
          outside_adj_pair_deg_le_4 hC hmax (hz_notS z3 hz3R) (hz_notS z4 hz4R) hadj34
        rw [hR_card] at hR_int_ub; omega
      · -- ¬ G.Adj z3 z4 ⇒ inducedDoubleEdges G R ≤ 10 (at least 1 missing edge in R!)
        -- Wait: 40 + 12 + 10 = 62 < 64!! WE DON'T EVEN NEED MORE!
        have hR_le10 : inducedDoubleEdges G R ≤ 10 := by
          have h1 := inducedDoubleEdges_erase G R hz3R
          have h2 := inducedDoubleEdges_erase G (R.erase z3) (Finset.mem_erase.mpr ⟨hz34.symm, hz4R⟩)
          have hrem_card : ((R.erase z3).erase z4).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz34.symm, hz4R⟩),
                Finset.card_erase_of_mem hz3R, hR_card]
          have hrem_ub := inducedDoubleEdges_le_clique G ((R.erase z3).erase z4)
          rw [hrem_card] at hrem_ub
          have hd3 : (G.neighborFinset z3 ∩ R).card ≤ 2 := by
            have hsub : G.neighborFinset z3 ∩ R ⊆ (R.erase z3).erase z4 := fun w hw => by
              have hwa := (mem_neighborFinset G z3 w).mp (Finset.mem_inter.mp hw).1
              exact Finset.mem_erase.mpr ⟨fun hw4 => hadj34 (hw4 ▸ hwa),
                Finset.mem_erase.mpr ⟨hwa.ne', (Finset.mem_inter.mp hw).2⟩⟩
            exact (Finset.card_le_card hsub).trans (by rw [hrem_card])
          have hd4 : (G.neighborFinset z4 ∩ R.erase z3).card ≤ 2 := by
            have hsub : G.neighborFinset z4 ∩ R.erase z3 ⊆ (R.erase z3).erase z4 := fun w hw => by
              have hwa := (mem_neighborFinset G z4 w).mp (Finset.mem_inter.mp hw).1
              exact Finset.mem_erase.mpr ⟨hwa.ne', (Finset.mem_inter.mp hw).2⟩
            exact (Finset.card_le_card hsub).trans (by rw [hrem_card])
          omega
        have h3_le4 : (G.neighborFinset z3 ∩ S).card ≤ 4 := outside_deg_le_half_longest_cycle hC hmax (hz_notS z3 hz3R)
        have h4_le4 : (G.neighborFinset z4 ∩ S).card ≤ 4 := outside_deg_le_half_longest_cycle hC hmax (hz_notS z4 hz4R)
        omega

end Erdos580.Order25Trees
