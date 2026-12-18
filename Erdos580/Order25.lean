import Erdos580.Order23
import Erdos580.Order25Embed

/-!
# Unconditional Pure-Kernel Erdős Problem #580 for `n ≤ 25`

This file combines:
- `Order23.erdos_580_le_23` (`n ≤ 23`)
- `Order25Spiders.erdos_580_k12_le_11` (`n ∈ {24, 25}`, `m ≤ 11`)
- `Infinite.erdos_580_at_most_six_internal` (`K.card ≤ 6`)
- `Infinite.erdos_580_bipartite_leaf_bound` (`m = 12, K.card = 7`)
- `Order25Spiders.embed_caterpillar_f8_of_eL32` (`m = 12, K.card = 8, r₀ = 2`)
- `Order25Class.classify_order8_tree` + `Order25Class.eL_lower_of_order8_tag` +
  `Order25Embed.embed_order8_tag` (`m = 12, K.card = 8, 3 ≤ r₀ ≤ 4`)
- `Order25Spiders.erdos_580_m12_f9_spiders` (`m = 12, K.card = 9`)
- `Paths.erdos_580_all_paths` (`K.card ≥ 10`, paths)

to prove **Erdős Problem #580 (Loebl–Komlós–Sós Conjecture) unconditionally for all `n ≤ 25`
and all 987 tree types of order `m ≤ 12`**, 100% in the Lean 4 kernel with 0 `sorry`,
0 `native_decide`, 0 SAT/LRAT, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

open SimpleGraph
open scoped Classical BigOperators

namespace Erdos580.Order25

open Erdos580.Order25Spiders
open Erdos580.Order25Class
open Erdos580.Order25Embed

set_option maxHeartbeats 1000000 in
/-- Helper: if `T` is a 12-vertex tree with `K.card = 8` (`4` leaves), then `T.IsContained G`
    for every `n`-vertex graph `G` with `n / 2 = 12` and `numHighDegree G ≥ n / 2`. -/
private theorem erdos_580_m12_f8 {n m : ℕ}
    (hk12 : n / 2 = 12) (hm12 : m = 12)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hK8 : (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card = 8) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, _hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree_fn⟩ := Infinite.tree_internal_core_props (by omega) T hT
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hK_tree : (T.induce (K : Set (Fin m))).IsTree := hK_tree_fn hK_ne
  set T₀ := T.induce (K : Set (Fin m))
  have hcardK : Fintype.card (K : Set (Fin m)) = 8 := by simp [hK8]
  have hcardL : Fintype.card (L : Set (Fin (2 * (n / 2)))) = 12 := by simp [hL_card, hk12]
  -- Count leaves `r₀` of `T₀`; every leaf of `T₀` has a distinct leaf child of `T` in `univ \ K` (size 4), so `r₀ ≤ 4`:
  set leaves0 : Finset (K : Set (Fin m)) := Finset.univ.filter (fun v => T₀.degree v = 1)
  have hr0_le4 : leaves0.card ≤ 4 := by
    have hchild : ∀ v ∈ leaves0, ∃ w : Fin m, w ∉ K ∧ T.Adj v.1 w ∧ parent w = v.1 := by
      intro v hv
      have hv_deg1 : T₀.degree v = 1 := (Finset.mem_filter.mp hv).2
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
    let f : ↥(K : Set (Fin m)) → Fin m := fun v => if hv : v ∈ leaves0 then (hchild v hv).choose else v.1
    have hsub : leaves0.image f ⊆ Finset.univ \ K := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [f]; rw [dif_pos hv]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hchild v hv).choose_spec.1⟩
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
    rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ K),
        Finset.card_univ, Fintype.card_fin, hK8] at hle
    omega
  by_cases hr0_le2 : leaves0.card ≤ 2
  · -- **Caterpillar (`r₀ ≤ 2`):** `T₀ ≃ P₈`!
    let eq8 : (K : Set (Fin m)) ≃ Fin 8 := Fintype.equivFinOfCardEq hcardK
    let T8 : SimpleGraph (Fin 8) := T₀.comap eq8.symm
    let hT8_iso : T₀ ≃g T8 :=
      { toEquiv := eq8
        map_rel_iff' := by
          intro a b; change T₀.Adj (eq8.symm (eq8 a)) (eq8.symm (eq8 b)) ↔ T₀.Adj a b
          simp

      }
    have hT8_tree : T8.IsTree :=
      ⟨hT8_iso.connected_iff.mp hK_tree.1, fun {u} c hc =>
        hK_tree.2 (c.map hT8_iso.symm.toHom) (hc.map hT8_iso.symm.injective)⟩
    have hdeg8 : ∀ v : (K : Set (Fin m)), T8.degree (eq8 v) = T₀.degree v := fun v =>
      hT8_iso.degree_eq v
    have hT8_leaves : (Finset.univ.filter (fun u : Fin 8 => T8.degree u ≤ 1)).card ≤ 2 := by
      have hcard_eq : (Finset.univ.filter (fun u : Fin 8 => T8.degree u ≤ 1)).card = leaves0.card := by
        refine Finset.card_bij (fun u _ => eq8.symm u) ?_ ?_ ?_
        · intro u hu
          have hdu : T8.degree u ≤ 1 := (Finset.mem_filter.mp hu).2
          have hdv : T₀.degree (eq8.symm u) ≤ 1 := by
            rw [← hdeg8, eq8.apply_symm_apply]; exact hdu
          have hpos : 0 < T₀.degree (eq8.symm u) := by
            have hne : ∃ w : (K : Set (Fin m)), eq8.symm u ≠ w := by
              have : Nontrivial ↥(K : Set (Fin m)) := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card (K : Set (Fin m)) from by omega)
              obtain ⟨w, hw⟩ := exists_ne (eq8.symm u); exact ⟨w, hw.symm⟩
            obtain ⟨w, hw⟩ := hne; obtain ⟨p⟩ := hK_tree.1 (eq8.symm u) w
            cases p with
            | nil => exact absurd rfl hw
            | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T₀ _ _).mpr hadj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro u1 _ u2 _ h; exact eq8.symm.injective h
        · intro v hv
          refine ⟨eq8 v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eq8.symm_apply_apply v⟩
          rw [hdeg8 v, (Finset.mem_filter.mp hv).2]
      omega
    obtain ⟨p, hp_inj, hp_adj⟩ := Infinite.tree_two_leaves_is_path (by omega) T8 hT8_tree hT8_leaves
    let q : Fin 8 → (K : Set (Fin m)) := fun i => eq8.symm (p i)
    have hq_inj : Function.Injective q := eq8.symm.injective.comp hp_inj
    have hq_adj : ∀ i : Fin 7, T₀.Adj (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩) := fun i => by
      have h := hp_adj i
      exact hT8_iso.symm.map_rel_iff.mpr h
    -- Show `32 ≤ e(H[L])` via `Bipartite.normalized_bipartite_peeling_lower`:
    obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
    set Lset : Finset (Fin m) := Finset.univ \ K
    have hLset4 : Lset.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin, hK8, hm12]
    let cntF := Lset.filter (fun w => side0 w = false)
    let side : Fin m → Bool := if 2 ≤ cntF.card then side0 else fun x => !(side0 x)
    have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
      dsimp only [side]; split_ifs
      · exact hbip0 u v huv
      · exact fun h => hbip0 u v huv (by simpa using congrArg Bool.not h)
    let R_B : Finset (Fin m) := Lset.filter (fun w => side w = false)
    have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => (Finset.mem_filter.mp hw).2
    have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
      have hwK : w ∉ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
      have hle1 : T.degree w ≤ 1 := by
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwK; omega
      have hpos : 0 < T.degree w := by
        have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
        obtain ⟨u, hu⟩ := exists_ne w; obtain ⟨p'⟩ := hT.1 w u
        cases p' with
        | nil => exact absurd rfl hu.symm
        | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T w _).mpr hadj⟩
      omega
    have hRB_ge2 : 2 ≤ R_B.card := by
      dsimp only [R_B, side]; split_ifs with h
      · exact h
      · have hpart : cntF.card + (Lset.filter (fun w => (!side0 w) = false)).card = Lset.card := by
          have hd : Disjoint cntF (Lset.filter (fun w => (!side0 w) = false)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have he := (Finset.mem_filter.mp h1).2
            have hn := (Finset.mem_filter.mp h2).2
            simp [he] at hn
          have hu : cntF ∪ Lset.filter (fun w => (!side0 w) = false) = Lset := by
            ext x; simp only [cntF, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx; cases side0 x <;> simp [hx]
          rw [← Finset.card_union_of_disjoint hd, hu]
        change 2 ≤ (Lset.filter (fun w => (!side0 w) = false)).card; omega
    -- Since `q` is a 8-vertex path covering `K`, `side` alternates along `q`, so `|K ∩ true| = 4` and `|K ∩ false| = 4`!
    have hq_alt : ∀ i : Fin 7, side (q ⟨i.1, by omega⟩).1 ≠ side (q ⟨i.1 + 1, by omega⟩).1 := fun i =>
      hbip _ _ (hq_adj i)
    have hq_bij : Function.Bijective q :=
      (Fintype.bijective_iff_injective_and_card q).mpr ⟨hq_inj, by rw [Fintype.card_fin, hcardK]⟩
    have hK_bal : ∀ b : Bool, (K.filter (fun u => side u = b)).card = 4 := by
      -- Along `q 0..7`, `side (q i) = side (q 0)` iff `i` is even!
      have hpar : ∀ i : Fin 8, side (q i).1 = if i.1 % 2 = 0 then side (q 0).1 else !(side (q 0).1) := by
        intro ⟨i, hi⟩
        induction i with
        | zero => simp
        | succ n ih =>
          have hstep := hq_alt ⟨n, by omega⟩
          have hprev := ih (by omega)
          dsimp at hstep hprev ⊢
          rw [hprev] at hstep
          rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod <;>
            cases h0 : side (q 0).1 <;>
            simp [Nat.add_mod, hmod, h0] at hstep ⊢ <;> exact hstep
      have hcard_b : ∀ b : Bool, (K.filter (fun u => side u = b)).card =
          (Finset.univ.filter (fun i : Fin 8 => (if i.1 % 2 = 0 then side (q 0).1 else !(side (q 0).1)) = b)).card := by
        intro b
        refine Finset.card_bij (fun u hu => (Equiv.ofBijective q hq_bij).symm ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
        · intro u hu
          have huK := (Finset.mem_filter.mp hu).1
          have hus := (Finset.mem_filter.mp hu).2
          have hqeq : q ((Equiv.ofBijective q hq_bij).symm ⟨u, huK⟩) = ⟨u, huK⟩ :=
            (Equiv.ofBijective q hq_bij).apply_symm_apply ⟨u, huK⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hpar, hqeq]; exact hus
        · intro u1 hu1 u2 hu2 h
          have := congrArg (fun i => (q i).1) h
          simp only [show ∀ x : (K : Set (Fin m)), q ((Equiv.ofBijective q hq_bij).symm x) = x from
            (Equiv.ofBijective q hq_bij).apply_symm_apply] at this
          exact this
        · intro i hi
          refine ⟨(q i).1, Finset.mem_filter.mpr ⟨(q i).2, by rw [hpar]; exact (Finset.mem_filter.mp hi).2⟩, ?_⟩
          exact (Equiv.ofBijective q hq_bij).symm_apply_apply i
      intro b; rw [hcard_b b]
      cases side (q 0).1 <;> cases b <;> decide
    have hQ_eq4 : ((Finset.univ.filter (fun u : Fin m => side u = false)) \ R_B).card = 4 := by
      have heq : (Finset.univ.filter (fun u : Fin m => side u = false)) \ R_B = K.filter (fun u => side u = false) := by
        ext x; simp only [R_B, Lset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxK : x ∈ K <;> simp [hxK]
      rw [heq]; exact hK_bal false
    have hP_eq : (Finset.univ.filter (fun u : Fin m => side u = true)).card = 8 - R_B.card := by
      have htot : (Finset.univ.filter (fun u : Fin m => side u = true)).card +
          (Finset.univ.filter (fun u : Fin m => side u = false)).card = 12 := by
        have hd : Disjoint (Finset.univ.filter (fun u : Fin m => side u = true))
            (Finset.univ.filter (fun u : Fin m => side u = false)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (by decide : true ≠ false) ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hu : Finset.univ.filter (fun u : Fin m => side u = true) ∪
            Finset.univ.filter (fun u : Fin m => side u = false) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases side x <;> simp
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin, hm12]
      have hsub : R_B ⊆ Finset.univ.filter (fun u : Fin m => side u = false) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRB_side w hw⟩
      have hsd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have hRB_le4 : R_B.card ≤ 4 := by
      exact (Finset.card_le_card (Finset.filter_subset _ Lset)).trans hLset4.le
    have hpeel := Bipartite.normalized_bipartite_peeling_lower (by omega : m ≤ n / 2) H L hL_card hL_deg
      T hT hnotH side hbip R_B hRB_side hRB_leaf (by omega) (by omega)
    dsimp only at hpeel
    have heL32 : 32 ≤ (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
      rw [hQ_eq4, hP_eq] at hpeel
      conv_lhs at hpeel =>
        lhs
        rw [hk12]
        rhs
        lhs
        lhs
        rw [hm12]
      omega
    exact hnotH (embed_caterpillar_f8_of_eL32 hk12 hm_le_k H L hL_card hL_deg heL32 T K hK8 hK_tree
      parent hpar_in hleaves q hq_inj hq_adj)
  · -- **Non-path 8-vertex core (`3 ≤ r₀ ≤ 4`):** classify into one of the 12 `Order8Tag`s!
    obtain ⟨tag, ⟨e⟩⟩ := classify_order8_tree hcardK T₀ hK_tree (by change 3 ≤ leaves0.card; omega) hr0_le4
    have he_lb : tag.minEdges ≤ (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard :=
      eL_lower_of_order8_tag hk12 hm12 H L hL_card hL_deg T hT hnotH K rfl hK8 parent hpar_in hleaves tag e
    have htree : tag.graph.IsTree :=
      ⟨e.connected_iff.mpr hK_tree.1, fun {u} c hc =>
        hK_tree.2 (c.map e.toHom) (hc.map e.injective)⟩
    obtain ⟨φ⟩ := embed_order8_tag hcardL (H.induce (L : Set (Fin (2 * (n / 2))))) tag htree he_lb
    exact hnotH (embed_T_of_core_in_L hm_le_k (by omega) H L hL_deg T K parent hpar_in hleaves
      ⟨⟨⟨φ ∘ e.symm, fun huv => φ.toHom.map_adj (e.symm.map_rel_iff.mpr huv)⟩,
        φ.injective.comp e.symm.injective⟩⟩)

/-- **Teorema principal (`erdos_580_le_25`, 100 % kernel, 0 SAT, 0 `native_decide`):**
    **Erdős Problem #580 (conjetura de Loebl–Komlós–Sós) es verdadera incondicionalmente para todo
    `n ≤ 25` y todo árbol `T` de orden `m ≤ n / 2`** (todos los 987 tipos de árboles hasta 12 vértices,
    sin usar SAT ni `native_decide`),
    verificada únicamente por el kernel de Lean usando exclusivamente los 3 axiomas estándar
    `[propext, Classical.choice, Quot.sound]`. -/
theorem erdos_580_le_25 :
    ∀ (n : ℕ), n ≤ 25 →
    ∀ (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  by_cases hn23 : n ≤ 23
  · exact Order23.erdos_580_le_23 n hn23 G hG m hm T hT
  -- Now `n ∈ {24, 25}`, so `n / 2 = 12` and `m ≤ 12`:
  have hk12 : n / 2 = 12 := by omega
  have hm12_le : m ≤ 12 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  by_cases hm11 : m ≤ 11
  · exact erdos_580_k12_le_11 hk12 hm11 G hG hm T hT
  -- Now `m = 12`:
  have hm12 : m = 12 := by omega
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  have hleaf_eq : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = m - K.card := by
    have hdisj : Disjoint K (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : K ∪ Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = Finset.univ := by
      ext x; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this; omega
  by_cases hr2 : m - K.card ≤ 2
  · obtain ⟨p, hp_inj, hp_adj⟩ := Infinite.tree_two_leaves_is_path (by omega) T hT (by omega)
    exact Paths.erdos_580_all_paths G hG hm T hT p hp_inj hp_adj
  by_cases hf6 : K.card ≤ 6
  · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT hf6
  by_cases hf7 : K.card = 7
  · -- `m = 12, K.card = 7` (`5` leaves): majority color has `≥ 3` leaves → closed by `erdos_580_bipartite_leaf_bound`!
    obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
    obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
    set Lset := Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)
    have hLset5 : Lset.card = 5 := by omega
    let cntF := Lset.filter (fun w => side0 w = false)
    let side : Fin m → Bool := if 3 ≤ cntF.card then side0 else fun x => !(side0 x)
    have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
      dsimp only [side]; split_ifs
      · exact hbip0 u v huv
      · exact fun h => hbip0 u v huv (by simpa using congrArg Bool.not h)
    let R_B : Finset (Fin m) := Lset.filter (fun w => side w = false)
    have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => (Finset.mem_filter.mp hw).2
    have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
      have hle1 : T.degree w ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hpos : 0 < T.degree w := by
        have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
        obtain ⟨u, hu⟩ := exists_ne w; obtain ⟨p⟩ := hT.1 w u
        cases p with
        | nil => exact absurd rfl hu.symm
        | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T w _).mpr hadj⟩
      omega
    have hRB_ge3 : 3 ≤ R_B.card := by
      dsimp only [R_B, side]; split_ifs with h
      · exact h
      · have hpart : cntF.card + (Lset.filter (fun w => (!side0 w) = false)).card = Lset.card := by
          have hd : Disjoint cntF (Lset.filter (fun w => (!side0 w) = false)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have he := (Finset.mem_filter.mp h1).2
            have hn := (Finset.mem_filter.mp h2).2
            simp [he] at hn
          have hu : cntF ∪ Lset.filter (fun w => (!side0 w) = false) = Lset := by
            ext x; simp only [cntF, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx; cases side0 x <;> simp [hx]
          rw [← Finset.card_union_of_disjoint hd, hu]
        change 3 ≤ (Lset.filter (fun w => (!side0 w) = false)).card; omega
    have hKt2 : 2 ≤ (K.filter (fun u => side u = true)).card :=
      bipartition_internal_ge2 T hT K rfl (by omega) (by omega) side hbip true
    have hKf2 : 2 ≤ (K.filter (fun u => side u = false)).card :=
      bipartition_internal_ge2 T hT K rfl (by omega) (by omega) side hbip false
    have hP2 : 2 ≤ (Finset.univ.filter (fun u => side u = true)).card :=
      le_trans hKt2 (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩))
    have hQ2 : 2 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
      refine le_trans hKf2 (Finset.card_le_card ?_)
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩, fun hxRB => ?_⟩
      have h1 := hRB_leaf x hxRB; have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2; omega
    have hprod1 : 1 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
        (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) := by
      have := Nat.mul_le_mul (by omega : 1 ≤ (Finset.univ.filter (fun u => side u = true)).card - 1)
        (by omega : 1 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)
      omega
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by rw [hf7]; omega)
    refine Infinite.erdos_580_bipartite_leaf_bound G hG hm T hT K (by omega) (hK_tree hK_ne)
      parent hpar_in hleaves side hbip R_B hRB_side hRB_leaf (by omega) (by omega) ?_
    rw [hf7, hk12]
    have hmul : 12 * 5 ≤ 12 * (12 - m + R_B.card + 2) := Nat.mul_le_mul_left 12 (by omega)
    omega
  by_cases hf8 : K.card = 8
  · exact erdos_580_m12_f8 hk12 hm12 G hG hm T hT hf8
  · -- Unique remaining case: `m = 12, K.card = 9` (`3` leaves) → spider `T(a, b, d)` with `a + b + d = 11`!
    have hr3 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = 3 := by omega
    obtain ⟨a, b, d, ha1, hab, hbd, ⟨D⟩⟩ := Spiders.tree_three_leaves_is_spider (by omega) T hT hr3
    have hsum11 : a + b + d = 11 := by have := D.hm; omega
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      obtain ⟨p, idx, hp, hstar⟩ := Spiders.spider_one_is_path_plus_star T hT D
      exact Paths.erdos_580_path_plus_star G hG hm T hT p hp idx hstar
    · exact erdos_580_m12_f9_spiders hk12 hm12 (by omega) hab hbd hsum11 G hG hm T hT D

/-- **Puente directo con `FormalConjectures/ErdosProblems/580.lean` (PR #7133):**
    Erdős #580 incondicional para todo `n ≤ 25` (100 % kernel, solo los 3 axiomas estándar). -/
theorem erdos_580_fc_le_25 :
    ∀ (n : ℕ), n ≤ 25 → ∀ (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact erdos_580_le_25 n hn G (Infinite.fc_hyp_to_numHighDegree G hG) m hmq T hT

end Erdos580.Order25
