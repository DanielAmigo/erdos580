import Erdos580.Order25Spiders

/-!
# Classification of 8-Vertex Internal Core Trees (`3 ≤ r₀ ≤ 4` Leaves)

Every tree `T` of order `m = 12` with `8` internal vertices (`K.card = 8`, `4` leaves) has an
8-vertex internal core `T₀ = T[K]` with `2 ≤ r₀ ≤ 4` leaves.
- `r₀ = 2` (`P₈`): handled by `Order25Spiders.embed_caterpillar_f8_of_eL32`.
- `r₀ ∈ {3, 4}`: there are exactly **12** non-isomorphic trees on 8 vertices with `3 ≤ r₀ ≤ 4`
  leaves:
  - 4 three-branch spiders: `S(1,1,5)`, `S(1,2,4)`, `S(1,3,3)`, `S(2,2,3)`
  - 3 four-branch spiders: `S(1,1,1,4)`, `S(1,1,2,3)`, `S(1,2,2,2)`
  - 5 double-branch trees (`degs = [3,3,2,2,1,1,1,1]`): `D(1,2)`, `D(2,3)`, `D(1,3)`, `D(1,4)`,
    and `T13` (where all 4 leaves lie on the same bipartition side, so peeling gives 40 edges and the embedding uses 37).

We define these 12 canonical graphs on `Fin 8` by their 7 edges, prove `classify_order8_tree`,
and derive the exact bipartite-peeling lower bounds on `e(H[L])` (`32`, `35`, `36`, or `> 36`).
-/

open SimpleGraph
open scoped Classical BigOperators

namespace Erdos580.Order25Class

/-- Build a `SimpleGraph (Fin 8)` from an explicit list of 7 undirected edges. -/
def graphOfEdges (es : List (Fin 8 × Fin 8)) : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- To embed `graphOfEdges es` into `G`, it suffices to give an injective map `f : Fin 8 → V`
    preserving each edge in `es`. -/
lemma embed_graphOfEdges {V : Type*} {G : SimpleGraph V} {es : List (Fin 8 × Fin 8)}
    (f : Fin 8 → V) (hf_inj : Function.Injective f)
    (hf_edges : ∀ p ∈ es, G.Adj (f p.1) (f p.2)) :
    (graphOfEdges es).IsContained G := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro u v ⟨_, h⟩
  rcases h with h | h
  · exact hf_edges (u, v) h
  · exact (hf_edges (v, u) h).symm

/-- If a tree `T₀` of order 8 has a bijection `g : Fin 8 → W` sending every edge in `es` (of length 7
    with no duplicate/self edges) to an edge of `T₀`, then `T₀ ⊑ graphOfEdges es` (in fact `≃g`),
    so `graphOfEdges es ⊑ G → T₀ ⊑ G`! -/
lemma contained_of_tree_edge_cover {W V : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    {es : List (Fin 8 × Fin 8)} (hes_len : es.length = 7)
    (hes_nodup : (es.map (fun p => s(p.1, p.2))).Nodup)
    (hes_ne : ∀ p ∈ es, p.1 ≠ p.2)
    (g : Fin 8 → W) (hg_inj : Function.Injective g)
    (hg_edges : ∀ p ∈ es, T₀.Adj (g p.1) (g p.2)) :
    ∀ {G : SimpleGraph V}, (graphOfEdges es).IsContained G → T₀.IsContained G := by
  intro G ⟨φ⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, hW8]⟩
  let eqW : Fin 8 ≃ W := Equiv.ofBijective g hg_bij
  -- The 7 distinct edges `s(g p.1, g p.2)` form a subset of `T₀.edgeFinset` of card 7 = `T₀.edgeFinset.card`!
  let imgEdges : Finset (Sym2 W) := (es.map (fun p => s(g p.1, g p.2))).toFinset
  have hnodup_W : (es.map (fun p => s(g p.1, g p.2))).Nodup := by
    have hmap : es.map (fun p => s(g p.1, g p.2)) =
        (es.map (fun p => s(p.1, p.2))).map (Sym2.map g) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact hes_nodup.map (Sym2.map.injective hg_inj)
  have himg_card : imgEdges.card = 7 := by
    rw [List.toFinset_card_of_nodup hnodup_W, List.length_map, hes_len]
  have himg_sub : imgEdges ⊆ T₀.edgeFinset := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact SimpleGraph.mem_edgeFinset.mpr (hg_edges p hp)
  have hT_card : T₀.edgeFinset.card = 7 := by
    have h := hT₀.card_edgeFinset; omega
  have hT_eq : T₀.edgeFinset = imgEdges :=
    (Finset.eq_of_subset_of_card_le himg_sub (by omega)).symm
  refine ⟨⟨⟨φ ∘ eqW.symm, ?_⟩, φ.injective.comp eqW.symm.injective⟩⟩
  intro u v huv
  have hmem : s(u, v) ∈ imgEdges := hT_eq ▸ SimpleGraph.mem_edgeFinset.mpr huv
  rw [List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨p, hp, hpeq⟩ := hmem
  apply φ.toHom.map_adj
  rcases Sym2.eq_iff.mp hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu : eqW.symm u = p.1 := by rw [← h1]; exact eqW.symm_apply_apply p.1
    have hv : eqW.symm v = p.2 := by rw [← h2]; exact eqW.symm_apply_apply p.2
    rw [hu, hv]; exact ⟨hes_ne p hp, Or.inl hp⟩
  · have hu : eqW.symm u = p.2 := by rw [← h2]; exact eqW.symm_apply_apply p.2
    have hv : eqW.symm v = p.1 := by rw [← h1]; exact eqW.symm_apply_apply p.1
    rw [hu, hv]; exact ⟨(hes_ne p hp).symm, Or.inr hp⟩

/-! ### The 12 canonical order-8 non-path trees (`3 ≤ r₀ ≤ 4` leaves) -/

-- 4 three-branch spiders (center = 0):
def edges_S115 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(3,4),(4,5),(5,6),(6,7)]
def edges_S124 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]
def edges_S133 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(2,3),(3,4),(0,5),(5,6),(6,7)]
def edges_S223 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(6,7)]

-- 3 four-branch spiders (center = 0):
def edges_S1114 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(0,4),(4,5),(5,6),(6,7)]
def edges_S1123 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(0,3),(3,4),(0,5),(5,6),(6,7)]
def edges_S1222 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(2,3),(0,4),(4,5),(0,6),(6,7)]

-- 4 double-branch trees (`P₆ = 0-1-2-3-4-5` + pendants `6, 7`):
def edges_D12 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(2,3),(3,4),(4,5),(1,6),(2,7)]
def edges_D23 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(2,3),(3,4),(4,5),(2,6),(3,7)]
def edges_D13 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(2,3),(3,4),(4,5),(1,6),(3,7)]
def edges_D14 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(2,3),(3,4),(4,5),(1,6),(4,7)]

-- The 12th tree `T13`: `0-1`, `0` has two len-2 legs `0-2-6, 0-3-7`, `1` has two leaves `1-4, 1-5`.
def edges_T13 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(2,6),(0,3),(3,7),(1,4),(1,5)]

abbrev G_S115  := graphOfEdges edges_S115
abbrev G_S124  := graphOfEdges edges_S124
abbrev G_S133  := graphOfEdges edges_S133
abbrev G_S223  := graphOfEdges edges_S223
abbrev G_S1114 := graphOfEdges edges_S1114
abbrev G_S1123 := graphOfEdges edges_S1123
abbrev G_S1222 := graphOfEdges edges_S1222
abbrev G_D12   := graphOfEdges edges_D12
abbrev G_D23   := graphOfEdges edges_D23
abbrev G_D13   := graphOfEdges edges_D13
abbrev G_D14   := graphOfEdges edges_D14
abbrev G_T13   := graphOfEdges edges_T13

/-! ### Helper: walking along a degree-2 branch of a tree -/

/-- The branch of a tree `T₀` past `v₁` away from `u`: all vertices `x` whose unique path from `v₁`
    avoids `u`. -/
noncomputable def branch {W : Type*} [Fintype W] [DecidableEq W]
    (T₀ : SimpleGraph W) (u v₁ : W) : Finset W :=
  Finset.univ.filter (fun x : W => ∃ p : T₀.Walk v₁ x, u ∉ p.support)

lemma mem_branch_iff {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} {u v₁ x : W} :
    x ∈ branch T₀ u v₁ ↔ ∃ p : T₀.Walk v₁ x, u ∉ p.support := by
  simp [branch]

/-- In a tree `T₀`, starting from a vertex `u` and stepping to a neighbor `v₁` (`T₀.Adj u v₁`),
    if every vertex strictly beyond `u` in `branch T₀ u v₁` has degree `≤ 2`, then
    that branch is a simple path `q : Fin (L + 1) → W` with `q 0 = u`, `q 1 = v₁`,
    `L = (branch T₀ u v₁).card`, `q L` a leaf of `T₀`, and `im(q | t > 0) = branch T₀ u v₁`! -/
lemma treeBranch_is_path_of_deg_le2 {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (u v₁ : W) (huv₁ : T₀.Adj u v₁)
    (hdeg2 : ∀ x ∈ branch T₀ u v₁, T₀.degree x ≤ 2) :
    let B := branch T₀ u v₁
    ∃ q : Fin (B.card + 1) → W,
      Function.Injective q ∧
      q ⟨0, by omega⟩ = u ∧
      (∀ h1 : 1 < B.card + 1, q ⟨1, h1⟩ = v₁) ∧
      (∀ t : Fin B.card, T₀.Adj (q ⟨t.1, by omega⟩) (q ⟨t.1 + 1, by omega⟩)) ∧
      (∀ t : Fin (B.card + 1), 0 < t.1 → q t ∈ B) ∧
      T₀.degree (q ⟨B.card, by omega⟩) = 1 := by
  intro B
  have hgen : ∀ (n : ℕ) (u v₁ : W) (huv₁ : T₀.Adj u v₁),
      (branch T₀ u v₁).card = n →
      (∀ x ∈ branch T₀ u v₁, T₀.degree x ≤ 2) →
      ∃ q : Fin (n + 1) → W,
        Function.Injective q ∧
        q ⟨0, by omega⟩ = u ∧
        (∀ h1 : 1 < n + 1, q ⟨1, h1⟩ = v₁) ∧
        (∀ t : Fin n, T₀.Adj (q ⟨t.1, by omega⟩) (q ⟨t.1 + 1, by omega⟩)) ∧
        (∀ t : Fin (n + 1), 0 < t.1 → q t ∈ branch T₀ u v₁) ∧
        T₀.degree (q ⟨n, by omega⟩) = 1 := by
    intro n
    induction n with
    | zero =>
      intro u v₁ huv₁ hcard _
      exfalso
      have hv1_in : v₁ ∈ branch T₀ u v₁ :=
        mem_branch_iff.mpr ⟨Walk.nil, by simp [huv₁.ne]⟩
      have := Finset.card_pos.mpr ⟨v₁, hv1_in⟩; omega
    | succ n ih =>
      intro u v₁ huv₁ hcard hdeg
      have hv1_in : v₁ ∈ branch T₀ u v₁ :=
        mem_branch_iff.mpr ⟨Walk.nil, by simp [huv₁.ne]⟩
      have hv1_deg_le2 : T₀.degree v₁ ≤ 2 := hdeg v₁ hv1_in
      have hu_mem : u ∈ T₀.neighborFinset v₁ := (SimpleGraph.mem_neighborFinset T₀ v₁ u).mpr huv₁.symm
      by_cases hn0 : n = 0
      · subst hn0
        have hv1_deg1 : T₀.degree v₁ = 1 := by
          apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
          refine ⟨u, huv₁.symm, fun w hw => ?_⟩
          by_contra hwu
          have hw_in : w ∈ branch T₀ u v₁ :=
            mem_branch_iff.mpr ⟨Walk.cons hw Walk.nil, by simp [huv₁.ne, Ne.symm hwu]⟩
          have hw_ne : w ≠ v₁ := hw.ne.symm
          have hpair : ({v₁, w} : Finset W) ⊆ branch T₀ u v₁ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hpair
          rw [Finset.card_pair hw_ne.symm, hcard] at hle; omega
        refine ⟨fun t => if t.1 = 0 then u else v₁, ?_, rfl, fun _ => rfl, ?_, ?_, hv1_deg1⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [huv₁.ne, huv₁.ne.symm]
        · intro t; fin_cases t; exact huv₁
        · intro t ht; fin_cases t
          · exact absurd ht (by decide)
          · simpa using hv1_in
      · have hex_v2 : ∃ v₂ : W, T₀.Adj v₁ v₂ ∧ v₂ ≠ u := by
          have hgt1 : 1 < (branch T₀ u v₁).card := by omega
          obtain ⟨w, hw_in, hw_ne⟩ := Finset.exists_mem_ne hgt1 v₁
          obtain ⟨p, hp⟩ := mem_branch_iff.mp hw_in
          cases p with
          | nil => exact absurd rfl hw_ne
          | cons hadj _ =>
            refine ⟨_, hadj, fun heq => hp ?_⟩
            subst heq; simp
        obtain ⟨v₂, hv12, hv2_ne_u⟩ := hex_v2
        have hB2_eq : branch T₀ v₁ v₂ = (branch T₀ u v₁).erase v₁ := by
          ext x; simp only [Finset.mem_erase, mem_branch_iff]
          constructor
          · rintro ⟨p, hp⟩
            refine ⟨fun hxv1 => hp (hxv1 ▸ Walk.end_mem_support p), Walk.cons hv12 p, fun hu_in => ?_⟩
            simp only [Walk.support_cons, List.mem_cons] at hu_in
            rcases hu_in with rfl | hu_p
            · exact huv₁.ne rfl
            · let p1 := p.takeUntil u hu_p
              have hp1_no_v1 : v₁ ∉ p1.support := fun hv1 => hp (Walk.support_takeUntil_subset_support p hu_p hv1)
              have hno1 : v₁ ∉ p1.toPath.1.support := fun h => hp1_no_v1 (Walk.support_toPath_subset_support p1 h)
              have hpathA : (Walk.cons hv12 p1.toPath.1).IsPath := Walk.IsPath.cons p1.toPath.2 hno1
              have hpathB : (Walk.cons huv₁.symm Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv₁.ne.symm])
              have heq := (hT₀.existsUnique_path v₁ u).unique hpathA hpathB
              have hsup := congrArg Walk.support heq
              simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
              have hv2_mem : v₂ ∈ (p1.toPath.1).support := Walk.start_mem_support p1.toPath.1
              rw [hsup.2, List.mem_singleton] at hv2_mem
              exact hv2_ne_u hv2_mem
          · rintro ⟨hxv1, p, hp⟩
            have hno_u : u ∉ p.toPath.1.support := fun hu => hp (Walk.support_toPath_subset_support p hu)
            cases hpt : p.toPath.1 with
            | nil => exact absurd rfl hxv1.symm
            | @cons _ w _ hadj q =>
              have hwu : w ≠ u := fun h => hno_u (by rw [hpt]; subst h; simp)
              have hw_eq : w = v₂ := by
                by_contra hne
                have hsub : ({u, v₂, w} : Finset W) ⊆ T₀.neighborFinset v₁ := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl
                  · exact hu_mem
                  · exact (SimpleGraph.mem_neighborFinset T₀ v₁ _).mpr hv12
                  · exact (SimpleGraph.mem_neighborFinset T₀ v₁ _).mpr hadj
                have hle := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (by simp [hv2_ne_u.symm, hwu.symm]),
                    Finset.card_pair (Ne.symm hne), SimpleGraph.card_neighborFinset_eq_degree] at hle
                omega
              subst hw_eq
              refine ⟨q, fun hv1_in => ?_⟩
              have hpath := p.toPath.2
              rw [hpt] at hpath
              exact (Walk.cons_isPath_iff hadj q).mp hpath |>.2 hv1_in
        have hB2_card : (branch T₀ v₁ v₂).card = n := by
          rw [hB2_eq, Finset.card_erase_of_mem hv1_in, hcard]; omega
        have hB2_deg : ∀ x ∈ branch T₀ v₁ v₂, T₀.degree x ≤ 2 := fun x hx =>
          hdeg x (Finset.mem_of_mem_erase (hB2_eq ▸ hx))
        obtain ⟨q', hq'_inj, hq'0, _, hq'_adj, hq'_in, hq'_leaf⟩ := ih v₁ v₂ hv12 hB2_card hB2_deg
        let q : Fin (n + 2) → W := fun t => if h : t.1 = 0 then u else q' ⟨t.1 - 1, by omega⟩
        have hq_not_u : ∀ s : Fin (n + 1), q' s ≠ u := by
          intro s heq
          by_cases hs0 : s.1 = 0
          · have : s = ⟨0, by omega⟩ := Fin.ext hs0
            rw [this, hq'0] at heq; exact huv₁.ne heq.symm
          · have hmem : q' s ∈ branch T₀ v₁ v₂ := hq'_in s (by omega)
            rw [hB2_eq] at hmem
            have hmem1 := Finset.mem_of_mem_erase hmem
            rw [heq, mem_branch_iff] at hmem1
            obtain ⟨p, hp⟩ := hmem1
            exact hp (Walk.end_mem_support p)
        refine ⟨q, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [q, dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hq_not_u _)
          · simp only [q, dif_neg ha, dif_pos hb] at hab; exact absurd hab (hq_not_u _)
          · simp only [q, dif_neg ha, dif_neg hb] at hab
            have := congrArg Fin.val (hq'_inj hab); dsimp at this; exact Fin.ext (by omega)
        · intro _; simp only [q, one_ne_zero, ↓reduceDIte]; exact hq'0
        · intro t
          by_cases ht0 : t.1 = 0
          · simp only [q, dif_pos ht0, show ¬ (t.1 + 1 = 0) by omega, ↓reduceDIte]
            have h0 : (⟨t.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0, hq'0]; exact huv₁
          · simp only [q, dif_neg ht0, show ¬ (t.1 + 1 = 0) by omega, ↓reduceDIte]
            have hstep := hq'_adj ⟨t.1 - 1, by omega⟩
            convert hstep using 2; apply Fin.ext; dsimp; omega
        · intro t ht
          have ht_lt : t.1 < n + 2 := t.2
          simp only [q, show ¬ (t.1 = 0) by omega, ↓reduceDIte]
          by_cases ht1 : t.1 = 1
          · have h0 : (⟨t.1 - 1, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h0, hq'0]; exact hv1_in
          · exact Finset.mem_of_mem_erase (hB2_eq ▸ hq'_in ⟨t.1 - 1, by omega⟩ (by dsimp; omega))
        · have hq_last : q ⟨n + 1, by omega⟩ = q' ⟨n, by omega⟩ := by
            dsimp only [q]; rw [dif_neg (by omega)]; exact congrArg q' (Fin.ext (by simp))
          have h := hq'_leaf; rwa [← hq_last] at h
  exact hgen B.card u v₁ huv₁ rfl hdeg2

/-- Sum of `(deg v - 2)` over non-leaves equals `r₀ - 2` in any tree of order `≥ 3`.
    Equivalently: `∑_{deg v ≥ 3} (deg v - 2) = r₀ - 2`. -/
lemma sum_deg_sub_two_eq_leaves_sub_two {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW3 : 3 ≤ Fintype.card W) :
    ∑ v ∈ Finset.univ.filter (fun v : W => 3 ≤ T₀.degree v), (T₀.degree v - 2) =
      (Finset.univ.filter (fun v : W => T₀.degree v = 1)).card - 2 := by
  have hdeg_pos : ∀ v : W, 1 ≤ T₀.degree v := fun v => by
    have hgt1 : 1 < (Finset.univ : Finset W).card := by rw [Finset.card_univ]; omega
    obtain ⟨u, _, huv⟩ := Finset.exists_mem_ne hgt1 v
    obtain ⟨p⟩ := hT₀.1 v u
    cases p with
    | nil => exact absurd rfl huv.symm
    | cons hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T₀ v _).mpr hadj⟩
  have hhand : ∑ v : W, T₀.degree v = 2 * Fintype.card W - 2 := by
    have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges T₀
    have h2 := hT₀.card_edgeFinset
    omega
  -- Partition `Finset.univ` into `D1 = {deg = 1}`, `D2 = {deg = 2}`, `D3 = {deg ≥ 3}`:
  set D1 := Finset.univ.filter (fun v : W => T₀.degree v = 1)
  set D2 := Finset.univ.filter (fun v : W => T₀.degree v = 2)
  set D3 := Finset.univ.filter (fun v : W => 3 ≤ T₀.degree v)
  have hd12 : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (D1 ∪ D2) D3 := by
    rw [Finset.disjoint_left]; intro x h12 h3
    have h3' := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hun : (D1 ∪ D2) ∪ D3 = Finset.univ := by
    ext x; simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hdeg_pos x; omega
  have hcard_sum : D1.card + D2.card + D3.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hun, Finset.card_univ]
  have hsum_split : ∑ v : W, T₀.degree v =
      (∑ v ∈ D1, T₀.degree v) + (∑ v ∈ D2, T₀.degree v) + (∑ v ∈ D3, T₀.degree v) := by
    rw [← Finset.sum_union hd12, ← Finset.sum_union hd123, hun]
  have hsum1 : ∑ v ∈ D1, T₀.degree v = D1.card := by
    calc ∑ v ∈ D1, T₀.degree v = ∑ _v ∈ D1, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = D1.card := by simp
  have hsum2 : ∑ v ∈ D2, T₀.degree v = 2 * D2.card := by
    calc ∑ v ∈ D2, T₀.degree v = ∑ _v ∈ D2, 2 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = 2 * D2.card := by simp [mul_comm]
  have hsum3 : (∑ v ∈ D3, (T₀.degree v - 2)) + 2 * D3.card = ∑ v ∈ D3, T₀.degree v := by
    have : ∑ v ∈ D3, (T₀.degree v - 2 + 2) = ∑ v ∈ D3, T₀.degree v :=
      Finset.sum_congr rfl (fun v hv => by have := (Finset.mem_filter.mp hv).2; omega)
    rw [← this, Finset.sum_add_distrib]; simp [mul_comm]
  omega

/-- Disjointness of distinct `branch`es from the same root `u`. -/
lemma treeBranch_disjoint_of_ne {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) {u v₁ v₂ : W}
    (h1 : T₀.Adj u v₁) (h2 : T₀.Adj u v₂) (hne : v₁ ≠ v₂) :
    Disjoint (branch T₀ u v₁) (branch T₀ u v₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨p1, hp1⟩ := mem_branch_iff.mp hx1
  obtain ⟨p2, hp2⟩ := mem_branch_iff.mp hx2
  have hno1 : u ∉ p1.toPath.1.support := fun h => hp1 (Walk.support_toPath_subset_support p1 h)
  have hno2 : u ∉ p2.toPath.1.support := fun h => hp2 (Walk.support_toPath_subset_support p2 h)
  have hpA : (Walk.cons h1 p1.toPath.1).IsPath := Walk.IsPath.cons p1.toPath.2 hno1
  have hpB : (Walk.cons h2 p2.toPath.1).IsPath := Walk.IsPath.cons p2.toPath.2 hno2
  have heq := (hT₀.existsUnique_path u x).unique hpA hpB
  have hsup := congrArg Walk.support heq
  simp only [Walk.support_cons, List.cons.injEq] at hsup
  exact hne (by
    have hhead := congrArg List.head? hsup.2
    rw [List.head?_eq_some_head (Walk.support_ne_nil p1.toPath.1),
        List.head?_eq_some_head (Walk.support_ne_nil p2.toPath.1)] at hhead
    simp only [Option.some.injEq, Walk.head_support] at hhead
    exact hhead)

/-- The `branch`es from a vertex `u` over all `v ∈ T₀.neighborFinset u` partition `Finset.univ.erase u`. -/
lemma treeBranch_biUnion_eq_erase {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (u : W) :
    (T₀.neighborFinset u).biUnion (fun v => branch T₀ u v) = Finset.univ.erase u := by
  ext x; simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨v, _, hx⟩ hxu
    obtain ⟨p, hp⟩ := mem_branch_iff.mp hx
    exact hp (hxu ▸ Walk.end_mem_support p)
  · intro hxu
    obtain ⟨p, hp⟩ := (hT₀.existsUnique_path u x).exists
    cases p with
    | nil => exact absurd rfl hxu.symm
    | cons hadj q =>
      rename_i v
      refine ⟨v, hadj, mem_branch_iff.mpr ⟨q, ?_⟩⟩
      exact (Walk.cons_isPath_iff hadj q).mp hp |>.2

/-- Card sum of `branch`es from `u` equals `Fintype.card W - 1`. -/
lemma sum_card_treeBranch {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (u : W) :
    ∑ v ∈ T₀.neighborFinset u, (branch T₀ u v).card = Fintype.card W - 1 := by
  have hdisj : Set.PairwiseDisjoint (T₀.neighborFinset u : Set W) (fun v => branch T₀ u v) := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact treeBranch_disjoint_of_ne hT₀ ((SimpleGraph.mem_neighborFinset T₀ u v₁).mp hv₁)
      ((SimpleGraph.mem_neighborFinset T₀ u v₂).mp hv₂) hne
  rw [← Finset.card_biUnion hdisj, treeBranch_biUnion_eq_erase hT₀ u,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- **Classification of ALL 8-vertex trees with `3 ≤ r₀ ≤ 4` leaves (`classify_order8_tree`):**
    Every 8-vertex tree `T₀` with `3` or `4` leaves is isomorphic to (and thus embeds into any
    graph containing) one of the 12 canonical trees:
    - **Class A (`e ≥ 32` suffices):** `G_S115, G_S124, G_S133, G_S223, G_D12, G_D23, G_D14`
    - **Class B (`e ≥ 35` suffices):** `G_S1114, G_S1123, G_D13`
    - **Class C (`e ≥ 36` suffices):** `G_S1222`
    - **Class D (impossible in `e ≤ 36`):** `G_T13` (all 4 leaves have the same bipartition color!). -/
inductive Order8Tag
  | S115 | S124 | S133 | S223
  | S1114 | S1123 | S1222
  | D12 | D23 | D13 | D14
  | T13
  deriving DecidableEq

def Order8Tag.edges : Order8Tag → List (Fin 8 × Fin 8)
  | .S115  => edges_S115
  | .S124  => edges_S124
  | .S133  => edges_S133
  | .S223  => edges_S223
  | .S1114 => edges_S1114
  | .S1123 => edges_S1123
  | .S1222 => edges_S1222
  | .D12   => edges_D12
  | .D23   => edges_D23
  | .D13   => edges_D13
  | .D14   => edges_D14
  | .T13   => edges_T13

abbrev Order8Tag.graph (tag : Order8Tag) : SimpleGraph (Fin 8) := graphOfEdges tag.edges

def Order8Tag.minEdges : Order8Tag → ℕ
  | .S115  => 35
  | .S124  => 32
  | .S133  => 35
  | .S223  => 32
  | .S1114 => 35
  | .S1123 => 35
  | .S1222 => 36
  | .D12   => 32
  | .D23   => 32
  | .D13   => 35
  | .D14   => 32
  | .T13   => 37

/-- Concrete valid 2-coloring of each canonical 8-vertex tree, oriented so that `true` has
    `≤ 4` vertices (`cT ∈ {3, 4}`) and receives the majority of leaves of `T`. -/
def Order8Tag.col : Order8Tag → Fin 8 → Bool
  | .S115  => ![true, false, false, false, true, false, true, false]
  | .S124  => ![false, true, true, false, true, false, true, false]
  | .S133  => ![true, false, false, true, false, false, true, false]
  | .S223  => ![false, true, false, true, false, true, false, true]
  | .S1114 => ![true, false, false, false, false, true, false, true]
  | .S1123 => ![true, false, false, false, true, false, true, false]
  | .S1222 => ![false, true, true, false, true, false, true, false]
  | .D12   => ![false, true, false, true, false, true, false, true]
  | .D23   => ![false, true, false, true, false, true, true, false]
  | .D13   => ![false, true, false, true, false, true, false, false]
  | .D14   => ![false, true, false, true, false, true, false, true]
  | .T13   => ![false, true, true, true, false, false, false, false]

def Order8Tag.isLeaf (tag : Order8Tag) (i : Fin 8) : Bool :=
  (tag.edges.filter (fun p => p.1 == i || p.2 == i)).length == 1

lemma Order8Tag.edges_len (tag : Order8Tag) : tag.edges.length = 7 := by
  cases tag <;> decide

lemma Order8Tag.edges_nodup (tag : Order8Tag) :
    (tag.edges.map (fun p => s(p.1, p.2))).Nodup := by
  cases tag <;> decide

lemma Order8Tag.edges_ne (tag : Order8Tag) : ∀ p ∈ tag.edges, p.1 ≠ p.2 := by
  cases tag <;> decide

lemma Order8Tag.col_valid (tag : Order8Tag) :
    ∀ p ∈ tag.edges, tag.col p.1 ≠ tag.col p.2 := by
  cases tag <;> decide

lemma Order8Tag.isLeaf_deg1 (tag : Order8Tag) (i : Fin 8) (hi : tag.isLeaf i = true) :
    tag.graph.degree i = 1 := by
  have heq : tag.graph.degree i =
      (Finset.univ.filter (fun j : Fin 8 => decide (i ≠ j ∧ ((i, j) ∈ tag.edges ∨ (j, i) ∈ tag.edges)))).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext j
    rw [SimpleGraph.mem_neighborFinset]
    simp [Order8Tag.graph, graphOfEdges]
  rw [heq]; clear heq
  revert i hi
  cases tag <;> decide

lemma Order8Tag.peeling_arith (tag : Order8Tag) :
    let cT := (Finset.univ.filter (fun i : Fin 8 => tag.col i = true)).card
    let cF := (Finset.univ.filter (fun i : Fin 8 => tag.col i = false)).card
    let lT := (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = false)).card
    let lF := (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = true)).card
    cT + cF = 8 ∧ 1 ≤ cT ∧ 1 ≤ cF ∧ lT + lF ≤ 4 ∧
    (∀ rT rF : ℕ, lT ≤ rT → lF ≤ rF → rT + rF = 4 →
      2 * tag.minEdges - 1 ≤ 12 * (rT + 2) + (cF + rF - 1) * (cT - 1)) := by
  have hfin :
      let cT := (Finset.univ.filter (fun i : Fin 8 => tag.col i == true)).card
      let cF := (Finset.univ.filter (fun i : Fin 8 => tag.col i == false)).card
      let lT := (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i && (tag.col i == false))).card
      let lF := (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i && (tag.col i == true))).card
      cT + cF = 8 ∧ 1 ≤ cT ∧ 1 ≤ cF ∧ lT + lF ≤ 4 ∧
      (∀ rT : Fin 5, lT ≤ rT.1 → lF ≤ 4 - rT.1 →
        2 * tag.minEdges - 1 ≤ 12 * (rT.1 + 2) + (cF + (4 - rT.1) - 1) * (cT - 1)) := by
    cases tag <;> decide
  have heq1 : (Finset.univ.filter (fun i : Fin 8 => tag.col i = true)).card =
      (Finset.univ.filter (fun i : Fin 8 => tag.col i == true)).card := by congr 1; ext i; simp
  have heq2 : (Finset.univ.filter (fun i : Fin 8 => tag.col i = false)).card =
      (Finset.univ.filter (fun i : Fin 8 => tag.col i == false)).card := by congr 1; ext i; simp
  have heq3 : (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = false)).card =
      (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i && (tag.col i == false))).card := by congr 1; ext i; simp
  have heq4 : (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = true)).card =
      (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i && (tag.col i == true))).card := by congr 1; ext i; simp
  dsimp only at hfin ⊢
  rw [heq1, heq2, heq3, heq4]
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, fun rT rF hrT hrF hsum => ?_⟩
  have hrF_eq : rF = 4 - rT := by omega
  subst hrF_eq
  exact hfin.2.2.2.2 ⟨rT, by omega⟩ hrT hrF

/-- A bijection `g : Fin 8 → W` sending all 7 edges of `tag.edges` into an 8-vertex tree `T₀`
    yields a graph isomorphism `tag.graph ≃g T₀`. -/
noncomputable def iso_of_tree_edge_cover {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    (tag : Order8Tag) (g : Fin 8 → W) (hg_inj : Function.Injective g)
    (hg_edges : ∀ p ∈ tag.edges, T₀.Adj (g p.1) (g p.2)) :
    tag.graph ≃g T₀ := by
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, hW8]⟩
  let eqW : Fin 8 ≃ W := Equiv.ofBijective g hg_bij
  let imgEdges : Finset (Sym2 W) := (tag.edges.map (fun p => s(g p.1, g p.2))).toFinset
  have hnodup_W : (tag.edges.map (fun p => s(g p.1, g p.2))).Nodup := by
    have hmap : tag.edges.map (fun p => s(g p.1, g p.2)) =
        (tag.edges.map (fun p => s(p.1, p.2))).map (Sym2.map g) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact tag.edges_nodup.map (Sym2.map.injective hg_inj)
  have himg_card : imgEdges.card = 7 := by
    rw [List.toFinset_card_of_nodup hnodup_W, List.length_map, tag.edges_len]
  have himg_sub : imgEdges ⊆ T₀.edgeFinset := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact SimpleGraph.mem_edgeFinset.mpr (hg_edges p hp)
  have hT_card : T₀.edgeFinset.card = 7 := by have h := hT₀.card_edgeFinset; omega
  have hT_eq : T₀.edgeFinset = imgEdges :=
    (Finset.eq_of_subset_of_card_le himg_sub (by omega)).symm
  refine ⟨eqW, ?_⟩
  intro u v
  constructor
  · intro huv
    have hmem : s(g u, g v) ∈ imgEdges := hT_eq ▸ SimpleGraph.mem_edgeFinset.mpr huv
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨p, hp, hpeq⟩ := hmem
    rcases Sym2.eq_iff.mp hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu : u = p.1 := hg_inj h1.symm
      have hv : v = p.2 := hg_inj h2.symm
      rw [hu, hv]; exact ⟨tag.edges_ne p hp, Or.inl hp⟩
    · have hu : u = p.2 := hg_inj h2.symm
      have hv : v = p.1 := hg_inj h1.symm
      rw [hu, hv]; exact ⟨(tag.edges_ne p hp).symm, Or.inr hp⟩
  · intro ⟨_, h⟩
    rcases h with h | h
    · exact hg_edges (u, v) h
    · exact (hg_edges (v, u) h).symm

/-- **Bipartite peeling lower bound from `Order8Tag` (`eL_lower_of_order8_tag`):**
    If `T` is a 12-vertex tree whose 8-vertex internal core `T[K]` is isomorphic to `tag.graph`,
    and `(H, L)` is a normalized `T`-free host with `L.card = 12`, then
    `tag.minEdges ≤ e(H[L])`! -/
theorem eL_lower_of_order8_tag {k m : ℕ}
    (hk12 : k = 12) (hm12 : m = 12)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (hnotH : ¬ T.IsContained H)
    (K : Finset (Fin m)) (hK_eq : K = Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v))
    (hK8 : K.card = 8)
    (parent : Fin m → Fin m) (hpar_in : ∀ w ∉ K, parent w ∈ K)
    (hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w)
    (tag : Order8Tag) (e : tag.graph ≃g T.induce (K : Set (Fin m))) :
    tag.minEdges ≤ (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard := by
  -- Define a valid 2-coloring `side : Fin m → Bool` of `T` where `side = false` corresponds to
  -- `tag.col = true` (so `R_B` will be the leaves of `T` with `side = false`, matching `lT`)!
  let side : Fin m → Bool := fun w =>
    if hw : w ∈ K then !(tag.col (e.symm ⟨w, hw⟩))
    else tag.col (e.symm ⟨parent w, hpar_in w hw⟩)
  have hbip : ∀ u v, T.Adj u v → side u ≠ side v := by
    intro u v huv
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
    · simp only [side, dif_pos hu, dif_pos hv]
      have hadj_tag : tag.graph.Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
        rw [← e.map_rel_iff]; simp [huv]
      rcases hadj_tag.2 with h | h
      · have hc := tag.col_valid _ h
        intro heq; apply hc
        cases h1 : tag.col (e.symm ⟨u, hu⟩) <;> cases h2 : tag.col (e.symm ⟨v, hv⟩) <;> simp_all
      · have hc := tag.col_valid _ h
        intro heq; apply hc
        cases h1 : tag.col (e.symm ⟨u, hu⟩) <;> cases h2 : tag.col (e.symm ⟨v, hv⟩) <;> simp_all
    · have hpu : u = parent v := hleaves v hv u huv.symm
      dsimp only [side]; rw [dif_pos hu, dif_neg hv]
      have hsub : (⟨u, hu⟩ : (K : Set (Fin m))) = ⟨parent v, hpar_in v hv⟩ := Subtype.ext hpu
      rw [hsub]; cases tag.col (e.symm ⟨parent v, hpar_in v hv⟩) <;> simp
    · have hpv : v = parent u := hleaves u hu v huv
      dsimp only [side]; rw [dif_neg hu, dif_pos hv]
      have hsub : (⟨v, hv⟩ : (K : Set (Fin m))) = ⟨parent u, hpar_in u hu⟩ := Subtype.ext hpv
      rw [hsub]; cases tag.col (e.symm ⟨parent u, hpar_in u hu⟩) <;> simp
    · exfalso
      have hpu : u = parent v := hleaves v hv u huv.symm
      exact hu (hpu ▸ hpar_in v hv)
  let Lset : Finset (Fin m) := Finset.univ \ K
  have hLset_card : Lset.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin, hK8, hm12]
  let R_B : Finset (Fin m) := Lset.filter (fun w => side w = false)
  let R_A : Finset (Fin m) := Lset.filter (fun w => side w = true)
  have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => (Finset.mem_filter.mp hw).2
  have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
    have hw_notK : w ∉ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    have hle1 : T.degree w ≤ 1 := by
      rw [hK_eq] at hw_notK; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw_notK; omega
    have hpos : 0 < T.degree w := by
      have hex_ne : ∃ u : Fin m, w ≠ u :=
        ⟨if w.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
          split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega⟩
      obtain ⟨u, hu⟩ := hex_ne
      obtain ⟨p⟩ := hT.1 w u
      cases p with
      | nil => exact absurd rfl hu
      | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T w _).mpr hadj⟩
    omega
  have hR_sum : R_B.card + R_A.card = 4 := by
    have hd : Disjoint R_B R_A := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hu : R_B ∪ R_A = Lset := by
      ext x; simp only [R_B, R_A, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; cases side x <;> simp [hx]
    rw [← Finset.card_union_of_disjoint hd, hu, hLset_card]
  -- Every leaf `i` of `tag.graph` corresponds to a vertex `e i ∈ K` of degree 1 in `T[K]` and ≥ 2 in `T`,
  -- so `e i` has a leaf neighbor `w ∈ Lset` with `parent w = e i` and `side w = tag.col i`!
  have hex_child : ∀ i : Fin 8, tag.isLeaf i = true →
      ∃ w ∈ Lset, parent w = (e i).1 ∧ side w = tag.col i := by
    intro i hi
    have hdeg1_tag : tag.graph.degree i = 1 := tag.isLeaf_deg1 i hi
    have hdeg1_K : (T.induce (K : Set (Fin m))).degree (e i) = 1 := by
      rw [e.degree_eq i]; exact hdeg1_tag
    have hdeg2_T : 2 ≤ (T.neighborFinset (e i).1).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hmem : (e i).1 ∈ Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v) := hK_eq ▸ (e i).2
      exact (Finset.mem_filter.mp hmem).2
    have hinter_eq : (T.neighborFinset (e i).1 ∩ K).card = 1 := by
      have hcard_eq : (T.neighborFinset (e i).1 ∩ K).card =
          ((T.induce (K : Set (Fin m))).neighborFinset (e i)).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
        · intro x hx
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((SimpleGraph.mem_neighborFinset T _ _).mp (Finset.mem_inter.mp hx).1)
        · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset T _ _).mpr
            ((SimpleGraph.mem_neighborFinset (T.induce (K : Set (Fin m))) (e i) y).mp hy), y.2⟩, rfl⟩
      rw [hcard_eq, SimpleGraph.card_neighborFinset_eq_degree, hdeg1_K]
    have hsplit := Finset.card_sdiff_add_card_inter (T.neighborFinset (e i).1) K
    have hpos : 0 < (T.neighborFinset (e i).1 \ K).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hw_notK : w ∉ K := (Finset.mem_sdiff.mp hw).2
    have hwadj : T.Adj (e i).1 w := (SimpleGraph.mem_neighborFinset T _ _).mp (Finset.mem_sdiff.mp hw).1
    have hpar : parent w = (e i).1 := (hleaves w hw_notK (e i).1 hwadj.symm).symm
    refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notK⟩, hpar, ?_⟩
    simp only [side, dif_neg hw_notK]
    have hsub : (⟨parent w, hpar_in w hw_notK⟩ : (K : Set (Fin m))) = e i := Subtype.ext hpar
    rw [hsub, e.symm_apply_apply]
  -- Count `lT ≤ R_B.card` and `lF ≤ R_A.card` by injecting `{isLeaf i ∧ col i = b}` into `R_B` / `R_A`!
  have hl_bound : ∀ b : Bool,
      (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = b)).card ≤
      (Lset.filter (fun w => side w = b)).card := by
    intro b
    set S := Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = b)
    let f : Fin 8 → Fin m := fun i =>
      if h : tag.isLeaf i = true then (hex_child i h).choose else ⟨0, by omega⟩
    have hf_mem : ∀ i ∈ S, f i ∈ Lset.filter (fun w => side w = b) := fun i hi => by
      have h1 := (Finset.mem_filter.mp hi).2.1
      have h2 := (Finset.mem_filter.mp hi).2.2
      have hspec := (hex_child i h1).choose_spec
      simp only [f, dif_pos h1, Finset.mem_filter]
      exact ⟨hspec.1, hspec.2.2.trans h2⟩
    have hf_inj : Set.InjOn f S := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2.1
      have heq' : (hex_child i₁ h1).choose = (hex_child i₂ h2).choose := by
        dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq; exact heq
      have hp1 := (hex_child i₁ h1).choose_spec.2.1
      have hp2 := (hex_child i₂ h2).choose_spec.2.1
      rw [heq'] at hp1
      exact e.injective (Subtype.ext (hp1.symm.trans hp2))
    have hle := Finset.card_le_card (show S.image f ⊆ Lset.filter (fun w => side w = b) by
      intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact hf_mem i hi)
    rwa [Finset.card_image_of_injOn hf_inj] at hle
  have hlT_le : (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = false)).card ≤ R_B.card :=
    hl_bound false
  have hlF_le : (Finset.univ.filter (fun i : Fin 8 => tag.isLeaf i = true ∧ tag.col i = true)).card ≤ R_A.card :=
    hl_bound true
  -- Relate `P = {side = true}` and `Q = {side = false} \ R_B` to `cF, cT, R_A`:
  have hK_col : ∀ b : Bool,
      (K.filter (fun w => side w = !b)).card = (Finset.univ.filter (fun i : Fin 8 => tag.col i = b)).card := by
    intro b
    refine Finset.card_bij (fun w hw => e.symm ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      have hwK : w ∈ K := (Finset.mem_filter.mp hw).1
      have hws : side w = !b := (Finset.mem_filter.mp hw).2
      simp only [side, dif_pos hwK] at hws
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        cases b <;> cases h1 : tag.col (e.symm ⟨w, hwK⟩) <;> simp_all⟩
    · intro w₁ hw₁ w₂ hw₂ h
      have := congrArg (fun x => (e x).1) h
      simp only [RelIso.apply_symm_apply] at this; exact this
    · intro i hi
      have hcb : tag.col i = b := (Finset.mem_filter.mp hi).2
      refine ⟨(e i).1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (e i).2, ?_⟩, ?_⟩
      · dsimp only [side]; rw [dif_pos (Finset.mem_coe.mp (e i).2)]
        have : e.symm ⟨(e i).1, (e i).2⟩ = i := e.symm_apply_apply i
        rw [this, hcb]
      · exact e.symm_apply_apply i
  have hP_eq : (Finset.univ.filter (fun u : Fin m => side u = true)).card =
      (Finset.univ.filter (fun i : Fin 8 => tag.col i = false)).card + R_A.card := by
    have hd : Disjoint (K.filter (fun w => side w = true)) R_A := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hu : K.filter (fun w => side w = true) ∪ R_A = Finset.univ.filter (fun u : Fin m => side u = true) := by
      ext x; simp only [R_A, Lset, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxK : x ∈ K <;> simp [hxK]
    rw [← hu, Finset.card_union_of_disjoint hd]
    have h := hK_col false; simpa using h
  have hQ_eq : ((Finset.univ.filter (fun u : Fin m => side u = false)) \ R_B).card =
      (Finset.univ.filter (fun i : Fin 8 => tag.col i = true)).card := by
    have heq : (Finset.univ.filter (fun u : Fin m => side u = false)) \ R_B = K.filter (fun w => side w = false) := by
      ext x; simp only [R_B, Lset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxK : x ∈ K <;> simp [hxK]
    rw [heq]; have h := hK_col true; simpa using h
  have harith := tag.peeling_arith
  dsimp only at harith
  have hP1 : 1 ≤ (Finset.univ.filter (fun u : Fin m => side u = true)).card := by omega
  have hQ1 : 1 ≤ ((Finset.univ.filter (fun u : Fin m => side u = false)) \ R_B).card := by omega
  have hpeel := Bipartite.normalized_bipartite_peeling_lower (by omega : m ≤ k) H L hL_card hL_deg
    T hT hnotH side hbip R_B hRB_side hRB_leaf hP1 hQ1
  dsimp only at hpeel
  have hkmul : k * (k - m + R_B.card + 2) = 12 * (R_B.card + 2) := by
    have h0 : k - m = 0 := by omega
    rw [h0, hk12]; simp
  rw [hkmul, hP_eq, hQ_eq] at hpeel
  have hbound := harith.2.2.2.2 R_B.card R_A.card hlT_le hlF_le hR_sum
  omega

/-! ### Structural classification of all 8-vertex trees with `3 ≤ r₀ ≤ 4` leaves -/

/-- Helper: given a `Finset W` of card `3`, extract 3 distinct elements covering it. -/
private lemma card_eq_three {W : Type*} [DecidableEq W] {s : Finset W} (h : s.card = 3) :
    ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h2 : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, hbc, heq⟩ := Finset.card_eq_two.mp h2
  have hba : b ≠ a := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_self b {c})).1
  have hca : c ≠ a := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).1
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_⟩
  rw [← Finset.insert_erase ha, heq]

/-- Helper: given a `Finset W` of card `4`, extract 4 distinct elements covering it. -/
private lemma card_eq_four {W : Type*} [DecidableEq W] {s : Finset W} (h : s.card = 4) :
    ∃ a b c d : W, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := card_eq_three h3
  have hba : b ≠ a := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_self b {c, d})).1
  have hca : c ≠ a := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self c {d}))).1
  have hda : d ≠ a := (Finset.mem_erase.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).1
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd, ?_⟩
  rw [← Finset.insert_erase ha, heq]

/-- Fast explicit 8-tuple function `Fin 8 → W` avoiding `Matrix.cons` `whnf` blowup. -/
def vec8 {W : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : W) : Fin 8 → W
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨7, _⟩ => a7

lemma vec8_injective {W : Type*} {a0 a1 a2 a3 a4 a5 a6 a7 : W}
    (h : ([a0, a1, a2, a3, a4, a5, a6, a7] : List W).Nodup) :
    Function.Injective (vec8 a0 a1 a2 a3 a4 a5 a6 a7) := by
  intro i j hij
  have hget : [a0, a1, a2, a3, a4, a5, a6, a7][i.1] = [a0, a1, a2, a3, a4, a5, a6, a7][j.1] := by
    fin_cases i <;> fin_cases j <;> exact hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp hget)

/-- Helper: build an `Order8Tag` isomorphism from a 3-branch spider decomposition of an 8-vertex tree
    with sorted branch lengths `1 ≤ a ≤ b ≤ d`, `a + b + d = 7`. -/
private lemma spider3_iso_of_paths {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    {a b d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hsum : a + b + d = 7)
    (q₁ : Fin (a + 1) → W) (q₂ : Fin (b + 1) → W) (q₃ : Fin (d + 1) → W)
    (hq₁_inj : Function.Injective q₁) (hq₂_inj : Function.Injective q₂) (hq₃_inj : Function.Injective q₃)
    (h012 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = q₂ ⟨0, Nat.zero_lt_succ _⟩) (h013 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = q₃ ⟨0, Nat.zero_lt_succ _⟩)
    (hd12 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (hd13 : ∀ i l, 0 < i.1 → 0 < l.1 → q₁ i ≠ q₃ l)
    (hd23 : ∀ j l, 0 < j.1 → 0 < l.1 → q₂ j ≠ q₃ l)
    (ha₁ : ∀ t : Fin a, T₀.Adj (q₁ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₁ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (ha₂ : ∀ t : Fin b, T₀.Adj (q₂ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₂ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (ha₃ : ∀ t : Fin d, T₀.Adj (q₃ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₃ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩)) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  have hcases : (a = 1 ∧ b = 1 ∧ d = 5) ∨ (a = 1 ∧ b = 2 ∧ d = 4) ∨
      (a = 1 ∧ b = 3 ∧ d = 3) ∨ (a = 2 ∧ b = 2 ∧ d = 3) := by
    by_cases h : b = 1
    · left; omega
    right
    by_cases h' : a = 2
    · right; right; omega
    by_cases h'' : b = 2
    · left; omega
    right; left; omega
  have hne01 : ∀ i : Fin (a + 1), 0 < i.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₁ i := fun i hi h => by
    have := congrArg Fin.val (hq₁_inj h); dsimp at this; omega
  have hne02 : ∀ j : Fin (b + 1), 0 < j.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₂ j := fun j hj h => by
    rw [h012] at h; have := congrArg Fin.val (hq₂_inj h); dsimp at this; omega
  have hne03 : ∀ l : Fin (d + 1), 0 < l.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₃ l := fun l hl h => by
    rw [h013] at h; have := congrArg Fin.val (hq₃_inj h); dsimp at this; omega
  have hq1_ne : ∀ i j : Fin (a + 1), i.1 ≠ j.1 → q₁ i ≠ q₁ j := fun i j hne h => hne (congrArg Fin.val (hq₁_inj h))
  have hq2_ne : ∀ i j : Fin (b + 1), i.1 ≠ j.1 → q₂ i ≠ q₂ j := fun i j hne h => hne (congrArg Fin.val (hq₂_inj h))
  have hq3_ne : ∀ i j : Fin (d + 1), i.1 ≠ j.1 → q₃ i ≠ q₃ j := fun i j hne h => hne (congrArg Fin.val (hq₃_inj h))
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · let g := vec8 (q₁ 0) (q₁ 1) (q₂ 1) (q₃ 1) (q₃ 2) (q₃ 3) (q₃ 4) (q₃ 5)
    refine ⟨.S115, ⟨iso_of_tree_edge_cover hT₀ hW8 .S115 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne02 _ (by decide), hne03 _ (by decide), hne03 _ (by decide),
              hne03 _ (by decide), hne03 _ (by decide), hne03 _ (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide),
         hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide),
         hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide), hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩, hq3_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S115, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · exact ha₃ 1
      · exact ha₃ 2
      · exact ha₃ 3
      · exact ha₃ 4
  · let g := vec8 (q₁ 0) (q₁ 1) (q₂ 1) (q₂ 2) (q₃ 1) (q₃ 2) (q₃ 3) (q₃ 4)
    refine ⟨.S124, ⟨iso_of_tree_edge_cover hT₀ hW8 .S124 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne02 _ (by decide), hne02 _ (by decide), hne03 _ (by decide),
              hne03 _ (by decide), hne03 _ (by decide), hne03 _ (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd12 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide),
         hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide)⟩,
        ⟨hq2_ne _ _ (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide),
         hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide),
         hd23 _ _ (by decide) (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩, hq3_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S124, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · exact ha₂ 1
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · exact ha₃ 1
      · exact ha₃ 2
      · exact ha₃ 3
  · let g := vec8 (q₁ 0) (q₁ 1) (q₂ 1) (q₂ 2) (q₂ 3) (q₃ 1) (q₃ 2) (q₃ 3)
    refine ⟨.S133, ⟨iso_of_tree_edge_cover hT₀ hW8 .S133 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne02 _ (by decide), hne02 _ (by decide), hne02 _ (by decide),
              hne03 _ (by decide), hne03 _ (by decide), hne03 _ (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd12 _ _ (by decide) (by decide), hd12 _ _ (by decide) (by decide),
         hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide)⟩,
        ⟨hq2_ne _ _ (by decide), hq2_ne _ _ (by decide), hd23 _ _ (by decide) (by decide),
         hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide)⟩,
        ⟨hq2_ne _ _ (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide),
         hd23 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩, hq3_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S133, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · exact ha₂ 1
      · exact ha₂ 2
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · exact ha₃ 1
      · exact ha₃ 2
  · let g := vec8 (q₁ 0) (q₁ 1) (q₁ 2) (q₂ 1) (q₂ 2) (q₃ 1) (q₃ 2) (q₃ 3)
    refine ⟨.S223, ⟨iso_of_tree_edge_cover hT₀ hW8 .S223 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne01 _ (by decide), hne02 _ (by decide), hne02 _ (by decide),
              hne03 _ (by decide), hne03 _ (by decide), hne03 _ (by decide)⟩,
        ⟨hq1_ne _ _ (by decide), hd12 _ _ (by decide) (by decide), hd12 _ _ (by decide) (by decide),
         hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd12 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide),
         hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide)⟩,
        ⟨hq2_ne _ _ (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide),
         hd23 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hq3_ne _ _ (by decide)⟩, hq3_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S223, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · exact ha₁ 1
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · exact ha₂ 1
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · exact ha₃ 1
      · exact ha₃ 2

set_option maxHeartbeats 400000 in
/-- Helper: build an `Order8Tag` isomorphism from a 4-branch spider decomposition of an 8-vertex tree
    with sorted branch lengths `1 ≤ a ≤ b ≤ d ≤ e`, `a + b + d + e = 7`. -/
private lemma spider4_iso_of_paths {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    {a b d e : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) (hsum : a + b + d + e = 7)
    (q₁ : Fin (a + 1) → W) (q₂ : Fin (b + 1) → W) (q₃ : Fin (d + 1) → W) (q₄ : Fin (e + 1) → W)
    (hq₁_inj : Function.Injective q₁) (hq₂_inj : Function.Injective q₂)
    (hq₃_inj : Function.Injective q₃) (hq₄_inj : Function.Injective q₄)
    (h012 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = q₂ ⟨0, Nat.zero_lt_succ _⟩)
    (h013 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = q₃ ⟨0, Nat.zero_lt_succ _⟩)
    (h014 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = q₄ ⟨0, Nat.zero_lt_succ _⟩)
    (hd12 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (hd13 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ q₃ j)
    (hd14 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ q₄ j)
    (hd23 : ∀ i j, 0 < i.1 → 0 < j.1 → q₂ i ≠ q₃ j)
    (hd24 : ∀ i j, 0 < i.1 → 0 < j.1 → q₂ i ≠ q₄ j)
    (hd34 : ∀ i j, 0 < i.1 → 0 < j.1 → q₃ i ≠ q₄ j)
    (ha₁ : ∀ t : Fin a, T₀.Adj (q₁ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₁ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (ha₂ : ∀ t : Fin b, T₀.Adj (q₂ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₂ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (ha₃ : ∀ t : Fin d, T₀.Adj (q₃ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₃ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (ha₄ : ∀ t : Fin e, T₀.Adj (q₄ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₄ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩)) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  have hcases : (a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 4) ∨ (a = 1 ∧ b = 1 ∧ d = 2 ∧ e = 3) ∨
      (a = 1 ∧ b = 2 ∧ d = 2 ∧ e = 2) := by
    by_cases h : d = 1
    · left; omega
    right
    by_cases h' : b = 1
    · left; omega
    right; omega
  have hne01 : ∀ i : Fin (a + 1), 0 < i.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₁ i := fun i hi h => by
    have := congrArg Fin.val (hq₁_inj h); dsimp at this; omega
  have hne02 : ∀ j : Fin (b + 1), 0 < j.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₂ j := fun j hj h => by
    rw [h012] at h; have := congrArg Fin.val (hq₂_inj h); dsimp at this; omega
  have hne03 : ∀ l : Fin (d + 1), 0 < l.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₃ l := fun l hl h => by
    rw [h013] at h; have := congrArg Fin.val (hq₃_inj h); dsimp at this; omega
  have hne04 : ∀ r : Fin (e + 1), 0 < r.1 → q₁ ⟨0, Nat.zero_lt_succ _⟩ ≠ q₄ r := fun r hr h => by
    rw [h014] at h; have := congrArg Fin.val (hq₄_inj h); dsimp at this; omega
  have hq2_ne : ∀ i j : Fin (b + 1), i.1 ≠ j.1 → q₂ i ≠ q₂ j := fun i j hne h => hne (congrArg Fin.val (hq₂_inj h))
  have hq3_ne : ∀ i j : Fin (d + 1), i.1 ≠ j.1 → q₃ i ≠ q₃ j := fun i j hne h => hne (congrArg Fin.val (hq₃_inj h))
  have hq4_ne : ∀ i j : Fin (e + 1), i.1 ≠ j.1 → q₄ i ≠ q₄ j := fun i j hne h => hne (congrArg Fin.val (hq₄_inj h))
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · let g := vec8 (q₁ 0) (q₁ 1) (q₂ 1) (q₃ 1) (q₄ 1) (q₄ 2) (q₄ 3) (q₄ 4)
    refine ⟨.S1114, ⟨iso_of_tree_edge_cover hT₀ hW8 .S1114 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne02 _ (by decide), hne03 _ (by decide), hne04 _ (by decide),
              hne04 _ (by decide), hne04 _ (by decide), hne04 _ (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide),
         hd14 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide),
         hd24 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide)⟩,
        ⟨hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide),
         hd34 _ _ (by decide) (by decide)⟩,
        ⟨hq4_ne _ _ (by decide), hq4_ne _ _ (by decide), hq4_ne _ _ (by decide)⟩,
        ⟨hq4_ne _ _ (by decide), hq4_ne _ _ (by decide)⟩, hq4_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S1114, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · have h := ha₄ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h014] at h
      · exact ha₄ 1
      · exact ha₄ 2
      · exact ha₄ 3
  · let g := vec8 (q₁ 0) (q₁ 1) (q₂ 1) (q₃ 1) (q₃ 2) (q₄ 1) (q₄ 2) (q₄ 3)
    refine ⟨.S1123, ⟨iso_of_tree_edge_cover hT₀ hW8 .S1123 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne02 _ (by decide), hne03 _ (by decide), hne03 _ (by decide),
              hne04 _ (by decide), hne04 _ (by decide), hne04 _ (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide),
         hd14 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide),
         hd24 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide),
         hd34 _ _ (by decide) (by decide)⟩,
        ⟨hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide)⟩,
        ⟨hq4_ne _ _ (by decide), hq4_ne _ _ (by decide)⟩, hq4_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S1123, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · exact ha₃ 1
      · have h := ha₄ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h014] at h
      · exact ha₄ 1
      · exact ha₄ 2
  · let g := vec8 (q₁ 0) (q₁ 1) (q₂ 1) (q₂ 2) (q₃ 1) (q₃ 2) (q₄ 1) (q₄ 2)
    refine ⟨.S1222, ⟨iso_of_tree_edge_cover hT₀ hW8 .S1222 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne01 _ (by decide), hne02 _ (by decide), hne02 _ (by decide), hne03 _ (by decide),
              hne03 _ (by decide), hne04 _ (by decide), hne04 _ (by decide)⟩,
        ⟨hd12 _ _ (by decide) (by decide), hd12 _ _ (by decide) (by decide), hd13 _ _ (by decide) (by decide),
         hd13 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide), hd14 _ _ (by decide) (by decide)⟩,
        ⟨hq2_ne _ _ (by decide), hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide),
         hd24 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide)⟩,
        ⟨hd23 _ _ (by decide) (by decide), hd23 _ _ (by decide) (by decide), hd24 _ _ (by decide) (by decide),
         hd24 _ _ (by decide) (by decide)⟩,
        ⟨hq3_ne _ _ (by decide), hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide)⟩,
        ⟨hd34 _ _ (by decide) (by decide), hd34 _ _ (by decide) (by decide)⟩, hq4_ne _ _ (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_S1222, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha₁ 0
      · have h := ha₂ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h012] at h
      · exact ha₂ 1
      · have h := ha₃ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h013] at h
      · exact ha₃ 1
      · have h := ha₄ ⟨0, Nat.zero_lt_succ _⟩; rwa [← h014] at h
      · exact ha₄ 1

/-- Helper: given a vertex `c` whose branches are 3 distinct neighbors `v₁, v₂, v₃` (unordered)
    with all non-`c` vertices having degree `≤ 2`, classify `T₀` into `S115 | S124 | S133 | S223`. -/
private lemma classify_spider3_of_center {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    (c : W) (hc_deg : T₀.degree c = 3) (hother : ∀ x : W, x ≠ c → T₀.degree x ≤ 2) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  have hcard3 : (T₀.neighborFinset c).card = 3 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hnb⟩ := card_eq_three hcard3
  -- Helper: build the path for any neighbor `v` of `c`, and sort `(v₁, v₂, v₃)` by branch card!
  have of_sorted : ∀ (x₁ x₂ x₃ : W), x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      T₀.neighborFinset c = {x₁, x₂, x₃} →
      (branch T₀ c x₁).card ≤ (branch T₀ c x₂).card →
      (branch T₀ c x₂).card ≤ (branch T₀ c x₃).card →
      ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
    intro x₁ x₂ x₃ hx12 hx13 hx23 hnbx hle12 hle23
    have ha1 : T₀.Adj c x₁ := (SimpleGraph.mem_neighborFinset T₀ c x₁).mp (hnbx ▸ by simp)
    have ha2 : T₀.Adj c x₂ := (SimpleGraph.mem_neighborFinset T₀ c x₂).mp (hnbx ▸ by simp)
    have ha3 : T₀.Adj c x₃ := (SimpleGraph.mem_neighborFinset T₀ c x₃).mp (hnbx ▸ by simp)
    have hdeg_b : ∀ v, T₀.Adj c v → ∀ y ∈ branch T₀ c v, T₀.degree y ≤ 2 := fun v _ y hy =>
      hother y (fun hyc => by obtain ⟨p, hp⟩ := mem_branch_iff.mp hy; exact hp (hyc ▸ Walk.end_mem_support p))
    obtain ⟨q₁, hq₁_inj, hq₁0, _, hq₁_adj, hq₁_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₁ ha1 (hdeg_b x₁ ha1)
    obtain ⟨q₂, hq₂_inj, hq₂0, _, hq₂_adj, hq₂_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₂ ha2 (hdeg_b x₂ ha2)
    obtain ⟨q₃, hq₃_inj, hq₃0, _, hq₃_adj, hq₃_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₃ ha3 (hdeg_b x₃ ha3)
    have hsum := sum_card_treeBranch hT₀ c
    rw [hnbx, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_insert (by simp [hx23]),
        Finset.sum_singleton, hW8] at hsum
    have hpos1 : 1 ≤ (branch T₀ c x₁).card := Finset.card_pos.mpr ⟨x₁, mem_branch_iff.mpr ⟨Walk.nil, by simp [ha1.ne]⟩⟩
    exact spider3_iso_of_paths hT₀ hW8 hpos1 hle12 hle23 (by omega) q₁ q₂ q₃ hq₁_inj hq₂_inj hq₃_inj
      (hq₁0.trans hq₂0.symm) (hq₁0.trans hq₃0.symm)
      (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha1 ha2 hx12) (hq₁_in i hi) (h ▸ hq₂_in j hj))
      (fun i l hi hl h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha1 ha3 hx13) (hq₁_in i hi) (h ▸ hq₃_in l hl))
      (fun j l hj hl h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha2 ha3 hx23) (hq₂_in j hj) (h ▸ hq₃_in l hl))
      hq₁_adj hq₂_adj hq₃_adj
  set c₁ := (branch T₀ c v₁).card
  set c₂ := (branch T₀ c v₂).card
  set c₃ := (branch T₀ c v₃).card
  by_cases h1 : c₁ ≤ c₂
  · by_cases h2 : c₂ ≤ c₃
    · exact of_sorted v₁ v₂ v₃ h12 h13 h23 hnb h1 h2
    · by_cases h3 : c₁ ≤ c₃
      · exact of_sorted v₁ v₃ v₂ h13 h12 h23.symm (by rw [hnb]; ext x; simp; tauto) h3 (by omega)
      · exact of_sorted v₃ v₁ v₂ h13.symm h23.symm h12 (by rw [hnb]; ext x; simp; tauto) (by omega) h1
  · by_cases h2 : c₁ ≤ c₃
    · exact of_sorted v₂ v₁ v₃ h12.symm h23 h13 (by rw [hnb]; ext x; simp; tauto) (by omega) h2
    · by_cases h3 : c₂ ≤ c₃
      · exact of_sorted v₂ v₃ v₁ h23 h12.symm h13.symm (by rw [hnb]; ext x; simp; tauto) h3 (by omega)
      · exact of_sorted v₃ v₂ v₁ h23.symm h13.symm h12.symm (by rw [hnb]; ext x; simp; tauto) (by omega) (by omega)

/-- Helper: given a vertex `c` of degree 4 with all other vertices of degree `≤ 2`,
    classify `T₀` into `S1114 | S1123 | S1222`. -/
private lemma classify_spider4_of_center {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    (c : W) (hc_deg : T₀.degree c = 4) (hother : ∀ x : W, x ≠ c → T₀.degree x ≤ 2) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  have hcard4 : (T₀.neighborFinset c).card = 4 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  let f : W → ℕ := fun v => (branch T₀ c v).card
  let S0 : Finset W := T₀.neighborFinset c
  have hS0c : S0.card = 4 := hcard4
  obtain ⟨x₁, hx₁S0, hx₁min⟩ := Finset.exists_min_image S0 f (Finset.card_pos.mp (by omega))
  let S1 : Finset W := S0.erase x₁
  have hS1c : S1.card = 3 := by rw [Finset.card_erase_of_mem hx₁S0, hcard4]
  obtain ⟨x₂, hx₂S1, hx₂min⟩ := Finset.exists_min_image S1 f (Finset.card_pos.mp (by omega))
  let S2 : Finset W := S1.erase x₂
  have hS2c : S2.card = 2 := by rw [Finset.card_erase_of_mem hx₂S1, hS1c]
  obtain ⟨x₃, hx₃S2, hx₃min⟩ := Finset.exists_min_image S2 f (Finset.card_pos.mp (by omega))
  let S3 : Finset W := S2.erase x₃
  have hS3c : S3.card = 1 := by rw [Finset.card_erase_of_mem hx₃S2, hS2c]
  obtain ⟨x₄, hx₄_eq⟩ := Finset.card_eq_one.mp hS3c
  have hx₄S3 : x₄ ∈ S3 := hx₄_eq ▸ Finset.mem_singleton_self x₄
  have hx₂S0 : x₂ ∈ S0 := Finset.mem_of_mem_erase hx₂S1
  have hx₃S1 : x₃ ∈ S1 := Finset.mem_of_mem_erase hx₃S2
  have hx₃S0 : x₃ ∈ S0 := Finset.mem_of_mem_erase hx₃S1
  have hx₄S2 : x₄ ∈ S2 := Finset.mem_of_mem_erase hx₄S3
  have hx₄S1 : x₄ ∈ S1 := Finset.mem_of_mem_erase hx₄S2
  have hx₄S0 : x₄ ∈ S0 := Finset.mem_of_mem_erase hx₄S1
  have hx12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂S1).1.symm
  have hx13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃S1).1.symm
  have hx14 : x₁ ≠ x₄ := (Finset.mem_erase.mp hx₄S1).1.symm
  have hx23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃S2).1.symm
  have hx24 : x₂ ≠ x₄ := (Finset.mem_erase.mp hx₄S2).1.symm
  have hx34 : x₃ ≠ x₄ := (Finset.mem_erase.mp hx₄S3).1.symm
  have hnbx : T₀.neighborFinset c = {x₁, x₂, x₃, x₄} := by
    calc T₀.neighborFinset c = insert x₁ S1 := (Finset.insert_erase hx₁S0).symm
      _ = insert x₁ (insert x₂ S2) := by rw [Finset.insert_erase hx₂S1]
      _ = insert x₁ (insert x₂ (insert x₃ S3)) := by rw [Finset.insert_erase hx₃S2]
      _ = {x₁, x₂, x₃, x₄} := by rw [hx₄_eq]
  have hle12 : (branch T₀ c x₁).card ≤ (branch T₀ c x₂).card := hx₁min x₂ hx₂S0
  have hle23 : (branch T₀ c x₂).card ≤ (branch T₀ c x₃).card := hx₂min x₃ hx₃S1
  have hle34 : (branch T₀ c x₃).card ≤ (branch T₀ c x₄).card := hx₃min x₄ hx₄S2
  have ha1 : T₀.Adj c x₁ := (SimpleGraph.mem_neighborFinset T₀ c x₁).mp hx₁S0
  have ha2 : T₀.Adj c x₂ := (SimpleGraph.mem_neighborFinset T₀ c x₂).mp hx₂S0
  have ha3 : T₀.Adj c x₃ := (SimpleGraph.mem_neighborFinset T₀ c x₃).mp hx₃S0
  have ha4 : T₀.Adj c x₄ := (SimpleGraph.mem_neighborFinset T₀ c x₄).mp hx₄S0
  have hdeg_b : ∀ v, T₀.Adj c v → ∀ y ∈ branch T₀ c v, T₀.degree y ≤ 2 := fun v _ y hy =>
    hother y (fun hyc => by obtain ⟨p, hp⟩ := mem_branch_iff.mp hy; exact hp (hyc ▸ Walk.end_mem_support p))
  obtain ⟨q₁, hq₁_inj, hq₁0, _, hq₁_adj, hq₁_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₁ ha1 (hdeg_b x₁ ha1)
  obtain ⟨q₂, hq₂_inj, hq₂0, _, hq₂_adj, hq₂_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₂ ha2 (hdeg_b x₂ ha2)
  obtain ⟨q₃, hq₃_inj, hq₃0, _, hq₃_adj, hq₃_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₃ ha3 (hdeg_b x₃ ha3)
  obtain ⟨q₄, hq₄_inj, hq₄0, _, hq₄_adj, hq₄_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ c x₄ ha4 (hdeg_b x₄ ha4)
  have hsum := sum_card_treeBranch hT₀ c
  rw [hnbx, Finset.sum_insert (by simp [hx12, hx13, hx14]), Finset.sum_insert (by simp [hx23, hx24]),
      Finset.sum_insert (by simp [hx34]), Finset.sum_singleton, hW8] at hsum
  have hpos1 : 1 ≤ (branch T₀ c x₁).card := Finset.card_pos.mpr ⟨x₁, mem_branch_iff.mpr ⟨Walk.nil, by simp [ha1.ne]⟩⟩
  exact spider4_iso_of_paths hT₀ hW8 hpos1 hle12 hle23 hle34 (by omega)
    q₁ q₂ q₃ q₄ hq₁_inj hq₂_inj hq₃_inj hq₄_inj
    (hq₁0.trans hq₂0.symm) (hq₁0.trans hq₃0.symm) (hq₁0.trans hq₄0.symm)
    (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha1 ha2 hx12) (hq₁_in i hi) (h ▸ hq₂_in j hj))
    (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha1 ha3 hx13) (hq₁_in i hi) (h ▸ hq₃_in j hj))
    (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha1 ha4 hx14) (hq₁_in i hi) (h ▸ hq₄_in j hj))
    (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha2 ha3 hx23) (hq₂_in i hi) (h ▸ hq₃_in j hj))
    (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha2 ha4 hx24) (hq₂_in i hi) (h ▸ hq₄_in j hj))
    (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ ha3 ha4 hx34) (hq₃_in i hi) (h ▸ hq₄_in j hj))
    hq₁_adj hq₂_adj hq₃_adj hq₄_adj

/-- Helper: if `x` is adjacent to `y` and `T₀.degree x ≤ 2` (`y ≠ z`, `T₀.Adj x z`), then
    `branch T₀ y x = insert x (branch T₀ x z)`. -/
private lemma branch_step_of_deg2 {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) {y x z : W}
    (hyx : T₀.Adj y x) (hxz : T₀.Adj x z) (hyz : y ≠ z) (hdeg : T₀.degree x ≤ 2) :
    branch T₀ y x = insert x (branch T₀ x z) := by
  ext w; simp only [Finset.mem_insert, mem_branch_iff]
  constructor
  · rintro ⟨p, hp⟩
    by_cases hwx : w = x
    · exact Or.inl hwx
    · right
      have hno_y : y ∉ p.toPath.1.support := fun h => hp (Walk.support_toPath_subset_support p h)
      cases hpt : p.toPath.1 with
      | nil => exact absurd rfl hwx
      | @cons _ w1 _ hadj q =>
        have hw1y : w1 ≠ y := fun h => hno_y (by rw [hpt]; subst h; simp)
        have hw1z : w1 = z := by
          by_contra hne
          have hsub : ({y, z, w1} : Finset W) ⊆ T₀.neighborFinset x := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset T₀ x _).mpr hyx.symm
            · exact (SimpleGraph.mem_neighborFinset T₀ x _).mpr hxz
            · exact (SimpleGraph.mem_neighborFinset T₀ x _).mpr hadj
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hyz, hw1y.symm]),
              Finset.card_pair (Ne.symm hne), SimpleGraph.card_neighborFinset_eq_degree] at hle
          omega
        subst hw1z
        refine ⟨q, fun hx_in => ?_⟩
        have hpath := p.toPath.2; rw [hpt] at hpath
        exact (Walk.cons_isPath_iff hadj q).mp hpath |>.2 hx_in
  · rintro (rfl | ⟨p, hp⟩)
    · exact ⟨Walk.nil, by simp [hyx.ne]⟩
    · refine ⟨Walk.cons hxz p, fun hy_in => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hy_in
      rcases hy_in with rfl | hy_p
      · exact hyx.ne rfl
      · let p1 := p.takeUntil y hy_p
        have hp1_nox : x ∉ p1.support := fun hx => hp (Walk.support_takeUntil_subset_support p hy_p hx)
        have hnox : x ∉ p1.toPath.1.support := fun hx => hp1_nox (Walk.support_toPath_subset_support p1 hx)
        have hpA : (Walk.cons hxz p1.toPath.1).IsPath := Walk.IsPath.cons p1.toPath.2 hnox
        have hpB : (Walk.cons hyx.symm Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hyx.ne.symm])
        have heq := (hT₀.existsUnique_path x y).unique hpA hpB
        have hsup := congrArg Walk.support heq
        simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
        have hz_mem : z ∈ (p1.toPath.1).support := Walk.start_mem_support p1.toPath.1
        rw [hsup.2, List.mem_singleton] at hz_mem
        exact hyz hz_mem.symm

/-- Helper: if `T₀.neighborFinset v = {v₀, v₁, v₂}` (3 distinct neighbors), then
    `branch T₀ v₀ v = insert v (branch T₀ v v₁ ∪ branch T₀ v v₂)`. -/
private lemma branch_deg3_split {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) {v₀ v v₁ v₂ : W}
    (hv0v : T₀.Adj v₀ v) (hnb : T₀.neighborFinset v = {v₀, v₁, v₂})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) :
    branch T₀ v₀ v = insert v (branch T₀ v v₁ ∪ branch T₀ v v₂) := by
  have hv1 : T₀.Adj v v₁ := (SimpleGraph.mem_neighborFinset T₀ v v₁).mp (hnb ▸ by simp)
  have hv2 : T₀.Adj v v₂ := (SimpleGraph.mem_neighborFinset T₀ v v₂).mp (hnb ▸ by simp)
  ext w; simp only [Finset.mem_insert, Finset.mem_union, mem_branch_iff]
  constructor
  · rintro ⟨p, hp⟩
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have hno0 : v₀ ∉ p.toPath.1.support := fun h => hp (Walk.support_toPath_subset_support p h)
      cases hpt : p.toPath.1 with
      | nil => exact absurd rfl hwv
      | @cons _ w1 _ hadj q =>
        have hw1_mem : w1 ∈ ({v₀, v₁, v₂} : Finset W) := hnb ▸ (SimpleGraph.mem_neighborFinset T₀ v w1).mpr hadj
        have hw1_ne0 : w1 ≠ v₀ := fun h => hno0 (by rw [hpt]; subst h; simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_mem
        have hpath := p.toPath.2; rw [hpt] at hpath
        have hnov : v ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hpath |>.2
        rcases hw1_mem with rfl | rfl | rfl
        · exact absurd rfl hw1_ne0
        · exact Or.inl ⟨q, hnov⟩
        · exact Or.inr ⟨q, hnov⟩
  · rintro (rfl | ⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨Walk.nil, by simp [hv0v.ne]⟩
    · refine ⟨Walk.cons hv1 p, fun h0_in => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at h0_in
      rcases h0_in with rfl | h0_p
      · exact hv0v.ne rfl
      · let p1 := p.takeUntil v₀ h0_p
        have hnov : v ∉ p1.toPath.1.support := fun h => hp (Walk.support_takeUntil_subset_support p h0_p (Walk.support_toPath_subset_support p1 h))
        have heq := (hT₀.existsUnique_path v v₀).unique
          (Walk.IsPath.cons (h := hv1) p1.toPath.2 hnov)
          (Walk.IsPath.cons (h := hv0v.symm) Walk.IsPath.nil (by simp [hv0v.ne.symm]))
        have hsup := congrArg Walk.support heq
        simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
        have hmem : v₁ ∈ (p1.toPath.1).support := Walk.start_mem_support p1.toPath.1
        rw [hsup.2, List.mem_singleton] at hmem; exact h01 hmem.symm
    · refine ⟨Walk.cons hv2 p, fun h0_in => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at h0_in
      rcases h0_in with rfl | h0_p
      · exact hv0v.ne rfl
      · let p1 := p.takeUntil v₀ h0_p
        have hnov : v ∉ p1.toPath.1.support := fun h => hp (Walk.support_takeUntil_subset_support p h0_p (Walk.support_toPath_subset_support p1 h))
        have heq := (hT₀.existsUnique_path v v₀).unique
          (Walk.IsPath.cons (h := hv2) p1.toPath.2 hnov)
          (Walk.IsPath.cons (h := hv0v.symm) Walk.IsPath.nil (by simp [hv0v.ne.symm]))
        have hsup := congrArg Walk.support heq
        simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
        have hmem : v₂ ∈ (p1.toPath.1).support := Walk.start_mem_support p1.toPath.1
        rw [hsup.2, List.mem_singleton] at hmem; exact h02 hmem.symm

/-- Helper for all 5 Length-1 double-branch cases (`u ~ v`), parameterized by `(x, y)`. -/
private lemma double_len1_iso {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    {x y : W} {c₁ c₂ d₁ d₂ : ℕ}
    (hxy : T₀.Adj x y) (hc1 : 1 ≤ c₁) (hc12 : c₁ ≤ c₂) (hd1 : 1 ≤ d₁) (hd12 : d₁ ≤ d₂)
    (hsum6 : c₁ + c₂ + d₁ + d₂ = 6) (hge : d₁ + d₂ ≤ c₁ + c₂)
    (q₁ : Fin (c₁ + 1) → W) (q₂ : Fin (c₂ + 1) → W) (s₁ : Fin (d₁ + 1) → W) (s₂ : Fin (d₂ + 1) → W)
    (hq1i : Function.Injective q₁) (hq2i : Function.Injective q₂)
    (hs1i : Function.Injective s₁) (hs2i : Function.Injective s₂)
    (hq10 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = x) (hq20 : q₂ ⟨0, Nat.zero_lt_succ _⟩ = x)
    (hs10 : s₁ ⟨0, Nat.zero_lt_succ _⟩ = y) (hs20 : s₂ ⟨0, Nat.zero_lt_succ _⟩ = y)
    (hq12 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (hs12 : ∀ i j, 0 < i.1 → 0 < j.1 → s₁ i ≠ s₂ j)
    (hq1y : ∀ i, 0 < i.1 → q₁ i ≠ y) (hq2y : ∀ i, 0 < i.1 → q₂ i ≠ y)
    (hxs1 : ∀ i, 0 < i.1 → x ≠ s₁ i) (hxs2 : ∀ i, 0 < i.1 → x ≠ s₂ i)
    (hq1s1 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ s₁ j)
    (hq1s2 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ s₂ j)
    (hq2s1 : ∀ i j, 0 < i.1 → 0 < j.1 → q₂ i ≠ s₁ j)
    (hq2s2 : ∀ i j, 0 < i.1 → 0 < j.1 → q₂ i ≠ s₂ j)
    (haq1 : ∀ t : Fin c₁, T₀.Adj (q₁ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₁ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (haq2 : ∀ t : Fin c₂, T₀.Adj (q₂ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₂ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (has1 : ∀ t : Fin d₁, T₀.Adj (s₁ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (s₁ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (has2 : ∀ t : Fin d₂, T₀.Adj (s₂ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (s₂ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩)) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  have hxq1 : ∀ i : Fin (c₁ + 1), 0 < i.1 → x ≠ q₁ i := fun i hi h => by
    rw [← hq10] at h; have := congrArg Fin.val (hq1i h); dsimp at this; omega
  have hxq2 : ∀ i : Fin (c₂ + 1), 0 < i.1 → x ≠ q₂ i := fun i hi h => by
    rw [← hq20] at h; have := congrArg Fin.val (hq2i h); dsimp at this; omega
  have hys1 : ∀ i : Fin (d₁ + 1), 0 < i.1 → y ≠ s₁ i := fun i hi h => by
    rw [← hs10] at h; have := congrArg Fin.val (hs1i h); dsimp at this; omega
  have hys2 : ∀ i : Fin (d₂ + 1), 0 < i.1 → y ≠ s₂ i := fun i hi h => by
    rw [← hs20] at h; have := congrArg Fin.val (hs2i h); dsimp at this; omega
  have hq1_ne : ∀ i j : Fin (c₁ + 1), i.1 ≠ j.1 → q₁ i ≠ q₁ j := fun i j hne h => hne (congrArg Fin.val (hq1i h))
  have hq2_ne : ∀ i j : Fin (c₂ + 1), i.1 ≠ j.1 → q₂ i ≠ q₂ j := fun i j hne h => hne (congrArg Fin.val (hq2i h))
  have hs2_ne : ∀ i j : Fin (d₂ + 1), i.1 ≠ j.1 → s₂ i ≠ s₂ j := fun i j hne h => hne (congrArg Fin.val (hs2i h))
  have h3 : (c₁ = 1 ∧ c₂ = 3 ∧ d₁ = 1 ∧ d₂ = 1) ∨
            (c₁ = 1 ∧ c₂ = 2 ∧ d₁ = 1 ∧ d₂ = 2) ∨
            (c₁ = 2 ∧ c₂ = 2 ∧ d₁ = 1 ∧ d₂ = 1) := by
    by_cases h : c₂ = 3
    · left; omega
    right
    by_cases h' : c₁ = 1
    · left; omega
    right; omega
  rcases h3 with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;> subst c₁ c₂ d₁ d₂
  · let g := vec8 (s₁ 1) y x (q₂ 1) (q₂ 2) (q₂ 3) (s₂ 1) (q₁ 1)
    refine ⟨.D12, ⟨iso_of_tree_edge_cover hT₀ hW8 .D12 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(hys1 _ (by decide)).symm, (hxs1 _ (by decide)).symm, (hq2s1 _ _ (by decide) (by decide)).symm,
              (hq2s1 _ _ (by decide) (by decide)).symm, (hq2s1 _ _ (by decide) (by decide)).symm,
              hs12 _ _ (by decide) (by decide), (hq1s1 _ _ (by decide) (by decide)).symm⟩,
        ⟨hxy.ne.symm, (hq2y _ (by decide)).symm, (hq2y _ (by decide)).symm, (hq2y _ (by decide)).symm,
         hys2 _ (by decide), (hq1y _ (by decide)).symm⟩,
        ⟨hxq2 _ (by decide), hxq2 _ (by decide), hxq2 _ (by decide), hxs2 _ (by decide), hxq1 _ (by decide)⟩,
        ⟨hq2_ne _ _ (by decide), hq2_ne _ _ (by decide), hq2s2 _ _ (by decide) (by decide), (hq12 _ _ (by decide) (by decide)).symm⟩,
        ⟨hq2_ne _ _ (by decide), hq2s2 _ _ (by decide) (by decide), (hq12 _ _ (by decide) (by decide)).symm⟩,
        ⟨hq2s2 _ _ (by decide) (by decide), (hq12 _ _ (by decide) (by decide)).symm⟩,
        (hq1s2 _ _ (by decide) (by decide)).symm⟩
    · intro p hp; simp only [Order8Tag.edges, edges_D12, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := (has1 ⟨0, Nat.zero_lt_succ _⟩).symm; rwa [hs10] at h
      · exact hxy.symm
      · have h := haq2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq20] at h
      · exact haq2 1
      · exact haq2 2
      · have h := has2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hs20] at h
      · have h := haq1 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq10] at h
  · let g := vec8 (q₂ 2) (q₂ 1) x y (s₂ 1) (s₂ 2) (q₁ 1) (s₁ 1)
    refine ⟨.D23, ⟨iso_of_tree_edge_cover hT₀ hW8 .D23 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hq2_ne _ _ (by decide), (hxq2 _ (by decide)).symm, hq2y _ (by decide),
              hq2s2 _ _ (by decide) (by decide), hq2s2 _ _ (by decide) (by decide),
              (hq12 _ _ (by decide) (by decide)).symm, hq2s1 _ _ (by decide) (by decide)⟩,
        ⟨(hxq2 _ (by decide)).symm, hq2y _ (by decide), hq2s2 _ _ (by decide) (by decide),
         hq2s2 _ _ (by decide) (by decide), (hq12 _ _ (by decide) (by decide)).symm, hq2s1 _ _ (by decide) (by decide)⟩,
        ⟨hxy.ne, hxs2 _ (by decide), hxs2 _ (by decide), hxq1 _ (by decide), hxs1 _ (by decide)⟩,
        ⟨hys2 _ (by decide), hys2 _ (by decide), (hq1y _ (by decide)).symm, hys1 _ (by decide)⟩,
        ⟨hs2_ne _ _ (by decide), (hq1s2 _ _ (by decide) (by decide)).symm, (hs12 _ _ (by decide) (by decide)).symm⟩,
        ⟨(hq1s2 _ _ (by decide) (by decide)).symm, (hs12 _ _ (by decide) (by decide)).symm⟩,
        hq1s1 _ _ (by decide) (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_D23, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (haq2 1).symm
      · have h := (haq2 ⟨0, Nat.zero_lt_succ _⟩).symm; rwa [hq20] at h
      · exact hxy
      · have h := has2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hs20] at h
      · exact has2 1
      · have h := haq1 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq10] at h
      · have h := has1 ⟨0, Nat.zero_lt_succ _⟩; rwa [hs10] at h
  · let g := vec8 x y (q₁ 1) (q₂ 1) (s₁ 1) (s₂ 1) (q₁ 2) (q₂ 2)
    refine ⟨.T13, ⟨iso_of_tree_edge_cover hT₀ hW8 .T13 g (vec8_injective ?_) ?_⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hxy.ne, hxq1 _ (by decide), hxq2 _ (by decide), hxs1 _ (by decide),
              hxs2 _ (by decide), hxq1 _ (by decide), hxq2 _ (by decide)⟩,
        ⟨(hq1y _ (by decide)).symm, (hq2y _ (by decide)).symm, hys1 _ (by decide),
         hys2 _ (by decide), (hq1y _ (by decide)).symm, (hq2y _ (by decide)).symm⟩,
        ⟨hq12 _ _ (by decide) (by decide), hq1s1 _ _ (by decide) (by decide), hq1s2 _ _ (by decide) (by decide),
         hq1_ne _ _ (by decide), hq12 _ _ (by decide) (by decide)⟩,
        ⟨hq2s1 _ _ (by decide) (by decide), hq2s2 _ _ (by decide) (by decide),
         (hq12 _ _ (by decide) (by decide)).symm, hq2_ne _ _ (by decide)⟩,
        ⟨hs12 _ _ (by decide) (by decide), (hq1s1 _ _ (by decide) (by decide)).symm, (hq2s1 _ _ (by decide) (by decide)).symm⟩,
        ⟨(hq1s2 _ _ (by decide) (by decide)).symm, (hq2s2 _ _ (by decide) (by decide)).symm⟩,
        hq12 _ _ (by decide) (by decide)⟩
    · intro p hp; simp only [Order8Tag.edges, edges_T13, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hxy
      · have h := haq1 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq10] at h
      · exact haq1 1
      · have h := haq2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq20] at h
      · exact haq2 1
      · have h := has1 ⟨0, Nat.zero_lt_succ _⟩; rwa [hs10] at h
      · have h := has2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hs20] at h

set_option maxHeartbeats 600000 in
/-- Helper for Length-2 double-branch case (`u - w1 - v` → `D13`). -/
private lemma double_len2_iso {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    {w1 x y : W} {c₁ c₂ d₁ d₂ : ℕ}
    (hxw : T₀.Adj x w1) (hwy : T₀.Adj w1 y) (hxy : x ≠ y)
    (hc1 : c₁ = 1) (hc2 : c₂ = 2) (hd1 : d₁ = 1) (hd2 : d₂ = 1)
    (q₁ : Fin (c₁ + 1) → W) (q₂ : Fin (c₂ + 1) → W) (s₁ : Fin (d₁ + 1) → W) (s₂ : Fin (d₂ + 1) → W)
    (hq1i : Function.Injective q₁) (hq2i : Function.Injective q₂)
    (hs1i : Function.Injective s₁) (hs2i : Function.Injective s₂)
    (hq10 : q₁ ⟨0, Nat.zero_lt_succ _⟩ = x) (hq20 : q₂ ⟨0, Nat.zero_lt_succ _⟩ = x)
    (hs10 : s₁ ⟨0, Nat.zero_lt_succ _⟩ = y) (hs20 : s₂ ⟨0, Nat.zero_lt_succ _⟩ = y)
    (hq12 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (hs12 : ∀ i j, 0 < i.1 → 0 < j.1 → s₁ i ≠ s₂ j)
    (hq1w : ∀ i, 0 < i.1 → q₁ i ≠ w1) (hq2w : ∀ i, 0 < i.1 → q₂ i ≠ w1)
    (hq1y : ∀ i, 0 < i.1 → q₁ i ≠ y) (hq2y : ∀ i, 0 < i.1 → q₂ i ≠ y)
    (hxs1 : ∀ i, 0 < i.1 → x ≠ s₁ i) (hxs2 : ∀ i, 0 < i.1 → x ≠ s₂ i)
    (hws1 : ∀ i, 0 < i.1 → w1 ≠ s₁ i) (hws2 : ∀ i, 0 < i.1 → w1 ≠ s₂ i)
    (hq1s1 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ s₁ j)
    (hq1s2 : ∀ i j, 0 < i.1 → 0 < j.1 → q₁ i ≠ s₂ j)
    (hq2s1 : ∀ i j, 0 < i.1 → 0 < j.1 → q₂ i ≠ s₁ j)
    (hq2s2 : ∀ i j, 0 < i.1 → 0 < j.1 → q₂ i ≠ s₂ j)
    (haq1 : ∀ t : Fin c₁, T₀.Adj (q₁ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₁ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (haq2 : ∀ t : Fin c₂, T₀.Adj (q₂ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (q₂ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (has1 : ∀ t : Fin d₁, T₀.Adj (s₁ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (s₁ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩))
    (has2 : ∀ t : Fin d₂, T₀.Adj (s₂ ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩) (s₂ ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩)) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  subst hc1; subst hc2; subst hd1; subst hd2
  have hxq1 : ∀ i : Fin 2, 0 < i.1 → x ≠ q₁ i := fun i hi h => by
    rw [← hq10] at h; have := congrArg Fin.val (hq1i h); dsimp at this; omega
  have hxq2 : ∀ i : Fin 3, 0 < i.1 → x ≠ q₂ i := fun i hi h => by
    rw [← hq20] at h; have := congrArg Fin.val (hq2i h); dsimp at this; omega
  have hys1 : ∀ i : Fin 2, 0 < i.1 → y ≠ s₁ i := fun i hi h => by
    rw [← hs10] at h; have := congrArg Fin.val (hs1i h); dsimp at this; omega
  have hys2 : ∀ i : Fin 2, 0 < i.1 → y ≠ s₂ i := fun i hi h => by
    rw [← hs20] at h; have := congrArg Fin.val (hs2i h); dsimp at this; omega
  have hq2_ne : ∀ i j : Fin 3, i.1 ≠ j.1 → q₂ i ≠ q₂ j := fun i j hne h => hne (congrArg Fin.val (hq2i h))
  let g := vec8 (s₁ 1) y w1 x (q₂ 1) (q₂ 2) (s₂ 1) (q₁ 1)
  refine ⟨.D13, ⟨iso_of_tree_edge_cover hT₀ hW8 .D13 g (vec8_injective ?_) ?_⟩⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨(hys1 _ (by decide)).symm, (hws1 _ (by decide)).symm, (hxs1 _ (by decide)).symm,
            (hq2s1 _ _ (by decide) (by decide)).symm, (hq2s1 _ _ (by decide) (by decide)).symm,
            hs12 _ _ (by decide) (by decide), (hq1s1 _ _ (by decide) (by decide)).symm⟩,
      ⟨hwy.ne.symm, hxy.symm, (hq2y _ (by decide)).symm, (hq2y _ (by decide)).symm,
       hys2 _ (by decide), (hq1y _ (by decide)).symm⟩,
      ⟨hxw.ne.symm, (hq2w _ (by decide)).symm, (hq2w _ (by decide)).symm, hws2 _ (by decide), (hq1w _ (by decide)).symm⟩,
      ⟨hxq2 _ (by decide), hxq2 _ (by decide), hxs2 _ (by decide), hxq1 _ (by decide)⟩,
      ⟨hq2_ne _ _ (by decide), hq2s2 _ _ (by decide) (by decide), (hq12 _ _ (by decide) (by decide)).symm⟩,
      ⟨hq2s2 _ _ (by decide) (by decide), (hq12 _ _ (by decide) (by decide)).symm⟩,
      (hq1s2 _ _ (by decide) (by decide)).symm⟩
  · intro p hp; simp only [Order8Tag.edges, edges_D13, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := (has1 ⟨0, Nat.zero_lt_succ _⟩).symm; rwa [hs10] at h
    · exact hwy.symm
    · exact hxw.symm
    · have h := haq2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq20] at h
    · exact haq2 1
    · have h := has2 ⟨0, Nat.zero_lt_succ _⟩; rwa [hs20] at h
    · have h := haq1 ⟨0, Nat.zero_lt_succ _⟩; rwa [hq10] at h

set_option maxHeartbeats 300000 in
/-- Helper: given two distinct degree-3 vertices `u, v` and all other vertices of degree `≤ 2`,
    classify `T₀` into `D12 | D23 | D13 | D14 | T13`. -/
private lemma classify_double_of_two_deg3 {W : Type*} [Fintype W] [DecidableEq W]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (hW8 : Fintype.card W = 8)
    (u v : W) (huv : u ≠ v) (hu_deg : T₀.degree u = 3) (hv_deg : T₀.degree v = 3)
    (hother : ∀ x : W, x ≠ u → x ≠ v → T₀.degree x ≤ 2) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  obtain ⟨P, hP⟩ := (hT₀.existsUnique_path u v).exists
  -- Helper: extract the 2 off-path neighbors of `u` (or `v`) and their degree-≤2 paths!
  have extract_two : ∀ (x y x₀ : W), x ≠ y → T₀.degree x = 3 → T₀.Adj x x₀ →
      y ∈ branch T₀ x x₀ →
      (∀ z : W, z ≠ x → z ≠ y → T₀.degree z ≤ 2) →
      ∃ (z₁ z₂ : W), z₁ ≠ z₂ ∧ x₀ ≠ z₁ ∧ x₀ ≠ z₂ ∧ T₀.neighborFinset x = {x₀, z₁, z₂} ∧
        (branch T₀ x z₁).card ≤ (branch T₀ x z₂).card ∧
        T₀.Adj x z₁ ∧ T₀.Adj x z₂ ∧
        (∀ w ∈ branch T₀ x z₁, T₀.degree w ≤ 2) ∧ (∀ w ∈ branch T₀ x z₂, T₀.degree w ≤ 2) := by
    intro x y x₀ hxy hx_deg hxx0 hy_in hoth
    have hcard2 : ((T₀.neighborFinset x).erase x₀).card = 2 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T₀ x x₀).mpr hxx0),
          SimpleGraph.card_neighborFinset_eq_degree, hx_deg]
    obtain ⟨w₁, w₂, hw12, her⟩ := Finset.card_eq_two.mp hcard2
    have hnb_eq : T₀.neighborFinset x = {x₀, w₁, w₂} := by
      rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset T₀ x x₀).mpr hxx0), her]
    have hx01 : x₀ ≠ w₁ := (Finset.mem_erase.mp (her ▸ Finset.mem_insert_self w₁ {w₂})).1.symm
    have hx02 : x₀ ≠ w₂ := (Finset.mem_erase.mp (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).1.symm
    have hdeg_b : ∀ z, T₀.Adj x z → z ≠ x₀ → ∀ w ∈ branch T₀ x z, T₀.degree w ≤ 2 := fun z hxz hzne w hw =>
      hoth w
        (fun hwx => by obtain ⟨p, hp⟩ := mem_branch_iff.mp hw; exact hp (hwx ▸ Walk.end_mem_support p))
        (fun hwy => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hxx0 hxz hzne.symm) hy_in (hwy ▸ hw))
    have ha1 : T₀.Adj x w₁ := (SimpleGraph.mem_neighborFinset T₀ x w₁).mp (hnb_eq ▸ by simp)
    have ha2 : T₀.Adj x w₂ := (SimpleGraph.mem_neighborFinset T₀ x w₂).mp (hnb_eq ▸ by simp)
    by_cases hle : (branch T₀ x w₁).card ≤ (branch T₀ x w₂).card
    · exact ⟨w₁, w₂, hw12, hx01, hx02, hnb_eq, hle, ha1, ha2, hdeg_b w₁ ha1 hx01.symm, hdeg_b w₂ ha2 hx02.symm⟩
    · refine ⟨w₂, w₁, hw12.symm, hx02, hx01, ?_, by omega, ha2, ha1, hdeg_b w₂ ha2 hx02.symm, hdeg_b w₁ ha1 hx01.symm⟩
      rw [hnb_eq]; ext z; simp; tauto
  -- Case split on the unique path `P` from `u` to `v` (length `1`, `2`, `3`, or `≥ 4` impossible)!
  cases P with
  | nil => exact absurd rfl huv
  | @cons _ w1 _ h1 P1 =>
    have hP1 : P1.IsPath := (Walk.cons_isPath_iff h1 P1).mp hP |>.1
    have hu_not_P1 : u ∉ P1.support := (Walk.cons_isPath_iff h1 P1).mp hP |>.2
    have hv_in_uw1 : v ∈ branch T₀ u w1 := mem_branch_iff.mpr ⟨P1, hu_not_P1⟩
    obtain ⟨u₁, u₂, hu12, hw1u1, hw1u2, hnbu, hule, hau1, hau2, hdu1, hdu2⟩ :=
      extract_two u v w1 huv hu_deg h1 hv_in_uw1 hother
    obtain ⟨p₁, hp₁_inj, hp₁0, _, hp₁_adj, hp₁_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ u u₁ hau1 hdu1
    obtain ⟨p₂, hp₂_inj, hp₂0, _, hp₂_adj, hp₂_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ u u₂ hau2 hdu2
    have ha1_pos : 1 ≤ (branch T₀ u u₁).card := Finset.card_pos.mpr ⟨u₁, mem_branch_iff.mpr ⟨Walk.nil, by simp [hau1.ne]⟩⟩
    have ha2_pos : 1 ≤ (branch T₀ u u₂).card := Finset.card_pos.mpr ⟨u₂, mem_branch_iff.mpr ⟨Walk.nil, by simp [hau2.ne]⟩⟩
    have hsum_u := sum_card_treeBranch hT₀ u
    rw [hnbu, Finset.sum_insert (by simp [hw1u1, hw1u2]), Finset.sum_insert (by simp [hu12]),
        Finset.sum_singleton, hW8] at hsum_u
    cases P1 with
    | nil =>
      -- **Length 1: `u ~ v`!**
      have hu_in_vu : u ∈ branch T₀ v u := mem_branch_iff.mpr ⟨Walk.nil, by simp [h1.ne.symm]⟩
      obtain ⟨v₁, v₂, hv12, huv1, huv2, hnbv, hvle, hbv1, hbv2, hdv1, hdv2⟩ :=
        extract_two v u u huv.symm hv_deg h1.symm hu_in_vu (fun x hx1 hx2 => hother x hx2 hx1)
      obtain ⟨r₁, hr₁_inj, hr₁0, _, hr₁_adj, hr₁_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ v v₁ hbv1 hdv1
      obtain ⟨r₂, hr₂_inj, hr₂0, _, hr₂_adj, hr₂_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ v v₂ hbv2 hdv2
      have hb1_pos : 1 ≤ (branch T₀ v v₁).card := Finset.card_pos.mpr ⟨v₁, mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv1.ne]⟩⟩
      have hb2_pos : 1 ≤ (branch T₀ v v₂).card := Finset.card_pos.mpr ⟨v₂, mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv2.ne]⟩⟩
      have hsplit_uv := branch_deg3_split hT₀ h1 hnbv huv1 huv2
      have hv_not_b : v ∉ branch T₀ v v₁ ∪ branch T₀ v v₂ := by
        simp only [Finset.mem_union, mem_branch_iff, not_or, not_exists]
        exact ⟨fun p hp => hp (Walk.end_mem_support p), fun p hp => hp (Walk.end_mem_support p)⟩
      have hcard_uv : (branch T₀ u v).card = 1 + (branch T₀ v v₁).card + (branch T₀ v v₂).card := by
        rw [hsplit_uv, Finset.card_insert_of_notMem hv_not_b,
            Finset.card_union_of_disjoint (treeBranch_disjoint_of_ne hT₀ hbv1 hbv2 hv12)]; omega
      have h_uv_mem : ∀ z, z ∈ branch T₀ v v₁ ∨ z ∈ branch T₀ v v₂ → z ∈ branch T₀ u v := fun z hz =>
        hsplit_uv ▸ Finset.mem_insert_of_mem (Finset.mem_union.mpr hz)
      have hd_pr : ∀ (x y : W), (x ∈ branch T₀ u u₁ ∨ x ∈ branch T₀ u u₂) →
          (y = v ∨ y ∈ branch T₀ v v₁ ∨ y ∈ branch T₀ v v₂) → x ≠ y := fun x y hx hy hxy => by
        have hy' : y ∈ branch T₀ u v := by
          rcases hy with rfl | hy1 | hy2
          · exact hsplit_uv ▸ Finset.mem_insert_self y _
          · exact h_uv_mem y (Or.inl hy1)
          · exact h_uv_mem y (Or.inr hy2)
        rcases hx with hx1 | hx2
        · exact Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ h1 hau1 hw1u1) hy' (hxy ▸ hx1)
        · exact Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ h1 hau2 hw1u2) hy' (hxy ▸ hx2)
      have hne_ur : ∀ (y : W), (y ∈ branch T₀ v v₁ ∨ y ∈ branch T₀ v v₂) → u ≠ y := fun y hy heq => by
        have hy' := h_uv_mem y hy
        obtain ⟨p, hp⟩ := mem_branch_iff.mp (heq ▸ hy'); exact hp (Walk.end_mem_support p)
      by_cases hge : (branch T₀ v v₁).card + (branch T₀ v v₂).card ≤ (branch T₀ u u₁).card + (branch T₀ u u₂).card
      · exact double_len1_iso hT₀ hW8 h1 ha1_pos hule hb1_pos hvle (by omega) hge p₁ p₂ r₁ r₂
          hp₁_inj hp₂_inj hr₁_inj hr₂_inj hp₁0 hp₂0 hr₁0 hr₂0
          (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hau1 hau2 hu12) (hp₁_in i hi) (h ▸ hp₂_in j hj))
          (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hbv1 hbv2 hv12) (hr₁_in i hi) (h ▸ hr₂_in j hj))
          (fun i hi => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inl rfl))
          (fun i hi => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inl rfl))
          (fun i hi => hne_ur _ (Or.inl (hr₁_in i hi)))
          (fun i hi => hne_ur _ (Or.inr (hr₂_in i hi)))
          (fun i j hi hj => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inr (Or.inl (hr₁_in j hj))))
          (fun i j hi hj => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inr (Or.inr (hr₂_in j hj))))
          (fun i j hi hj => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inr (Or.inl (hr₁_in j hj))))
          (fun i j hi hj => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inr (Or.inr (hr₂_in j hj))))
          hp₁_adj hp₂_adj hr₁_adj hr₂_adj
      · exact double_len1_iso hT₀ hW8 h1.symm hb1_pos hvle ha1_pos hule (by omega) (by omega) r₁ r₂ p₁ p₂
          hr₁_inj hr₂_inj hp₁_inj hp₂_inj hr₁0 hr₂0 hp₁0 hp₂0
          (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hbv1 hbv2 hv12) (hr₁_in i hi) (h ▸ hr₂_in j hj))
          (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hau1 hau2 hu12) (hp₁_in i hi) (h ▸ hp₂_in j hj))
          (fun i hi => (hne_ur _ (Or.inl (hr₁_in i hi))).symm)
          (fun i hi => (hne_ur _ (Or.inr (hr₂_in i hi))).symm)
          (fun i hi => (hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inl rfl)).symm)
          (fun i hi => (hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inl rfl)).symm)
          (fun i j hi hj => (hd_pr _ _ (Or.inl (hp₁_in j hj)) (Or.inr (Or.inl (hr₁_in i hi)))).symm)
          (fun i j hi hj => (hd_pr _ _ (Or.inr (hp₂_in j hj)) (Or.inr (Or.inl (hr₁_in i hi)))).symm)
          (fun i j hi hj => (hd_pr _ _ (Or.inl (hp₁_in j hj)) (Or.inr (Or.inr (hr₂_in i hi)))).symm)
          (fun i j hi hj => (hd_pr _ _ (Or.inr (hp₂_in j hj)) (Or.inr (Or.inr (hr₂_in i hi)))).symm)
          hr₁_adj hr₂_adj hp₁_adj hp₂_adj
    | @cons _ w2 _ h2 P2 =>
      have hP2 : P2.IsPath := (Walk.cons_isPath_iff h2 P2).mp hP1 |>.1
      have hw1_not_P2 : w1 ∉ P2.support := (Walk.cons_isPath_iff h2 P2).mp hP1 |>.2
      have hu_ne_w1 : u ≠ w1 := h1.ne
      have hu_ne_w2 : u ≠ w2 := fun h => hu_not_P1 (by simp [h])
      have hw1_ne_v : w1 ≠ v := fun h => hw1_not_P2 (h ▸ Walk.end_mem_support P2)
      have hstep1 := branch_step_of_deg2 hT₀ h1 h2 hu_ne_w2 (hother w1 hu_ne_w1.symm hw1_ne_v)
      have hw1_not_b : w1 ∉ branch T₀ w1 w2 := fun h => by
        obtain ⟨p, hp⟩ := mem_branch_iff.mp h; exact hp (Walk.end_mem_support p)
      cases P2 with
      | nil =>
        -- **Length 2: `u - w1 - v` → `D13`!**
        have hu_in_vw1 : u ∈ branch T₀ v w1 :=
          mem_branch_iff.mpr ⟨Walk.cons h1.symm Walk.nil, by simp [h2.ne.symm, huv.symm]⟩
        obtain ⟨v₁, v₂, hv12, hw1v1, hw1v2, hnbv, hvle, hbv1, hbv2, hdv1, hdv2⟩ :=
          extract_two v u w1 huv.symm hv_deg h2.symm hu_in_vw1 (fun x hx1 hx2 => hother x hx2 hx1)
        obtain ⟨r₁, hr₁_inj, hr₁0, _, hr₁_adj, hr₁_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ v v₁ hbv1 hdv1
        obtain ⟨r₂, hr₂_inj, hr₂0, _, hr₂_adj, hr₂_in, _⟩ := treeBranch_is_path_of_deg_le2 hT₀ v v₂ hbv2 hdv2
        have hb1_pos : 1 ≤ (branch T₀ v v₁).card := Finset.card_pos.mpr ⟨v₁, mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv1.ne]⟩⟩
        have hb2_pos : 1 ≤ (branch T₀ v v₂).card := Finset.card_pos.mpr ⟨v₂, mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv2.ne]⟩⟩
        have hsplit_v := branch_deg3_split hT₀ h2 hnbv hw1v1 hw1v2
        have hv_not_b : v ∉ branch T₀ v v₁ ∪ branch T₀ v v₂ := by
          simp only [Finset.mem_union, mem_branch_iff, not_or, not_exists]
          exact ⟨fun p hp => hp (Walk.end_mem_support p), fun p hp => hp (Walk.end_mem_support p)⟩
        have hcard_uw1 : (branch T₀ u w1).card = 2 + (branch T₀ v v₁).card + (branch T₀ v v₂).card := by
          rw [hstep1, Finset.card_insert_of_notMem hw1_not_b, hsplit_v,
              Finset.card_insert_of_notMem hv_not_b,
              Finset.card_union_of_disjoint (treeBranch_disjoint_of_ne hT₀ hbv1 hbv2 hv12)]; omega
        have h_in_uw1 : ∀ y, (y = w1 ∨ y = v ∨ y ∈ branch T₀ v v₁ ∨ y ∈ branch T₀ v v₂) → y ∈ branch T₀ u w1 := by
          intro y hy; rw [hstep1, hsplit_v]
          rcases hy with rfl | rfl | hy1 | hy2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy1))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy2))
        have hd_pr : ∀ (x y : W), (x ∈ branch T₀ u u₁ ∨ x ∈ branch T₀ u u₂) →
            (y = w1 ∨ y = v ∨ y ∈ branch T₀ v v₁ ∨ y ∈ branch T₀ v v₂) → x ≠ y := fun x y hx hy hxy => by
          have hy' := h_in_uw1 y hy
          rcases hx with hx1 | hx2
          · exact Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ h1 hau1 hw1u1) hy' (hxy ▸ hx1)
          · exact Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ h1 hau2 hw1u2) hy' (hxy ▸ hx2)
        have hne_u_uw1 : ∀ y, y ∈ branch T₀ u w1 → u ≠ y := fun y hy heq => by
          obtain ⟨p, hp⟩ := mem_branch_iff.mp (heq ▸ hy); exact hp (Walk.end_mem_support p)
        have hne_w1_b : ∀ y, (y = v ∨ y ∈ branch T₀ v v₁ ∨ y ∈ branch T₀ v v₂) → w1 ≠ y := fun y hy heq => by
          have hy' : y ∈ branch T₀ w1 v := by
            rw [hsplit_v]; rcases hy with rfl | h1' | h2'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1')
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h2')
          exact hw1_not_b (heq ▸ hy')
        by_cases ha2_eq : (branch T₀ u u₂).card = 2
        · exact double_len2_iso hT₀ hW8 h1 h2 huv (by omega) ha2_eq (by omega) (by omega) p₁ p₂ r₁ r₂
            hp₁_inj hp₂_inj hr₁_inj hr₂_inj hp₁0 hp₂0 hr₁0 hr₂0
            (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hau1 hau2 hu12) (hp₁_in i hi) (h ▸ hp₂_in j hj))
            (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hbv1 hbv2 hv12) (hr₁_in i hi) (h ▸ hr₂_in j hj))
            (fun i hi => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inl rfl))
            (fun i hi => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inl rfl))
            (fun i hi => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inr (Or.inl rfl)))
            (fun i hi => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inr (Or.inl rfl)))
            (fun i hi => hne_u_uw1 _ (h_in_uw1 _ (Or.inr (Or.inr (Or.inl (hr₁_in i hi))))))
            (fun i hi => hne_u_uw1 _ (h_in_uw1 _ (Or.inr (Or.inr (Or.inr (hr₂_in i hi))))))
            (fun i hi => hne_w1_b _ (Or.inr (Or.inl (hr₁_in i hi))))
            (fun i hi => hne_w1_b _ (Or.inr (Or.inr (hr₂_in i hi))))
            (fun i j hi hj => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inr (Or.inr (Or.inl (hr₁_in j hj)))))
            (fun i j hi hj => hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inr (Or.inr (Or.inr (hr₂_in j hj)))))
            (fun i j hi hj => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inr (Or.inr (Or.inl (hr₁_in j hj)))))
            (fun i j hi hj => hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inr (Or.inr (Or.inr (hr₂_in j hj)))))
            hp₁_adj hp₂_adj hr₁_adj hr₂_adj
        · exact double_len2_iso hT₀ hW8 h2.symm h1.symm huv.symm (by omega) (by omega) (by omega) (by omega) r₁ r₂ p₁ p₂
            hr₁_inj hr₂_inj hp₁_inj hp₂_inj hr₁0 hr₂0 hp₁0 hp₂0
            (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hbv1 hbv2 hv12) (hr₁_in i hi) (h ▸ hr₂_in j hj))
            (fun i j hi hj h => Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ hau1 hau2 hu12) (hp₁_in i hi) (h ▸ hp₂_in j hj))
            (fun i hi => (hne_w1_b _ (Or.inr (Or.inl (hr₁_in i hi)))).symm)
            (fun i hi => (hne_w1_b _ (Or.inr (Or.inr (hr₂_in i hi)))).symm)
            (fun i hi => (hne_u_uw1 _ (h_in_uw1 _ (Or.inr (Or.inr (Or.inl (hr₁_in i hi)))))).symm)
            (fun i hi => (hne_u_uw1 _ (h_in_uw1 _ (Or.inr (Or.inr (Or.inr (hr₂_in i hi)))))).symm)
            (fun i hi => (hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inr (Or.inl rfl))).symm)
            (fun i hi => (hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inr (Or.inl rfl))).symm)
            (fun i hi => (hd_pr _ _ (Or.inl (hp₁_in i hi)) (Or.inl rfl)).symm)
            (fun i hi => (hd_pr _ _ (Or.inr (hp₂_in i hi)) (Or.inl rfl)).symm)
            (fun i j hi hj => (hd_pr _ _ (Or.inl (hp₁_in j hj)) (Or.inr (Or.inr (Or.inl (hr₁_in i hi))))).symm)
            (fun i j hi hj => (hd_pr _ _ (Or.inr (hp₂_in j hj)) (Or.inr (Or.inr (Or.inl (hr₁_in i hi))))).symm)
            (fun i j hi hj => (hd_pr _ _ (Or.inl (hp₁_in j hj)) (Or.inr (Or.inr (Or.inr (hr₂_in i hi))))).symm)
            (fun i j hi hj => (hd_pr _ _ (Or.inr (hp₂_in j hj)) (Or.inr (Or.inr (Or.inr (hr₂_in i hi))))).symm)
            hr₁_adj hr₂_adj hp₁_adj hp₂_adj
      | @cons _ w3 _ h3 P3 =>
        have hP3 : P3.IsPath := (Walk.cons_isPath_iff h3 P3).mp hP2 |>.1
        have hw2_not_P3 : w2 ∉ P3.support := (Walk.cons_isPath_iff h3 P3).mp hP2 |>.2
        have hw1_ne_w3 : w1 ≠ w3 := fun h => hw1_not_P2 (by simp [h])
        have hw2_ne_v : w2 ≠ v := fun h => hw2_not_P3 (h ▸ Walk.end_mem_support P3)
        have hstep2 := branch_step_of_deg2 hT₀ h2 h3 hw1_ne_w3 (hother w2 hu_ne_w2.symm hw2_ne_v)
        have hw2_not_b : w2 ∉ branch T₀ w2 w3 := fun h => by
          obtain ⟨p, hp⟩ := mem_branch_iff.mp h; exact hp (Walk.end_mem_support p)
        cases P3 with
        | nil =>
          -- **Length 3: `u - w1 - w2 - v` → `D14`!**
          have hu_in_vw2 : u ∈ branch T₀ v w2 :=
            mem_branch_iff.mpr ⟨Walk.cons h2.symm (Walk.cons h1.symm Walk.nil), by
              simp [h3.ne.symm, hw1_ne_v.symm, huv.symm]⟩
          obtain ⟨v₁, v₂, hv12, hw2v1, hw2v2, hnbv, _, hbv1, hbv2, _, _⟩ :=
            extract_two v u w2 huv.symm hv_deg h3.symm hu_in_vw2 (fun x hx1 hx2 => hother x hx2 hx1)
          have hsplit_v := branch_deg3_split hT₀ h3 hnbv hw2v1 hw2v2
          have h_in_uw1 : ∀ y, (y = w1 ∨ y = w2 ∨ y = v ∨ y = v₁ ∨ y = v₂) → y ∈ branch T₀ u w1 := by
            intro y hy; rw [hstep1, hstep2, hsplit_v]
            rcases hy with rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv1.ne]⟩))))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv2.ne]⟩))))
          have h_in_w1w2 : ∀ y, (y = w2 ∨ y = v ∨ y = v₁ ∨ y = v₂) → y ∈ branch T₀ w1 w2 := by
            intro y hy; rw [hstep2, hsplit_v]
            rcases hy with rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv1.ne]⟩)))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv2.ne]⟩)))
          have h_in_w2v : ∀ y, (y = v ∨ y = v₁ ∨ y = v₂) → y ∈ branch T₀ w2 v := by
            intro y hy; rw [hsplit_v]
            rcases hy with rfl | rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv1.ne]⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_branch_iff.mpr ⟨Walk.nil, by simp [hbv2.ne]⟩))
          have hne_u_uw1 : ∀ y, y ∈ branch T₀ u w1 → u ≠ y := fun y hy heq => by
            obtain ⟨p, hp⟩ := mem_branch_iff.mp (heq ▸ hy); exact hp (Walk.end_mem_support p)
          have hne_u1_uw1 : ∀ y, y ∈ branch T₀ u w1 → u₁ ≠ y := fun y hy heq =>
            Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ h1 hau1 hw1u1) hy
              (heq ▸ mem_branch_iff.mpr ⟨Walk.nil, by simp [hau1.ne]⟩)
          have hne_u2_uw1 : ∀ y, y ∈ branch T₀ u w1 → u₂ ≠ y := fun y hy heq =>
            Finset.disjoint_left.mp (treeBranch_disjoint_of_ne hT₀ h1 hau2 hw1u2) hy
              (heq ▸ mem_branch_iff.mpr ⟨Walk.nil, by simp [hau2.ne]⟩)
          let g := vec8 u₁ u w1 w2 v v₁ u₂ v₂
          refine ⟨.D14, ⟨iso_of_tree_edge_cover hT₀ hW8 .D14 g (vec8_injective ?_) ?_⟩⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            have hw1_uw1 : w1 ∈ branch T₀ u w1 := h_in_uw1 w1 (Or.inl rfl)
            have hw2_uw1 : w2 ∈ branch T₀ u w1 := h_in_uw1 w2 (Or.inr (Or.inl rfl))
            have hv_uw1  : v  ∈ branch T₀ u w1 := h_in_uw1 v  (Or.inr (Or.inr (Or.inl rfl)))
            have hv1_uw1 : v₁ ∈ branch T₀ u w1 := h_in_uw1 v₁ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            have hv2_uw1 : v₂ ∈ branch T₀ u w1 := h_in_uw1 v₂ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            have hw2_12  : w2 ∈ branch T₀ w1 w2 := h_in_w1w2 w2 (Or.inl rfl)
            have hv_12   : v  ∈ branch T₀ w1 w2 := h_in_w1w2 v  (Or.inr (Or.inl rfl))
            have hv1_12  : v₁ ∈ branch T₀ w1 w2 := h_in_w1w2 v₁ (Or.inr (Or.inr (Or.inl rfl)))
            have hv2_12  : v₂ ∈ branch T₀ w1 w2 := h_in_w1w2 v₂ (Or.inr (Or.inr (Or.inr rfl)))
            have hv_2v   : v  ∈ branch T₀ w2 v := h_in_w2v v  (Or.inl rfl)
            have hv1_2v  : v₁ ∈ branch T₀ w2 v := h_in_w2v v₁ (Or.inr (Or.inl rfl))
            have hv2_2v  : v₂ ∈ branch T₀ w2 v := h_in_w2v v₂ (Or.inr (Or.inr rfl))
            exact ⟨⟨hau1.ne.symm, hne_u1_uw1 w1 hw1_uw1, hne_u1_uw1 w2 hw2_uw1,
                    hne_u1_uw1 v hv_uw1, hne_u1_uw1 v₁ hv1_uw1,
                    hu12, hne_u1_uw1 v₂ hv2_uw1⟩,
              ⟨hne_u_uw1 w1 hw1_uw1, hne_u_uw1 w2 hw2_uw1,
               hne_u_uw1 v hv_uw1, hne_u_uw1 v₁ hv1_uw1,
               hau2.ne, hne_u_uw1 v₂ hv2_uw1⟩,
              ⟨fun h => hw1_not_b (h ▸ hw2_12), fun h => hw1_not_b (h ▸ hv_12),
               fun h => hw1_not_b (h ▸ hv1_12), (hne_u2_uw1 w1 hw1_uw1).symm,
               fun h => hw1_not_b (h ▸ hv2_12)⟩,
              ⟨fun h => hw2_not_b (h ▸ hv_2v), fun h => hw2_not_b (h ▸ hv1_2v),
               (hne_u2_uw1 w2 hw2_uw1).symm, fun h => hw2_not_b (h ▸ hv2_2v)⟩,
              ⟨hbv1.ne, (hne_u2_uw1 v hv_uw1).symm, hbv2.ne⟩,
              ⟨(hne_u2_uw1 v₁ hv1_uw1).symm, hv12⟩,
              hne_u2_uw1 v₂ hv2_uw1⟩
          · intro p hp; simp only [Order8Tag.edges, edges_D14, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hau1.symm
            · exact h1
            · exact h2
            · exact h3
            · exact hbv1
            · exact hau2
            · exact hbv2
        | @cons _ w4 _ h4 P4 =>
          -- **Length ≥ 4: impossible on 8 vertices!**
          -- `branch u w1` contains `w1, w2, w3, w4` plus at least 2 leaves off `v` → `≥ 6`, plus `u₁, u₂` → `≥ 9 > 8`!
          exfalso
          have hw3_ne_v : w3 ≠ v := by
            have hnot : w3 ∉ P4.support := (Walk.cons_isPath_iff h4 P4).mp hP3 |>.2
            exact fun h => hnot (h ▸ Walk.end_mem_support P4)
          have hP_len : 4 ≤ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 P4)))).length := by simp
          -- `v` has 2 neighbors `v₁, v₂` off the path `P` (since `deg v = 3` and `P.reverse` uses only 1 neighbor of `v`)!
          have hv_in_w2w3 : v ∈ branch T₀ w2 w3 := mem_branch_iff.mpr ⟨Walk.cons h4 P4, hw2_not_P3⟩
          -- `P` has `≥ 5` distinct vertices, and `u₁, u₂` are disjoint from `P.support`, AND `v` has 2 neighbors not in `P.support`:
          have hP_nodup : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 P4)))).support.Nodup := hP.support_nodup
          set Ps : Finset W := (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 P4)))).support.toFinset
          have hPs_card : 5 ≤ Ps.card := by
            rw [List.toFinset_card_of_nodup hP_nodup, Walk.length_support]; omega
          -- `v` has at most 1 neighbor in `Ps` (since `T₀` is a tree, `P` is a path ending at `v`, any other neighbor of `v` on `P` would form a cycle — actually `deg v = 3`, and the 2 neighbors of `v` other than `P.penultimate` are outside `Ps`!).
          -- Even simpler: `branch u w1` has `w1, w2, w3` (3 vertices) + `branch w2 w3`:
          -- Wait: `w3 ≠ v` so `branch w2 w3` contains `w3`, `v`, AND the 2 branches of `v` (size ≥ 4)!
          have hw2_ne_w4 : w2 ≠ w4 := fun h => hw2_not_P3 (by simp [h])
          have hstep3 := branch_step_of_deg2 hT₀ h3 h4 hw2_ne_w4 (hother w3 (fun h => hu_not_P1 (by simp [h])) hw3_ne_v)
          have hw3_not_b : w3 ∉ branch T₀ w3 w4 := fun h => by
            obtain ⟨p, hp⟩ := mem_branch_iff.mp h; exact hp (Walk.end_mem_support p)
          -- `branch w3 w4` contains `v` and at least 2 other vertices (since `deg v = 3`, `v` has 2 neighbors besides its predecessor on `P`, both in `branch w3 w4`!).
          -- Actually, in `T₀`, `v ∈ branch w3 w4` and `v` has `deg = 3`, and at most 1 neighbor of `v` can be outside `branch w3 w4` (namely `w3`, if `w4 = v`!).
          have hb34_ge3 : 3 ≤ (branch T₀ w3 w4).card := by
            have hv_mem34 : v ∈ branch T₀ w3 w4 := mem_branch_iff.mpr ⟨P4, (Walk.cons_isPath_iff h4 P4).mp hP3 |>.2⟩
            have hsub : (T₀.neighborFinset v).erase w3 ⊆ branch T₀ w3 w4 := by
              intro z hz
              have hzw3 : z ≠ w3 := (Finset.mem_erase.mp hz).1
              have hvz : T₀.Adj v z := (SimpleGraph.mem_neighborFinset T₀ v z).mp (Finset.mem_erase.mp hz).2
              obtain ⟨p, hp⟩ := mem_branch_iff.mp hv_mem34
              exact mem_branch_iff.mpr ⟨p.append (Walk.cons hvz Walk.nil), fun hw3_in => by
                rw [Walk.support_append] at hw3_in
                rcases List.mem_append.mp hw3_in with h1' | h2'
                · exact hp h1'
                · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2'
                  exact hzw3 h2'.symm⟩
            have hv_not_nb : v ∉ (T₀.neighborFinset v).erase w3 := fun h =>
              ((SimpleGraph.mem_neighborFinset T₀ v v).mp (Finset.mem_of_mem_erase h)).ne rfl
            have hsub2 : insert v ((T₀.neighborFinset v).erase w3) ⊆ branch T₀ w3 w4 :=
              Finset.insert_subset hv_mem34 hsub
            have hcard_er : 2 ≤ ((T₀.neighborFinset v).erase w3).card := by
              have h1' := Finset.card_erase_le (s := T₀.neighborFinset v) (a := w3)
              have h2' := Finset.pred_card_le_card_erase (s := T₀.neighborFinset v) (a := w3)
              rw [SimpleGraph.card_neighborFinset_eq_degree, hv_deg] at h2'; omega
            have hle := Finset.card_le_card hsub2
            rw [Finset.card_insert_of_notMem hv_not_nb] at hle; omega
          have hcard_uw1_ge6 : 6 ≤ (branch T₀ u w1).card := by
            rw [hstep1, Finset.card_insert_of_notMem hw1_not_b,
                hstep2, Finset.card_insert_of_notMem hw2_not_b,
                hstep3, Finset.card_insert_of_notMem hw3_not_b]
            omega
          omega

/-- **Complete structural classification of all 8-vertex trees with `3 ≤ r₀ ≤ 4` leaves
    (`classify_order8_tree`):** every such tree is isomorphic to `tag.graph` for some
    `tag : Order8Tag`. -/
theorem classify_order8_tree {W : Type*} [Fintype W] [DecidableEq W]
    (hW8 : Fintype.card W = 8) (T₀ : SimpleGraph W) (hT₀ : T₀.IsTree)
    (hr3 : 3 ≤ (Finset.univ.filter (fun v : W => T₀.degree v = 1)).card)
    (hr4 : (Finset.univ.filter (fun v : W => T₀.degree v = 1)).card ≤ 4) :
    ∃ tag : Order8Tag, Nonempty (tag.graph ≃g T₀) := by
  set D3 : Finset W := Finset.univ.filter (fun v : W => 3 ≤ T₀.degree v)
  have hsum : ∑ v ∈ D3, (T₀.degree v - 2) = (Finset.univ.filter (fun v : W => T₀.degree v = 1)).card - 2 :=
    sum_deg_sub_two_eq_leaves_sub_two hT₀ (by omega)
  have hsum_le2 : ∑ v ∈ D3, (T₀.degree v - 2) ≤ 2 := by omega
  have hsum_ge1 : 1 ≤ ∑ v ∈ D3, (T₀.degree v - 2) := by omega
  have hterm_ge1 : ∀ v ∈ D3, 1 ≤ T₀.degree v - 2 := fun v hv => by
    have := (Finset.mem_filter.mp hv).2; omega
  have hcard_le_sum : D3.card ≤ ∑ v ∈ D3, (T₀.degree v - 2) := by
    calc D3.card = ∑ _v ∈ D3, 1 := by simp
      _ ≤ ∑ v ∈ D3, (T₀.degree v - 2) := Finset.sum_le_sum hterm_ge1
  have hD3_pos : 1 ≤ D3.card := by
    by_contra h0
    have hD3_empty : D3 = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hD3_empty, Finset.sum_empty] at hsum_ge1; omega
  by_cases hD3_1 : D3.card = 1
  · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hD3_1
    have hother : ∀ x : W, x ≠ c → T₀.degree x ≤ 2 := fun x hx => by
      by_contra h3
      have : x ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
      rw [hc_eq, Finset.mem_singleton] at this; exact hx this
    have hc_sum : T₀.degree c - 2 = ∑ v ∈ D3, (T₀.degree v - 2) := by rw [hc_eq, Finset.sum_singleton]
    by_cases hc3 : T₀.degree c = 3
    · exact classify_spider3_of_center hT₀ hW8 c hc3 hother
    · have hc4 : T₀.degree c = 4 := by omega
      exact classify_spider4_of_center hT₀ hW8 c hc4 hother
  · have hD3_2 : D3.card = 2 := by omega
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hD3_2
    have hother : ∀ x : W, x ≠ u → x ≠ v → T₀.degree x ≤ 2 := fun x hxu hxv => by
      by_contra h3
      have : x ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
      rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have huv_sum : (T₀.degree u - 2) + (T₀.degree v - 2) = ∑ x ∈ D3, (T₀.degree x - 2) := by
      rw [huv_eq, Finset.sum_pair huv]
    have hu_mem : u ∈ D3 := huv_eq ▸ Finset.mem_insert_self u {v}
    have hv_mem : v ∈ D3 := huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hu3_ge : 3 ≤ T₀.degree u := (Finset.mem_filter.mp hu_mem).2
    have hv3_ge : 3 ≤ T₀.degree v := (Finset.mem_filter.mp hv_mem).2
    exact classify_double_of_two_deg3 hT₀ hW8 u v huv (by omega) (by omega) hother

end Erdos580.Order25Class
