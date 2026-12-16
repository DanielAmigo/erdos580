import Erdos580.Diam4

/-!
# Teorema de Piguet–Stein (2008): Conjetura de Loebl–Komlós–Sós y Erdős #580 para diámetro ≤ 5

Formalización completa y autocontenida en Lean 4 del teorema principal de
Diana Piguet y Maya J. Stein (*Electron. J. Combin.* 15 (2008), #R106, `arXiv:0712.3382`):

> **Teorema (`piguet_stein_diam_le_five`)**: Sean `n, k : ℕ` y `G` un grafo simple en `n` vértices
> con al menos `n / 2` vértices de grado `≥ k`. Entonces `G` contiene todo árbol `T` de a lo sumo
> `k + 1` vértices (es decir, `≤ k` aristas) y diámetro `≤ 5`.

Como corolario inmediato (`erdos_580_diam_le_five`), se obtiene exactamente la hipótesis `H1` de
la reducción `erdos-580.R1` de `lefttosolve.com` (Erdős Problem #580 para diámetro `≤ 5`).
-/

open SimpleGraph

namespace Erdos580.Diam5

/-! ### Parte 1: Lema de extensión voraz de hojas (Ec. (1) de Piguet–Stein) y minimalidad en aristas -/

/-- Desigualdad aritmética básica (Ec. (2) de Piguet–Stein):
    si `a, b : ℕ` y `x : ℚ` cumplen `a < x + 1` y `x ≤ b`, entonces `a ≤ b`. -/
lemma nat_le_of_lt_add_one_of_le {a b : ℕ} {x : ℚ}
    (ha : (a : ℚ) < x + 1) (hb : x ≤ (b : ℚ)) : a ≤ b := by
  have h : (a : ℚ) < ((b + 1 : ℕ) : ℚ) := by push_cast; linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h)

/-- Un árbol no contiene 6-ciclos de vértices distintos. -/
lemma tree_no_six_cycle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c d e f : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d)
    (hde : T.Adj d e) (hef : T.Adj e f) (hfa : T.Adj f a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) : False := by
  let p1 : T.Path a f := ⟨Walk.cons hfa.symm Walk.nil, by simp [hfa.ne.symm]⟩
  let p2 : T.Path a f :=
    ⟨Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hef Walk.nil)))), by
      rw [Walk.isPath_def]
      simp [hab.ne, hac, had, hae, hfa.ne.symm, hbc.ne, hbd, hbe, hbf, hcd.ne, hce, hcf,
        hde.ne, hdf, hef.ne]⟩
  have h := congrArg (fun w => w.1.length) ((hT.isAcyclic.subsingleton_path a f).elim p1 p2)
  simp [p1, p2] at h

/-- Extensión de un camino simple por 3 aristas en un árbol: si `q : T.Walk v a` es un camino
    simple que no pasa por `b`, y `a ~ b ~ c ~ y` es un camino simple de longitud 3, entonces
    `q` extendido por `a → b → c → y` es un camino simple de longitud `q.length + 3`. -/
lemma tree_extend_three_edges {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {v a b c y : V} (q : T.Walk v a) (hq : q.IsPath)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcy : T.Adj c y)
    (hca : c ≠ a) (hya : y ≠ a) (hyb : y ≠ b)
    (hb_not : b ∉ q.support) :
    q.length + 3 = T.dist v y := by
  have hc_not : c ∉ q.support := by
    intro hc_mem
    let suf := q.dropUntil c hc_mem
    have hsuf_path : suf.IsPath := hq.dropUntil hc_mem
    have hb_not_suf : b ∉ suf.support := fun hb_in =>
      hb_not (Walk.support_dropUntil_subset_support q hc_mem hb_in)
    let p_direct : T.Path c a := ⟨Walk.cons hbc.symm (Walk.cons hab.symm Walk.nil), by
      rw [Walk.isPath_def]; simp [hbc.ne.symm, hca, hab.ne.symm]⟩
    have heq : (⟨suf, hsuf_path⟩ : T.Path c a) = p_direct :=
      (hT.isAcyclic.subsingleton_path c a).elim _ _
    have hb_in : b ∈ p_direct.1.support := by simp [p_direct]
    rw [← heq] at hb_in
    exact hb_not_suf hb_in
  have hy_not : y ∉ q.support := by
    intro hy_mem
    let suf := q.dropUntil y hy_mem
    have hsuf_path : suf.IsPath := hq.dropUntil hy_mem
    have hb_not_suf : b ∉ suf.support := fun hb_in =>
      hb_not (Walk.support_dropUntil_subset_support q hy_mem hb_in)
    let p_direct : T.Path y a :=
      ⟨Walk.cons hcy.symm (Walk.cons hbc.symm (Walk.cons hab.symm Walk.nil)), by
        rw [Walk.isPath_def]
        simp [hcy.ne.symm, hyb, hya, hbc.ne.symm, hca, hab.ne.symm]⟩
    have heq : (⟨suf, hsuf_path⟩ : T.Path y a) = p_direct :=
      (hT.isAcyclic.subsingleton_path y a).elim _ _
    have hb_in : b ∈ p_direct.1.support := by simp [p_direct]
    rw [← heq] at hb_in
    exact hb_not_suf hb_in
  have hq1 : (q.concat hab).IsPath := Walk.IsPath.concat hq hb_not hab
  have hc_not1 : c ∉ (q.concat hab).support := by
    rw [Walk.support_concat]; simp [hc_not, hbc.ne.symm]
  have hq2 : ((q.concat hab).concat hbc).IsPath := Walk.IsPath.concat hq1 hc_not1 hbc
  have hy_not2 : y ∉ ((q.concat hab).concat hbc).support := by
    rw [Walk.support_concat, Walk.support_concat]; simp [hy_not, hyb, hcy.ne.symm]
  have hq3 : (((q.concat hab).concat hbc).concat hcy).IsPath := Walk.IsPath.concat hq2 hy_not2 hcy
  have hlen := tree_path_length_eq_dist hT (((q.concat hab).concat hbc).concat hcy) hq3
  simpa [Walk.length_concat, Nat.add_assoc] using hlen

/-- Todo árbol `T` en `m ≥ 2` vértices con diámetro `≤ 5` tiene una arista central `r₁ ~ r₂`
    tal que todo vértice está a distancia `≤ 2` de `r₁` o de `r₂`. -/
lemma tree_diam_le_five_edge {m : ℕ} (hm : 2 ≤ m) (T : SimpleGraph (Fin m))
    (hT : T.IsTree) (hdiam : ∀ u v : Fin m, T.dist u v ≤ 5) :
    ∃ r₁ r₂ : Fin m, T.Adj r₁ r₂ ∧
      ∀ v : Fin m, T.dist v r₁ ≤ 2 ∨ T.dist v r₂ ≤ 2 := by
  classical
  have huniv : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := by
    have : Nonempty (Fin m) := hT.connected.nonempty
    exact Finset.univ_nonempty
  obtain ⟨⟨x, y⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin m)) (fun p => T.dist p.1 p.2) huniv
  have hle_max : ∀ u v : Fin m, T.dist u v ≤ T.dist x y :=
    fun u v => hmax (u, v) (Finset.mem_univ _)
  by_cases hd4 : T.dist x y ≤ 4
  · obtain ⟨c, hc⟩ := tree_diam_le_four_center T hT (fun u v => le_trans (hle_max u v) hd4)
    -- Como `m ≥ 2` y `T` es conexo, `c` tiene algún vecino `r₂`.
    have hex_ne : ∃ w : Fin m, w ≠ c := by
      by_cases hc0 : c = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by intro h; rw [hc0] at h; simp at h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hc0⟩
    obtain ⟨w, hwc⟩ := hex_ne
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path c w
    cases p with
    | nil => exact absurd rfl hwc
    | @cons _ r₂ _ hcr2 _ =>
      exact ⟨c, r₂, hcr2, fun v => Or.inl (hc v)⟩
  -- Caso restante: diámetro exacto `T.dist x y = 5`.
  have hd5 : T.dist x y = 5 := by have := hdiam x y; omega
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist x y
  rw [hd5] at hp_len
  cases p with
  | nil => simp at hp_len
  | cons hx01 rest1 =>
    rename_i x1
    cases rest1 with
    | nil => simp at hp_len
    | cons hx1r1 rest2 =>
      rename_i r1
      cases rest2 with
      | nil => simp at hp_len
      | cons hr1r2 rest3 =>
        rename_i r2
        cases rest3 with
        | nil => simp at hp_len
        | cons hr2x4 rest4 =>
          rename_i x4
          cases rest4 with
          | nil => simp at hp_len
          | cons hx45 rest5 =>
            cases rest5 with
            | nil =>
              have hx4r1 : x4 ≠ r1 := by
                intro h; subst h
                have : T.dist x y ≤ 3 :=
                  T.dist_le (Walk.cons hx01 (Walk.cons hx1r1 (Walk.cons hx45 Walk.nil)))
                omega
              have hyr1 : y ≠ r1 := by
                intro h; subst h
                have : T.dist x y ≤ 2 := T.dist_le (Walk.cons hx01 (Walk.cons hx1r1 Walk.nil))
                omega
              have hyr2 : y ≠ r2 := by
                intro h; subst h
                have : T.dist x y ≤ 3 :=
                  T.dist_le (Walk.cons hx01 (Walk.cons hx1r1 (Walk.cons hr1r2 Walk.nil)))
                omega
              have hx1r2 : x1 ≠ r2 := by
                intro h; subst h
                have : T.dist x y ≤ 3 :=
                  T.dist_le (Walk.cons hx01 (Walk.cons hr2x4 (Walk.cons hx45 Walk.nil)))
                omega
              have hxr2 : x ≠ r2 := by
                intro h; subst h
                have : T.dist x y ≤ 2 := T.dist_le (Walk.cons hr2x4 (Walk.cons hx45 Walk.nil))
                omega
              have hxr1 : x ≠ r1 := by
                intro h; subst h
                have : T.dist x y ≤ 3 :=
                  T.dist_le (Walk.cons hr1r2 (Walk.cons hr2x4 (Walk.cons hx45 Walk.nil)))
                omega
              refine ⟨r1, r2, hr1r2, fun v => ?_⟩
              obtain ⟨q, hq_path, _⟩ := hT.existsUnique_path v r1
              by_cases hr2_mem : r2 ∈ q.support
              · -- `r2` está en `q`: el prefijo `q'` de `v` a `r2` no contiene `r1`.
                let q' := q.takeUntil r2 hr2_mem
                have hq'_path : q'.IsPath := hq_path.takeUntil hr2_mem
                have hr1_not : r1 ∉ q'.support := by
                  intro hr1_in
                  have hsup : q.support = q'.support ++ (q.dropUntil r2 hr2_mem).support.tail := by
                    conv_lhs => rw [← Walk.take_spec q hr2_mem]
                    exact Walk.support_append q' (q.dropUntil r2 hr2_mem)
                  have hnodup := hq_path.support_nodup
                  rw [hsup, List.nodup_append] at hnodup
                  have hr1_tail : r1 ∈ (q.dropUntil r2 hr2_mem).support.tail := by
                    cases hd : q.dropUntil r2 hr2_mem with
                    | nil => exact absurd rfl hr1r2.ne.symm
                    | cons _ rest =>
                      simp only [Walk.support_cons, List.tail_cons]
                      exact Walk.end_mem_support rest
                  exact hnodup.2.2 r1 hr1_in r1 hr1_tail rfl
                have hdist := tree_extend_three_edges hT q' hq'_path
                  hr1r2.symm hx1r1.symm hx01.symm hx1r2 hxr2 hxr1 hr1_not
                have hle := hdiam v x
                exact Or.inr (le_trans (T.dist_le q') (by omega))
              · -- `r2 ∉ q.support`: extendemos `q` por `r1 → r2 → x4 → y`.
                have hdist := tree_extend_three_edges hT q hq_path
                  hr1r2 hr2x4 hx45 hx4r1 hyr1 hyr2 hr2_mem
                have hle := hdiam v y
                exact Or.inl (le_trans (T.dist_le q) (by omega))
            | cons _ _ => simp at hp_len

/-- **Lema maestro de extensión voraz de hojas (Ec. (1) de Piguet–Stein):**
    Sea `K ⊆ Fin m` un núcleo de vértices de `T` tal que todo vértice fuera de `K` es una hoja
    cuyo único vecino está en `K` (es decir, no hay aristas entre vértices fuera de `K`, y toda
    arista entre `w ∉ K` y `K` incide en un único padre `parent w ∈ K`).
    Si `φ : Fin m → Fin n` es inyectiva en `K`, preserva las aristas de `T` dentro de `K`,
    y `deg_G(φ (parent w)) ≥ m - 1` para todo `w ∉ K`, entonces `T.IsContained G`. -/
lemma extend_embedding_leaves {m n : ℕ} (T : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (K : Finset (Fin m)) (parent : Fin m → Fin m)
    (hparent_mem : ∀ w, w ∉ K → parent w ∈ K)
    (hleaf_adj : ∀ w, w ∉ K → ∀ z, T.Adj w z → z = parent w)
    (φ : Fin m → Fin n)
    (hφ_inj : ∀ x ∈ K, ∀ y ∈ K, φ x = φ y → x = y)
    (hφ_adj : ∀ x ∈ K, ∀ y ∈ K, T.Adj x y → G.Adj (φ x) (φ y))
    (hφ_deg : ∀ w, w ∉ K → m - 1 ≤ (G.neighborFinset (φ (parent w))).card) :
    T.IsContained G := by
  classical
  -- Extendemos `φ` paso a paso sobre una lista `M` de hojas fuera de `K`.
  suffices hstep : ∀ (L : List (Fin m)), L.Nodup → (∀ w ∈ L, w ∉ K) →
      ∃ ψ : Fin m → Fin n,
        (∀ x ∈ K, ψ x = φ x) ∧
        (∀ w ∈ L, G.Adj (φ (parent w)) (ψ w)) ∧
        (∀ x ∈ K ∪ L.toFinset, ∀ y ∈ K ∪ L.toFinset, ψ x = ψ y → x = y) by
    let Mlist : List (Fin m) := Kᶜ.toList
    have hM_nodup : Mlist.Nodup := Finset.nodup_toList Kᶜ
    have hM_out : ∀ w ∈ Mlist, w ∉ K := fun w hw => Finset.mem_compl.mp (Finset.mem_toList.mp hw)
    obtain ⟨ψ, hψ_K, hψ_adj, hψ_inj⟩ := hstep Mlist hM_nodup hM_out
    have hcover : ∀ v : Fin m, v ∈ K ∪ Mlist.toFinset := by
      intro v
      by_cases hv : v ∈ K
      · exact Finset.mem_union_left _ hv
      · refine Finset.mem_union_right _ ?_
        rw [List.mem_toFinset]
        exact Finset.mem_toList.mpr (Finset.mem_compl.mpr hv)
    refine ⟨Copy.mk ⟨ψ, ?_⟩ (fun x y hxy => hψ_inj x (hcover x) y (hcover y) hxy)⟩
    intro x y hxy
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · rw [hψ_K x hx, hψ_K y hy]; exact hφ_adj x hx y hy hxy
    · have hxp : x = parent y := hleaf_adj y hy x hxy.symm
      subst hxp
      rw [hψ_K (parent y) hx]
      exact hψ_adj y (Finset.mem_toList.mpr (Finset.mem_compl.mpr hy))
    · have hyp : y = parent x := hleaf_adj x hx y hxy
      subst hyp
      rw [hψ_K (parent x) hy]
      exact (hψ_adj x (Finset.mem_toList.mpr (Finset.mem_compl.mpr hx))).symm
    · exfalso
      have hyp : y = parent x := hleaf_adj x hx y hxy
      exact hy (hyp ▸ hparent_mem x hx)
  intro L
  induction L with
  | nil =>
    intro _ _
    refine ⟨φ, fun _ _ => rfl, by simp, ?_⟩
    simpa using hφ_inj
  | cons w rest ih =>
    intro hnodup hout
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hw_not_rest, hrest_nodup⟩
    have hw_not_K : w ∉ K := hout w List.mem_cons_self
    have hrest_out : ∀ z ∈ rest, z ∉ K := fun z hz => hout z (List.mem_cons_of_mem w hz)
    obtain ⟨ψ, hψ_K, hψ_adj, hψ_inj⟩ := ih hrest_nodup hrest_out
    -- `S := K ∪ rest.toFinset` no contiene `w`, así que `|S| ≤ m - 1` y `ψ` ya ocupa `used = S.image ψ`.
    let S : Finset (Fin m) := K ∪ rest.toFinset
    have hw_not_S : w ∉ S := by
      simp only [S, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hw_not_K, hw_not_rest⟩
    have hS_le : S.card ≤ m - 1 := by
      have hlt : S.card < (Finset.univ : Finset (Fin m)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ S, fun h => hw_not_S (h ▸ Finset.mem_univ w)⟩)
      rw [Finset.card_fin] at hlt
      omega
    let used : Finset (Fin n) := S.image ψ
    have hused_le : used.card ≤ m - 1 := le_trans Finset.card_image_le hS_le
    let u : Fin n := φ (parent w)
    have hu_in_used : u ∈ used := by
      rw [Finset.mem_image]
      exact ⟨parent w, Finset.mem_union_left _ (hparent_mem w hw_not_K), hψ_K (parent w) (hparent_mem w hw_not_K)⟩
    have hu_not_Nu : u ∉ G.neighborFinset u := by simp [mem_neighborFinset]
    have hinter_le : (G.neighborFinset u ∩ used).card ≤ used.card - 1 := by
      have hsub : G.neighborFinset u ∩ used ⊆ used.erase u := by
        intro z hz
        rw [Finset.mem_erase]
        refine ⟨?_, (Finset.mem_inter.mp hz).2⟩
        intro hzu
        exact hu_not_Nu (hzu ▸ (Finset.mem_inter.mp hz).1)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu_in_used] at hle
      exact hle
    have hsdiff_pos : 0 < (G.neighborFinset u \ used).card := by
      have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u) used
      have hd : m - 1 ≤ (G.neighborFinset u).card := hφ_deg w hw_not_K
      have hupos : 1 ≤ used.card := Finset.card_pos.mpr ⟨u, hu_in_used⟩
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
    have hz_adj : G.Adj u z := (mem_neighborFinset G u z).mp (Finset.mem_sdiff.mp hz).1
    have hz_not_used : z ∉ used := (Finset.mem_sdiff.mp hz).2
    let ψ' : Fin m → Fin n := Function.update ψ w z
    refine ⟨ψ', ?_, ?_, ?_⟩
    · intro x hx
      have hxw : x ≠ w := fun h => hw_not_K (h ▸ hx)
      simp only [ψ', Function.update_of_ne hxw]
      exact hψ_K x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_rest
      · simp only [ψ', Function.update_self]; exact hz_adj
      · have hxw : x ≠ w := fun h => hw_not_rest (h ▸ hx_rest)
        simp only [ψ', Function.update_of_ne hxw]
        exact hψ_adj x hx_rest
    · intro x hx y hy hxy
      have hx' : x = w ∨ x ∈ S := by
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx
        simp only [S, Finset.mem_union]
        tauto
      have hy' : y = w ∨ y ∈ S := by
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hy
        simp only [S, Finset.mem_union]
        tauto
      rcases hx' with hxw_eq | hxS <;> rcases hy' with hyw_eq | hyS
      · exact hxw_eq.trans hyw_eq.symm
      · have hyw : y ≠ w := fun h => hw_not_S (h ▸ hyS)
        rw [hxw_eq] at hxy
        simp only [ψ', Function.update_self, Function.update_of_ne hyw] at hxy
        exact absurd (hxy ▸ Finset.mem_image_of_mem ψ hyS) hz_not_used
      · have hxw : x ≠ w := fun h => hw_not_S (h ▸ hxS)
        rw [hyw_eq] at hxy
        simp only [ψ', Function.update_self, Function.update_of_ne hxw] at hxy
        exact absurd (hxy.symm ▸ Finset.mem_image_of_mem ψ hxS) hz_not_used
      · have hxw : x ≠ w := fun h => hw_not_S (h ▸ hxS)
        have hyw : y ≠ w := fun h => hw_not_S (h ▸ hyS)
        simp only [ψ', Function.update_of_ne hxw, Function.update_of_ne hyw] at hxy
        exact hψ_inj x hxS y hyS hxy

/-- Dado un contraejemplo `G` (con `≥ n / 2` vértices de grado `≥ k` y `¬ T.IsContained G`),
    existe un subgrafo minimal en aristas `G' ≤ G` que sigue siendo contraejemplo y cuyo
    conjunto de vértices de grado bajo `S = {v | deg_{G'}(v) < k}` es un **conjunto independiente**. -/
lemma exists_edge_minimal_counterexample {n m k : ℕ}
    (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin m))
    (hG : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℚ))
    (hnot : ¬ T.IsContained G) :
    ∃ G' : SimpleGraph (Fin n),
      ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G'.neighborSet v).ncard}.ncard : ℚ) ∧
      ¬ T.IsContained G' ∧
      ∀ x y : Fin n, (G'.neighborSet x).ncard < k → (G'.neighborSet y).ncard < k → ¬ G'.Adj x y := by
  classical
  -- Consideramos el conjunto finito no vacío de todos los subgrafos `G' ≤ G` con `≥ n/2` vértices de grado `≥ k`.
  let valid : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (fun H : SimpleGraph (Fin n) =>
      H ≤ G ∧ ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (H.neighborSet v).ncard}.ncard : ℚ))
  have hG_valid : G ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hG⟩
  obtain ⟨G', hG'_mem, hG'_min⟩ :=
    Finset.exists_min_image valid (fun H => H.edgeSet.ncard) ⟨G, hG_valid⟩
  have hG'_le : G' ≤ G := (Finset.mem_filter.mp hG'_mem).2.1
  have hG'_deg : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G'.neighborSet v).ncard}.ncard : ℚ) :=
    (Finset.mem_filter.mp hG'_mem).2.2
  have hG'_not : ¬ T.IsContained G' := by
    intro ⟨c⟩
    exact hnot ⟨Copy.mk ⟨c.toHom.toFun, fun hxy => hG'_le (c.toHom.map_rel' hxy)⟩ c.injective⟩
  refine ⟨G', hG'_deg, hG'_not, ?_⟩
  intro x y hx hy hxy
  -- Eliminamos la arista `s(x, y)` entre dos vértices de grado `< k`.
  let G'' : SimpleGraph (Fin n) := G'.deleteEdges {s(x, y)}
  have hG''_le_G' : G'' ≤ G' := SimpleGraph.deleteEdges_le _
  have hG''_le_G : G'' ≤ G := le_trans hG''_le_G' hG'_le
  -- Todo vértice de grado `≥ k` en `G'` es distinto de `x` e `y`, luego mantiene exactamente
  -- el mismo vecindario en `G''`.
  have hL_sub : {v : Fin n | k ≤ (G'.neighborSet v).ncard} ⊆
      {v : Fin n | k ≤ (G''.neighborSet v).ncard} := by
    intro v hv
    have hvx : v ≠ x := fun h => by subst h; exact absurd hv (not_le_of_gt hx)
    have hvy : v ≠ y := fun h => by subst h; exact absurd hv (not_le_of_gt hy)
    have hns : G''.neighborSet v = G'.neighborSet v := by
      ext z
      simp only [mem_neighborSet, G'', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro hvz
        refine ⟨hvz, ?_⟩
        intro heq
        have hv_mem : v ∈ s(x, y) := heq ▸ Sym2.mem_mk_left v z
        simp only [Sym2.mem_iff] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact hvx rfl
        · exact hvy rfl
    change k ≤ (G''.neighborSet v).ncard
    rw [hns]
    exact hv
  have hG''_deg : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G''.neighborSet v).ncard}.ncard : ℚ) := by
    have hle : ({v : Fin n | k ≤ (G'.neighborSet v).ncard}.ncard : ℚ) ≤
        ({v : Fin n | k ≤ (G''.neighborSet v).ncard}.ncard : ℚ) := by
      exact_mod_cast Set.ncard_le_ncard hL_sub
    exact le_trans hG'_deg hle
  have hG''_valid : G'' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ G'', hG''_le_G, hG''_deg⟩
  have hmin : G'.edgeSet.ncard ≤ G''.edgeSet.ncard := hG'_min G'' hG''_valid
  -- Pero `G''` tiene estrictamente menos aristas que `G'` pues falta `s(x, y)`.
  have hlt : G''.edgeSet.ncard < G'.edgeSet.ncard := by
    refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono hG''_le_G', ?_⟩)
    intro heq
    have hmem1 : s(x, y) ∈ G'.edgeSet := hxy
    rw [← heq] at hmem1
    simp [G''] at hmem1
  omega

end Erdos580.Diam5
