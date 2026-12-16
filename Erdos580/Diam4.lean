import Erdos580.Diam3

/-!
# Erdős Problem #580 (Conjetura de Loebl) para árboles de diámetro ≤ 4

Formalización completa y autocontenida en Lean 4 del teorema de **Barr–Johansson / Sun**
para el caso `(n/2, n/2, n/2)` (Erdős Problem #580):

> Si `G` es un grafo simple en `n` vértices con al menos `n / 2` vértices de grado `≥ n / 2`,
> entonces `G` contiene como subgrafo todo árbol `T` de a lo sumo `n / 2` vértices y diámetro `≤ 4`.

Reutilizamos los lemas básicos de `Erdos580.Diam3` (`numHighDegree`,
`tree_path_length_eq_dist`, `tree_no_triangle`, `tree_no_four_cycle`, `tree_extend_two_edges`).

## Estructura de la demostración
1. **Sin 5-ciclos (`tree_no_five_cycle`)**: un árbol no contiene 5-ciclos simples.
2. **Centro del árbol (`tree_diam_le_four_center`)**: todo árbol `T` de diámetro `≤ 4` posee
   un centro `c` tal que `T.dist v c ≤ 2` para todo vértice `v`.
3. **Lema de doble conteo (`exists_hub_for_diam4`)**: dados `t, s₀` con `1 + 2t + s₀ ≤ n/2`,
   existe un vértice "hub" `u` en `G` con al menos `t` vecinos en `H` (el conjunto de vértices
   de grado alto) y grado total `≥ t + s₀`.
4. **Inmersión voraz por capas (`greedy_embed_leaves`)**: fijando `c ↦ u`, los `t` hijos
   internos `I` en `N_G(u) ∩ H` y las `s₀` hojas directas en `N_G(u) \ f(I)`, cada hijo interno
   `a ∈ I` está mapeado en `H` (grado `≥ n/2 ≥ m`), por lo que siempre le quedan suficientes
   vecinos sin usar para alojar sus hojas `L(a)` por inducción.
-/

open SimpleGraph

namespace Erdos580

/-! ### Parte 1: Sin 5-ciclos y existencia de centro en árboles de diámetro ≤ 4 -/

/-- Un árbol no contiene 5-ciclos de vértices distintos. -/
lemma tree_no_five_cycle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c d e : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hde : T.Adj d e) (hea : T.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  let p1 : T.Path a e := ⟨Walk.cons hea.symm Walk.nil, by simp [hea.ne.symm]⟩
  let p2 : T.Path a e :=
    ⟨Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde Walk.nil))), by
      rw [Walk.isPath_def]
      simp [hab.ne, hac, had, hea.ne.symm, hbc.ne, hbd, hbe, hcd.ne, hce, hde.ne]⟩
  have h := congrArg (fun x => x.1.length) ((hT.isAcyclic.subsingleton_path a e).elim p1 p2)
  simp [p1, p2] at h

/-- Todo árbol `T` de diámetro `≤ 4` tiene un centro `c` a distancia `≤ 2` de todos los vértices. -/
lemma tree_diam_le_four_center {m : ℕ} (T : SimpleGraph (Fin m))
    (hT : T.IsTree) (hdiam : ∀ u v : Fin m, T.dist u v ≤ 4) :
    ∃ c : Fin m, ∀ v : Fin m, T.dist v c ≤ 2 := by
  classical
  have huniv : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := by
    have : Nonempty (Fin m) := hT.connected.nonempty
    exact Finset.univ_nonempty
  obtain ⟨⟨x, y⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin m)) (fun p => T.dist p.1 p.2) huniv
  have hle_max : ∀ u v : Fin m, T.dist u v ≤ T.dist x y :=
    fun u v => hmax (u, v) (Finset.mem_univ _)
  by_cases hd2 : T.dist x y ≤ 2
  · exact ⟨x, fun v => le_trans (hle_max v x) hd2⟩
  by_cases hd3 : T.dist x y ≤ 3
  · have hm2 : 2 ≤ m := by
      have hne : x ≠ y := by
        intro h; subst h; simp at hd2
      have hcard : 2 ≤ Fintype.card (Fin m) :=
        Fintype.one_lt_card_iff.mpr ⟨x, y, hne⟩
      simpa using hcard
    obtain ⟨a, b, hab, hcover⟩ :=
      tree_diam_le_three_centers hm2 T hT (fun u v => le_trans (hle_max u v) hd3)
    refine ⟨a, fun v => ?_⟩
    rcases hcover v with rfl | rfl | hva | hvb
    · simp
    · exact le_trans (T.dist_le (Walk.cons hab.symm Walk.nil)) (by simp)
    · exact le_trans (T.dist_le (Walk.cons hva Walk.nil)) (by simp)
    · exact le_trans (T.dist_le (Walk.cons hvb (Walk.cons hab.symm Walk.nil))) (by simp)
  -- Caso restante: diámetro exacto `T.dist x y = 4`.
  have hd4 : T.dist x y = 4 := by have := hdiam x y; omega
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist x y
  rw [hd4] at hp_len
  cases p with
  | nil => simp at hp_len
  | cons hx01 rest1 =>
    rename_i x1
    cases rest1 with
    | nil => simp at hp_len
    | cons hx1c rest2 =>
      rename_i c
      cases rest2 with
      | nil => simp at hp_len
      | cons hcx3 rest3 =>
        rename_i x3
        cases rest3 with
        | nil => simp at hp_len
        | cons hx34 rest4 =>
          cases rest4 with
          | nil =>
            have hx0c : x ≠ c := by
              intro h; subst h
              have : T.dist x y ≤ 2 :=
                T.dist_le (Walk.cons hcx3 (Walk.cons hx34 Walk.nil))
              omega
            have hyc : y ≠ c := by
              intro h; subst h
              have : T.dist x y ≤ 2 :=
                T.dist_le (Walk.cons hx01 (Walk.cons hx1c Walk.nil))
              omega
            have hx13 : x1 ≠ x3 := by
              intro h; subst h
              have : T.dist x y ≤ 2 :=
                T.dist_le (Walk.cons hx01 (Walk.cons hx34 Walk.nil))
              omega
            refine ⟨c, fun v => ?_⟩
            obtain ⟨q, hq_path, _⟩ := hT.existsUnique_path v c
            by_cases hx3_mem : x3 ∈ q.support
            · -- Si `x3 ∈ q.support`, entonces `x1 ∉ q.support` (unicidad del penúltimo vértice).
              have hx1_not : x1 ∉ q.support := by
                intro hx1_mem
                have hx1_suf : (⟨q.dropUntil x1 hx1_mem, hq_path.dropUntil hx1_mem⟩ : T.Path x1 c) =
                    ⟨Walk.cons hx1c Walk.nil, by simp [hx1c.ne]⟩ :=
                  (hT.isAcyclic.subsingleton_path x1 c).elim _ _
                have hx3_suf : (⟨q.dropUntil x3 hx3_mem, hq_path.dropUntil hx3_mem⟩ : T.Path x3 c) =
                    ⟨Walk.cons hcx3.symm Walk.nil, by simp [hcx3.ne.symm]⟩ :=
                  (hT.isAcyclic.subsingleton_path x3 c).elim _ _
                have hlen1 : (q.dropUntil x1 hx1_mem).length = 1 := by
                  simpa using congrArg (fun w => w.1.length) hx1_suf
                have hlen3 : (q.dropUntil x3 hx3_mem).length = 1 := by
                  simpa using congrArg (fun w => w.1.length) hx3_suf
                have hs1 : (q.takeUntil x1 hx1_mem).length + (q.dropUntil x1 hx1_mem).length = q.length := by
                  rw [← Walk.length_append, Walk.take_spec]
                have hs3 : (q.takeUntil x3 hx3_mem).length + (q.dropUntil x3 hx3_mem).length = q.length := by
                  rw [← Walk.length_append, Walk.take_spec]
                have htake_eq : (q.takeUntil x1 hx1_mem).length = (q.takeUntil x3 hx3_mem).length := by
                  omega
                have hget1 := Walk.getVert_length_takeUntil hx1_mem
                have hget3 := Walk.getVert_length_takeUntil hx3_mem
                rw [htake_eq] at hget1
                exact hx13 (hget1.symm.trans hget3)
              have hdist := tree_extend_two_edges hT q hq_path hx1c.symm hx01.symm hx0c hx1_not
              have hle := hdiam v x
              have hq_le2 : q.length ≤ 2 := by omega
              exact le_trans (T.dist_le q) hq_le2
            · -- Si `x3 ∉ q.support`, extendemos por `c → x3 → y`.
              have hdist := tree_extend_two_edges hT q hq_path hcx3 hx34 hyc hx3_mem
              have hle := hdiam v y
              have hq_le2 : q.length ≤ 2 := by omega
              exact le_trans (T.dist_le q) hq_le2
          | cons _ _ => simp at hp_len

/-! ### Parte 2: Lema de doble conteo para encontrar el vértice "hub" en `G` -/

/-- Sea `H` el conjunto de vértices de `G` de grado `≥ n / 2` (con `|H| ≥ n / 2`).
    Para cualesquiera `t, s₀ : ℕ` con `1 + 2t + s₀ ≤ n / 2`, existe un vértice `u` en `G`
    con al menos `t` vecinos dentro de `H` y grado total al menos `t + s₀`. -/
lemma exists_hub_for_diam4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    {t s₀ : ℕ} (hts : ((1 + 2 * t + s₀ : ℕ) : ℚ) ≤ (n : ℚ) / 2) :
    ∃ u : Fin n,
      t ≤ (G.neighborFinset u ∩
        Finset.univ.filter (fun v : Fin n => ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ))).card ∧
      t + s₀ ≤ (G.neighborFinset u).card := by
  classical
  let H : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ))
  have hH_card : H.card = numHighDegree G := by
    unfold numHighDegree
    rw [← Set.ncard_coe_finset H]
    congr 1; ext v; simp [H]
  have hH_ge : ((n : ℚ) / 2) ≤ (H.card : ℚ) := by rwa [hH_card]
  have hdeg_eq : ∀ z : Fin n, (G.neighborFinset z).card = (G.neighborSet z).ncard := by
    intro z
    rw [← Set.ncard_coe_finset (G.neighborFinset z)]
    congr 1; ext x; simp
  have hH_pos : 0 < H.card := by
    have hn_pos : (1 : ℚ) ≤ (n : ℚ) / 2 := by
      have : (1 : ℚ) ≤ ((1 + 2 * t + s₀ : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ 1 + 2 * t + s₀)
      linarith
    have : (1 : ℚ) ≤ (H.card : ℚ) := le_trans hn_pos hH_ge
    exact_mod_cast this
  -- Caso A: algún vértice `u ∈ H` ya tiene `≥ t` vecinos en `H`.
  by_cases hA : ∃ u ∈ H, t ≤ (G.neighborFinset u ∩ H).card
  · obtain ⟨u, huH, hu_t⟩ := hA
    refine ⟨u, hu_t, ?_⟩
    have hu_deg : ((n : ℚ) / 2) ≤ ((G.neighborFinset u).card : ℚ) := by
      rw [hdeg_eq u]
      exact (Finset.mem_filter.mp huH).2
    have hts_le : ((t + s₀ : ℕ) : ℚ) ≤ ((G.neighborFinset u).card : ℚ) := by
      have : ((t + s₀ : ℕ) : ℚ) ≤ ((1 + 2 * t + s₀ : ℕ) : ℚ) := by exact_mod_cast (by omega : t + s₀ ≤ 1 + 2 * t + s₀)
      linarith
    exact_mod_cast hts_le
  -- Caso B: todo `w ∈ H` tiene `< t` vecinos en `H`, luego muchos vecinos en `Hᶜ`.
  push Not at hA
  have hHc_le_H : Hᶜ.card ≤ H.card := by
    have hsum : Hᶜ.card + H.card = n := by simp [Finset.card_compl_add_card]
    have hsum_q : (Hᶜ.card : ℚ) + (H.card : ℚ) = (n : ℚ) := by exact_mod_cast hsum
    have : (Hᶜ.card : ℚ) ≤ (H.card : ℚ) := by linarith
    exact_mod_cast this
  -- Para cada `w ∈ H`, `|N_G(w) ∩ Hᶜ| ≥ t + s₀ + 2`.
  have hw_out : ∀ w ∈ H, t + s₀ + 2 ≤ (G.neighborFinset w ∩ Hᶜ).card := by
    intro w hw
    have hw_deg_q : ((n : ℚ) / 2) ≤ ((G.neighborFinset w).card : ℚ) := by
      rw [hdeg_eq w]; exact (Finset.mem_filter.mp hw).2
    have hw_deg : 1 + 2 * t + s₀ ≤ (G.neighborFinset w).card := by
      have : ((1 + 2 * t + s₀ : ℕ) : ℚ) ≤ ((G.neighborFinset w).card : ℚ) := le_trans hts hw_deg_q
      exact_mod_cast this
    have hsplit : (G.neighborFinset w ∩ H).card + (G.neighborFinset w ∩ Hᶜ).card =
        (G.neighborFinset w).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2
    have hw_in : (G.neighborFinset w ∩ H).card < t := hA w hw
    omega
  -- Identidad de doble conteo entre `H` y `Hᶜ`:
  -- `∑ w ∈ H, |N(w) ∩ Hᶜ| = ∑ u ∈ Hᶜ, |N(u) ∩ H|`.
  have hdouble :
      ∑ w ∈ H, (G.neighborFinset w ∩ Hᶜ).card =
      ∑ u ∈ Hᶜ, (G.neighborFinset u ∩ H).card := by
    calc
      ∑ w ∈ H, (G.neighborFinset w ∩ Hᶜ).card
          = ∑ w ∈ H, ∑ u ∈ Hᶜ, if G.Adj w u then 1 else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext u; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
      _ = ∑ u ∈ Hᶜ, ∑ w ∈ H, if G.Adj w u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ Hᶜ, (G.neighborFinset u ∩ H).card := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext w
              simp [Finset.mem_inter, mem_neighborFinset, and_comm, adj_comm]
  -- Por promedio / palomar, existe `u ∈ Hᶜ` con `|N(u) ∩ H| ≥ t + s₀ + 1`.
  have hex : ∃ u ∈ Hᶜ, t + s₀ + 1 ≤ (G.neighborFinset u ∩ H).card := by
    by_contra hnone
    push Not at hnone
    have hupper : ∑ u ∈ Hᶜ, (G.neighborFinset u ∩ H).card ≤ Hᶜ.card * (t + s₀) := by
      calc
        ∑ u ∈ Hᶜ, (G.neighborFinset u ∩ H).card
            ≤ ∑ _u ∈ Hᶜ, (t + s₀) :=
              Finset.sum_le_sum fun u hu => Nat.le_of_lt_succ (hnone u hu)
        _ = Hᶜ.card * (t + s₀) := by simp
    have hlower : H.card * (t + s₀ + 2) ≤ ∑ w ∈ H, (G.neighborFinset w ∩ Hᶜ).card := by
      calc
        H.card * (t + s₀ + 2)
            = ∑ _w ∈ H, (t + s₀ + 2) := by simp
        _ ≤ ∑ w ∈ H, (G.neighborFinset w ∩ Hᶜ).card := Finset.sum_le_sum hw_out
    have h1 : H.card * (t + s₀ + 2) ≤ Hᶜ.card * (t + s₀) := by
      omega
    have h2 : Hᶜ.card * (t + s₀) ≤ H.card * (t + s₀) := Nat.mul_le_mul_right _ hHc_le_H
    have h3 : H.card * (t + s₀ + 2) ≤ H.card * (t + s₀) := le_trans h1 h2
    nlinarith
  obtain ⟨u, _, hu_in⟩ := hex
  refine ⟨u, ?_, ?_⟩
  · change t ≤ (G.neighborFinset u ∩ H).card
    omega
  · have hsub : (G.neighborFinset u ∩ H).card ≤ (G.neighborFinset u).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega

/-! ### Parte 3: Inmersión voraz de hojas para los centros de capa 1 -/

/-- Dada una lista sin repeticiones `L` de centros de capa 1 (cada uno ya incrustado en un vértice
    de grado `≥ m`), y conjuntos disjuntos de hojas `leaves a` para cada `a ∈ L`, podemos
    extender una inmersión inyectiva ya definida sobre `used` a todas las hojas de los elementos
    de `L`, manteniendo cada hoja `ℓ ∈ leaves a` adyacente a `f a` en `G`. -/
lemma greedy_embed_layers {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (leaves : Fin m → Finset (Fin m))
    (centerImg : Fin m → Fin n)
    (L : List (Fin m))
    (hL_nodup : L.Nodup)
    (hL_disj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (leaves a) (leaves b))
    (hdeg : ∀ a ∈ L, m ≤ (G.neighborFinset (centerImg a)).card)
    (used : Finset (Fin n))
    (hcenter_used : ∀ a ∈ L, centerImg a ∈ used)
    (hbudget : used.card + (L.map (fun a => (leaves a).card)).sum ≤ m) :
    ∃ (img : Fin m → Fin n),
      (∀ a ∈ L, ∀ ℓ ∈ leaves a, G.Adj (centerImg a) (img ℓ)) ∧
      (∀ a ∈ L, ∀ ℓ ∈ leaves a, img ℓ ∉ used) ∧
      (∀ a ∈ L, ∀ b ∈ L, ∀ ℓ₁ ∈ leaves a, ∀ ℓ₂ ∈ leaves b, img ℓ₁ = img ℓ₂ → ℓ₁ = ℓ₂) := by
  classical
  induction L generalizing used with
  | nil =>
    exact ⟨centerImg, by simp, by simp, by simp⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hL_nodup
    rcases hL_nodup with ⟨ha_not_rest, hrest_nodup⟩
    have hbudget' : used.card + (leaves a).card + (rest.map (fun x => (leaves x).card)).sum ≤ m := by
      simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using hbudget
    -- Como `centerImg a ∈ used` y `centerImg a ∉ N_G(centerImg a)`,
    -- `|N_G(centerImg a) ∩ used| ≤ used.card - 1`, luego `|N_G(centerImg a) \ used| ≥ |leaves a|`.
    have hca_used : centerImg a ∈ used := hcenter_used a List.mem_cons_self
    have hca_not_N : centerImg a ∉ G.neighborFinset (centerImg a) := by
      simp [mem_neighborFinset]
    have hinter_le : (G.neighborFinset (centerImg a) ∩ used).card ≤ used.card - 1 := by
      have hsub : G.neighborFinset (centerImg a) ∩ used ⊆ used.erase (centerImg a) := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, (Finset.mem_inter.mp hx).2⟩
        intro hxeq
        exact hca_not_N (hxeq ▸ (Finset.mem_inter.mp hx).1)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hca_used] at hle
      exact hle
    have hsdiff_ge : (leaves a).card ≤ (G.neighborFinset (centerImg a) \ used).card := by
      have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (centerImg a)) used
      have hd := hdeg a List.mem_cons_self
      have hu_pos : 1 ≤ used.card := Finset.card_pos.mpr ⟨centerImg a, hca_used⟩
      omega
    -- Elegimos un subconjunto `B ⊆ N_G(centerImg a) \ used` de tamaño `(leaves a).card`.
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hsdiff_ge
    have hB_disj_used : Disjoint used B := by
      rw [Finset.disjoint_right]
      intro x hxB
      exact (Finset.mem_sdiff.mp (hB_sub hxB)).2
    have eB : leaves a ≃ B := Fintype.equivOfCardEq (by simp [hB_card])
    -- Aplicamos la hipótesis inductiva a `rest` con `used' = used ∪ B`.
    have hbudget_rest :
        (used ∪ B).card + (rest.map (fun x => (leaves x).card)).sum ≤ m := by
      rw [Finset.card_union_of_disjoint hB_disj_used, hB_card]
      exact hbudget'
    obtain ⟨imgRest, hRest_adj, hRest_notin, hRest_inj⟩ :=
      ih hrest_nodup
        (fun x hx y hy => hL_disj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
        (fun x hx => hdeg x (List.mem_cons_of_mem a hx))
        (used ∪ B)
        (fun x hx => Finset.mem_union_left B (hcenter_used x (List.mem_cons_of_mem a hx)))
        hbudget_rest
    -- Combinamos `eB` sobre `leaves a` con `imgRest` sobre `rest`.
    let img : Fin m → Fin n := fun ℓ =>
      if h : ℓ ∈ leaves a then (eB ⟨ℓ, h⟩).1 else imgRest ℓ
    refine ⟨img, ?_, ?_, ?_⟩
    · -- Adyacencia con el padre.
      intro x hx ℓ hℓ
      rcases List.mem_cons.mp hx with rfl | hx_rest
      · simp only [img, dif_pos hℓ]
        exact (mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp (hB_sub (eB ⟨ℓ, hℓ⟩).2)).1
      · have hnot_a : ℓ ∉ leaves a := by
          have hne : a ≠ x := fun h => ha_not_rest (h ▸ hx_rest)
          exact Finset.disjoint_right.mp
            (hL_disj a List.mem_cons_self x (List.mem_cons_of_mem a hx_rest) hne) hℓ
        simp only [img, dif_neg hnot_a]
        exact hRest_adj x hx_rest ℓ hℓ
    · -- Fuera de `used`.
      intro x hx ℓ hℓ
      rcases List.mem_cons.mp hx with rfl | hx_rest
      · simp only [img, dif_pos hℓ]
        exact (Finset.mem_sdiff.mp (hB_sub (eB ⟨ℓ, hℓ⟩).2)).2
      · have hnot_a : ℓ ∉ leaves a := by
          have hne : a ≠ x := fun h => ha_not_rest (h ▸ hx_rest)
          exact Finset.disjoint_right.mp
            (hL_disj a List.mem_cons_self x (List.mem_cons_of_mem a hx_rest) hne) hℓ
        simp only [img, dif_neg hnot_a]
        intro hmem
        exact hRest_notin x hx_rest ℓ hℓ (Finset.mem_union_left B hmem)
    · -- Inyectividad global entre todas las hojas de `a :: rest`.
      intro x hx y hy ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      rcases List.mem_cons.mp hx with rfl | hx_rest <;>
      rcases List.mem_cons.mp hy with rfl | hy_rest
      · simp only [img, dif_pos hℓ₁, dif_pos hℓ₂] at heq
        exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
      · have hnot2 : ℓ₂ ∉ leaves x := by
          have hne : x ≠ y := fun h => ha_not_rest (h ▸ hy_rest)
          exact Finset.disjoint_right.mp
            (hL_disj x List.mem_cons_self y (List.mem_cons_of_mem x hy_rest) hne) hℓ₂
        simp only [img, dif_pos hℓ₁, dif_neg hnot2] at heq
        exfalso
        exact hRest_notin y hy_rest ℓ₂ hℓ₂ (Finset.mem_union_right used (heq ▸ (eB ⟨ℓ₁, hℓ₁⟩).2))
      · have hnot1 : ℓ₁ ∉ leaves y := by
          have hne : y ≠ x := fun h => ha_not_rest (h ▸ hx_rest)
          exact Finset.disjoint_right.mp
            (hL_disj y List.mem_cons_self x (List.mem_cons_of_mem y hx_rest) hne) hℓ₁
        simp only [img, dif_neg hnot1, dif_pos hℓ₂] at heq
        exfalso
        exact hRest_notin x hx_rest ℓ₁ hℓ₁ (Finset.mem_union_right used (heq.symm ▸ (eB ⟨ℓ₂, hℓ₂⟩).2))
      · have hnot1 : ℓ₁ ∉ leaves a := by
          have hne : a ≠ x := fun h => ha_not_rest (h ▸ hx_rest)
          exact Finset.disjoint_right.mp
            (hL_disj a List.mem_cons_self x (List.mem_cons_of_mem a hx_rest) hne) hℓ₁
        have hnot2 : ℓ₂ ∉ leaves a := by
          have hne : a ≠ y := fun h => ha_not_rest (h ▸ hy_rest)
          exact Finset.disjoint_right.mp
            (hL_disj a List.mem_cons_self y (List.mem_cons_of_mem a hy_rest) hne) hℓ₂
        simp only [img, dif_neg hnot1, dif_neg hnot2] at heq
        exact hRest_inj x hx_rest y hy_rest ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq

/-! ### Parte 4: Teorema principal (Erdős #580 para árboles de diámetro ≤ 4) -/

/-- **Teorema (Caso diámetro ≤ 4 de Erdős #580 / Barr–Johansson–Sun):**
    Si `G` es un grafo en `n` vértices con al menos `n / 2` vértices de grado `≥ n / 2`,
    entonces `G` contiene todo árbol `T` de a lo sumo `n / 2` vértices y diámetro `≤ 4`. -/
theorem erdos_580_diam_le_four :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → (∀ u v : Fin m, T.dist u v ≤ 4) → T.IsContained G := by
  classical
  intro n G hG m hm T hT hdiam
  -- Obtenemos un centro `c` de `T` con `T.dist v c ≤ 2` para todo `v`.
  obtain ⟨c, hc⟩ := tree_diam_le_four_center T hT hdiam
  -- Definimos los conjuntos de capa 1 y capa 2 respecto al centro `c`.
  let leaves : Fin m → Finset (Fin m) :=
    fun a => Finset.univ.filter (fun ℓ => ℓ ≠ c ∧ T.Adj a ℓ)
  let I : Finset (Fin m) :=
    Finset.univ.filter (fun a => T.Adj c a ∧ (leaves a).Nonempty)
  let L0 : Finset (Fin m) :=
    Finset.univ.filter (fun a => T.Adj c a ∧ leaves a = ∅)
  let L2 : Finset (Fin m) := I.biUnion leaves
  -- Propiedades estructurales de `I`, `L0`, `leaves` (por aciclicidad de `T`).
  have hc_not_I : c ∉ I := by simp [I]
  have hc_not_L0 : c ∉ L0 := by simp [L0]
  have hc_not_leaves : ∀ a, c ∉ leaves a := by intro a; simp [leaves]
  have hI_disj_L0 : Disjoint I L0 := by
    rw [Finset.disjoint_left]
    intro a haI haL0
    have hne := (Finset.mem_filter.mp haI).2.2
    have hemp := (Finset.mem_filter.mp haL0).2.2
    exact hne.ne_empty hemp
  have hleaves_disj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (leaves a) (leaves b) := by
    intro a haI b hbI hab
    rw [Finset.disjoint_left]
    intro ℓ hℓa hℓb
    have hca : T.Adj c a := (Finset.mem_filter.mp haI).2.1
    have hcb : T.Adj c b := (Finset.mem_filter.mp hbI).2.1
    have haℓ : T.Adj a ℓ := (Finset.mem_filter.mp hℓa).2.2
    have hbℓ : T.Adj b ℓ := (Finset.mem_filter.mp hℓb).2.2
    have hℓc : ℓ ≠ c := (Finset.mem_filter.mp hℓa).2.1
    exact tree_no_four_cycle hT hca haℓ hbℓ.symm hcb.symm hℓc.symm hab
  have hL2_disj_c : c ∉ L2 := by
    simp [L2, leaves]
  have hL2_disj_N1 : ∀ a, T.Adj c a → a ∉ L2 := by
    intro a hca haL2
    rw [Finset.mem_biUnion] at haL2
    obtain ⟨b, hbI, ha_lb⟩ := haL2
    have hcb : T.Adj c b := (Finset.mem_filter.mp hbI).2.1
    have hba : T.Adj b a := (Finset.mem_filter.mp ha_lb).2.2
    exact tree_no_triangle hT hcb hba hca.symm
  -- Todo vértice `v` pertenece a `{c} ∪ I ∪ L0 ∪ L2`.
  have hcover : ∀ v : Fin m, v = c ∨ v ∈ I ∨ v ∈ L0 ∨ v ∈ L2 := by
    intro v
    have hv_le2 : T.dist v c ≤ 2 := hc v
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v c
    have hlen : p.length ≤ 2 := by omega
    cases p with
    | nil => exact Or.inl rfl
    | cons h1 rest =>
      rename_i w1
      cases rest with
      | nil =>
        -- `T.Adj v c`
        by_cases hne : (leaves v).Nonempty
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1.symm, hne⟩))
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1.symm, hne⟩)))
      | cons h2 rest2 =>
        cases rest2 with
        | nil =>
          -- `T.Adj v w1` y `T.Adj w1 c`
          by_cases hvc : v = c
          · exact Or.inl hvc
          · right; right; right
            rw [Finset.mem_biUnion]
            refine ⟨w1, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc, h1.symm⟩⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ w1, h2.symm, ?_⟩
            exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc, h1.symm⟩⟩
        | cons _ _ => simp at hlen
  -- Partición exacta de `Fin m` y conteo `1 + I.card + L0.card + ∑ a ∈ I, (leaves a).card = m`.
  have hL2_card : L2.card = ∑ a ∈ I, (leaves a).card :=
    Finset.card_biUnion fun a ha b hb hab => hleaves_disj a ha b hb hab
  have hpart : ({c} : Finset (Fin m)) ∪ I ∪ L0 ∪ L2 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases hcover v with rfl | h1 | h2 | h3
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have hcard_total : 1 + I.card + L0.card + L2.card = m := by
    have hd1 : Disjoint ({c} : Finset (Fin m)) I := by simp [hc_not_I]
    have hd2 : Disjoint (({c} : Finset (Fin m)) ∪ I) L0 := by
      rw [Finset.disjoint_union_left]
      exact ⟨by simp [hc_not_L0], hI_disj_L0⟩
    have hd3 : Disjoint (({c} : Finset (Fin m)) ∪ I ∪ L0) L2 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨by simp [hL2_disj_c], ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]
        intro a haI
        exact hL2_disj_N1 a (Finset.mem_filter.mp haI).2.1
      · rw [Finset.disjoint_left]
        intro a haL0
        exact hL2_disj_N1 a (Finset.mem_filter.mp haL0).2.1
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_singleton, Finset.card_fin] at h1
    exact h1
  -- Como cada `a ∈ I` tiene `|leaves a| ≥ 1`, tenemos `I.card ≤ L2.card` y `1 + 2·|I| + |L0| ≤ m`.
  have hI_le_L2 : I.card ≤ L2.card := by
    rw [hL2_card]
    calc
      I.card = ∑ _a ∈ I, 1 := by simp
      _ ≤ ∑ a ∈ I, (leaves a).card :=
        Finset.sum_le_sum fun a ha => Finset.card_pos.mpr (Finset.mem_filter.mp ha).2.2
  have hts_le_m : 1 + 2 * I.card + L0.card ≤ m := by omega
  have hts_le_n2 : ((1 + 2 * I.card + L0.card : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((1 + 2 * I.card + L0.card : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hts_le_m
    linarith
  -- Aplicamos el lema de doble conteo para obtener el hub `u` en `G`.
  let H : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ))
  obtain ⟨u, hu_H, hu_deg⟩ := exists_hub_for_diam4 G hG hts_le_n2
  -- 1) Elegimos `A ⊆ N_G(u) ∩ H` de tamaño `I.card` y biyección `eI : I ≃ A`.
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hu_H
  have eI : I ≃ A := Fintype.equivOfCardEq (by simp [hA_card])
  -- 2) Elegimos `A0 ⊆ N_G(u) \ A` de tamaño `L0.card` y biyección `eL0 : L0 ≃ A0`.
  have hNu_sdiff_card : L0.card ≤ (G.neighborFinset u \ A).card := by
    have hA_sub_Nu : A ⊆ G.neighborFinset u :=
      Finset.Subset.trans hA_sub Finset.inter_subset_left
    rw [Finset.card_sdiff_of_subset hA_sub_Nu, hA_card]
    omega
  obtain ⟨A0, hA0_sub, hA0_card⟩ := Finset.exists_subset_card_eq hNu_sdiff_card
  have eL0 : L0 ≃ A0 := Fintype.equivOfCardEq (by simp [hA0_card])
  -- Disjuntividad entre `u`, `A`, `A0`.
  have hu_not_A : u ∉ A := fun h =>
    ((mem_neighborFinset G u u).mp (Finset.mem_inter.mp (hA_sub h)).1).ne rfl
  have hu_not_A0 : u ∉ A0 := fun h =>
    ((mem_neighborFinset G u u).mp (Finset.mem_sdiff.mp (hA0_sub h)).1).ne rfl
  have hA_disj_A0 : Disjoint A A0 := by
    rw [Finset.disjoint_right]
    intro x hx
    exact (Finset.mem_sdiff.mp (hA0_sub hx)).2
  let used0 : Finset (Fin n) := ({u} ∪ A) ∪ A0
  have hused0_card : used0.card = 1 + I.card + L0.card := by
    have hd1 : Disjoint ({u} : Finset (Fin n)) A := by simp [hu_not_A]
    have hd2 : Disjoint (({u} : Finset (Fin n)) ∪ A) A0 := by
      rw [Finset.disjoint_union_left]
      exact ⟨by simp [hu_not_A0], hA_disj_A0⟩
    simp only [used0]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, hA_card, hA0_card]
  -- Función de imagen de centros de capa 1 (para `greedy_embed_layers`).
  let centerImg : Fin m → Fin n := fun a =>
    if h : a ∈ I then (eI ⟨a, h⟩).1 else u
  have hdeg_eq : ∀ z : Fin n, (G.neighborFinset z).card = (G.neighborSet z).ncard := by
    intro z
    rw [← Set.ncard_coe_finset (G.neighborFinset z)]
    congr 1; ext x; simp
  -- 3) Incrustamos vorazmente todas las hojas `L2` usando `greedy_embed_layers`.
  let Ilist : List (Fin m) := I.toList
  have hIlist_mem : ∀ a, a ∈ Ilist ↔ a ∈ I := fun a => Finset.mem_toList
  have hbudget : used0.card + (Ilist.map (fun a => (leaves a).card)).sum ≤ m := by
    have hsum : (Ilist.map (fun a => (leaves a).card)).sum = ∑ a ∈ I, (leaves a).card := by
      simp [Ilist]
    rw [hused0_card, hsum, ← hL2_card]
    omega
  obtain ⟨imgL2, hL2_adj, hL2_notin, hL2_inj⟩ :=
    greedy_embed_layers G leaves centerImg Ilist (Finset.nodup_toList I)
      (fun a ha b hb => hleaves_disj a ((hIlist_mem a).mp ha) b ((hIlist_mem b).mp hb))
      (fun a ha => by
        have haI : a ∈ I := (hIlist_mem a).mp ha
        rw [hdeg_eq]
        simp only [centerImg, dif_pos haI]
        have hmemH : (eI ⟨a, haI⟩).1 ∈ H := (Finset.mem_inter.mp (hA_sub (eI ⟨a, haI⟩).2)).2
        have hdeg_q : ((n : ℚ) / 2) ≤ ((G.neighborSet (eI ⟨a, haI⟩).1).ncard : ℚ) :=
          (Finset.mem_filter.mp hmemH).2
        have hm_le : (m : ℚ) ≤ ((G.neighborSet (eI ⟨a, haI⟩).1).ncard : ℚ) := le_trans hm hdeg_q
        exact_mod_cast hm_le)
      used0
      (fun a ha => by
        have haI : a ∈ I := (hIlist_mem a).mp ha
        simp only [centerImg, dif_pos haI, used0]
        exact Finset.mem_union_left A0 (Finset.mem_union_right {u} (eI ⟨a, haI⟩).2))
      hbudget
  -- Definimos la inmersión global `f : Fin m → Fin n`.
  let f : Fin m → Fin n := fun v =>
    if v = c then u
    else if h1 : v ∈ I then (eI ⟨v, h1⟩).1
    else if h2 : v ∈ L0 then (eL0 ⟨v, h2⟩).1
    else imgL2 v
  -- Evaluaciones limpias de `f` en cada capa.
  have hf_c : f c = u := by simp [f]
  have hf_I : ∀ v (hv : v ∈ I), f v = (eI ⟨v, hv⟩).1 := by
    intro v hv
    have hvc : v ≠ c := fun h => hc_not_I (h ▸ hv)
    simp [f, hvc, hv]
  have hf_L0 : ∀ v (hv : v ∈ L0), f v = (eL0 ⟨v, hv⟩).1 := by
    intro v hv
    have hvc : v ≠ c := fun h => hc_not_L0 (h ▸ hv)
    have hvI : v ∉ I := fun h => Finset.disjoint_left.mp hI_disj_L0 h hv
    simp [f, hvc, hvI, hv]
  have hf_L2 : ∀ v, v ∈ L2 → f v = imgL2 v := by
    intro v hv
    have hvc : v ≠ c := fun h => hL2_disj_c (h ▸ hv)
    have hvI : v ∉ I := fun h => hL2_disj_N1 v (Finset.mem_filter.mp h).2.1 hv
    have hvL0 : v ∉ L0 := fun h => hL2_disj_N1 v (Finset.mem_filter.mp h).2.1 hv
    simp [f, hvc, hvI, hvL0]
  -- Pertenencia a `used0` para las capas 0 y 1.
  have hmem_used0_c : f c ∈ used0 := by simp [hf_c, used0]
  have hmem_used0_I : ∀ v (hv : v ∈ I), f v ∈ used0 := by
    intro v hv
    rw [hf_I v hv]
    exact Finset.mem_union_left A0 (Finset.mem_union_right {u} (eI ⟨v, hv⟩).2)
  have hmem_used0_L0 : ∀ v (hv : v ∈ L0), f v ∈ used0 := by
    intro v hv
    rw [hf_L0 v hv]
    exact Finset.mem_union_right _ (eL0 ⟨v, hv⟩).2
  have hnotin_used0_L2 : ∀ v, v ∈ L2 → f v ∉ used0 := by
    intro v hv
    rw [hf_L2 v hv]
    obtain ⟨a, haI, hv_la⟩ := Finset.mem_biUnion.mp hv
    exact hL2_notin a ((hIlist_mem a).mpr haI) v hv_la
  -- Verificamos que `f` preserva todas las aristas de `T`.
  have hf_map : ∀ {x y : Fin m}, T.Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    have hI_adj : ∀ a (ha : a ∈ I), G.Adj u (f a) := by
      intro a ha
      rw [hf_I a ha]
      exact (mem_neighborFinset G u _).mp (Finset.mem_inter.mp (hA_sub (eI ⟨a, ha⟩).2)).1
    have hL0_adj : ∀ a (ha : a ∈ L0), G.Adj u (f a) := by
      intro a ha
      rw [hf_L0 a ha]
      exact (mem_neighborFinset G u _).mp (Finset.mem_sdiff.mp (hA0_sub (eL0 ⟨a, ha⟩).2)).1
    -- Helper: si `a ∈ I` y `ℓ ∈ L2` con `T.Adj a ℓ`, entonces `ℓ ∈ leaves a`.
    have hAdj_I_L2 : ∀ a (ha : a ∈ I) ℓ (hℓ : ℓ ∈ L2), T.Adj a ℓ → G.Adj (f a) (f ℓ) := by
      intro a ha ℓ hℓ haℓ
      have hℓc : ℓ ≠ c := fun h => hL2_disj_c (h ▸ hℓ)
      have hℓ_la : ℓ ∈ leaves a := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓc, haℓ⟩
      rw [hf_L2 ℓ hℓ]
      have h := hL2_adj a ((hIlist_mem a).mpr ha) ℓ hℓ_la
      simpa [centerImg, dif_pos ha, hf_I a ha] using h
    -- Helper: no existen aristas entre `L0` y `L2`.
    have hNo_L0_L2 : ∀ a (ha : a ∈ L0) ℓ (hℓ : ℓ ∈ L2), T.Adj a ℓ → False := by
      intro a ha ℓ hℓ haℓ
      have hℓc : ℓ ≠ c := fun h => hL2_disj_c (h ▸ hℓ)
      have hemp : leaves a = ∅ := (Finset.mem_filter.mp ha).2.2
      have hmem : ℓ ∈ leaves a := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓc, haℓ⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty ℓ hmem
    -- Helper: no existen aristas dentro de `L2`.
    have hNo_L2_L2 : ∀ x ∈ L2, ∀ y ∈ L2, T.Adj x y → False := by
      intro x hx y hy hxy'
      obtain ⟨a, haI, hx_la⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨b, hbI, hy_lb⟩ := Finset.mem_biUnion.mp hy
      have hca : T.Adj c a := (Finset.mem_filter.mp haI).2.1
      have hcb : T.Adj c b := (Finset.mem_filter.mp hbI).2.1
      have hax : T.Adj a x := (Finset.mem_filter.mp hx_la).2.2
      have hby : T.Adj b y := (Finset.mem_filter.mp hy_lb).2.2
      have hxc : x ≠ c := (Finset.mem_filter.mp hx_la).2.1
      have hyc : y ≠ c := (Finset.mem_filter.mp hy_lb).2.1
      by_cases hab : a = b
      · subst hab
        exact tree_no_triangle hT hax hxy' hby.symm
      · have hxb : x ≠ b := fun h => hL2_disj_N1 b hcb (h ▸ hx)
        have hya : y ≠ a := fun h => hL2_disj_N1 a hca (h ▸ hy)
        exact tree_no_five_cycle hT hca hax hxy' hby.symm hcb.symm
          hxc.symm hyc.symm hya.symm hab hxb
    rcases hcover x with rfl | hxI | hxL0 | hxL2 <;>
    rcases hcover y with rfl | hyI | hyL0 | hyL2
    · exact absurd rfl hxy.ne
    · rw [hf_c]; exact hI_adj y hyI
    · rw [hf_c]; exact hL0_adj y hyL0
    · obtain ⟨b, hbI, hy_lb⟩ := Finset.mem_biUnion.mp hyL2
      exact absurd (tree_no_triangle hT hxy (Finset.mem_filter.mp hy_lb).2.2.symm
        (Finset.mem_filter.mp hbI).2.1.symm) id
    · rw [hf_c]; exact (hI_adj x hxI).symm
    · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hxI).2.1 hxy
        (Finset.mem_filter.mp hyI).2.1.symm) id
    · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hxI).2.1 hxy
        (Finset.mem_filter.mp hyL0).2.1.symm) id
    · exact hAdj_I_L2 x hxI y hyL2 hxy
    · rw [hf_c]; exact (hL0_adj x hxL0).symm
    · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hxL0).2.1 hxy
        (Finset.mem_filter.mp hyI).2.1.symm) id
    · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hxL0).2.1 hxy
        (Finset.mem_filter.mp hyL0).2.1.symm) id
    · exact absurd (hNo_L0_L2 x hxL0 y hyL2 hxy) id
    · obtain ⟨a, haI, hx_la⟩ := Finset.mem_biUnion.mp hxL2
      exact absurd (tree_no_triangle hT hxy.symm (Finset.mem_filter.mp hx_la).2.2.symm
        (Finset.mem_filter.mp haI).2.1.symm) id
    · exact (hAdj_I_L2 y hyI x hxL2 hxy.symm).symm
    · exact absurd (hNo_L0_L2 y hyL0 x hxL2 hxy.symm) id
    · exact absurd (hNo_L2_L2 x hxL2 y hyL2 hxy) id
  -- Verificamos que `f` es inyectiva.
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rcases hcover x with rfl | hxI | hxL0 | hxL2 <;>
    rcases hcover y with rfl | hyI | hyL0 | hyL2
    · rfl
    · rw [hf_c, hf_I y hyI] at hxy; exact absurd (hxy ▸ (eI ⟨y, hyI⟩).2) hu_not_A
    · rw [hf_c, hf_L0 y hyL0] at hxy; exact absurd (hxy ▸ (eL0 ⟨y, hyL0⟩).2) hu_not_A0
    · exact absurd (hxy ▸ hmem_used0_c) (hnotin_used0_L2 y hyL2)
    · rw [hf_I x hxI, hf_c] at hxy; exact absurd (hxy.symm ▸ (eI ⟨x, hxI⟩).2) hu_not_A
    · rw [hf_I x hxI, hf_I y hyI] at hxy
      exact congrArg Subtype.val (eI.injective (Subtype.ext hxy))
    · rw [hf_I x hxI, hf_L0 y hyL0] at hxy
      exact absurd (hxy ▸ (eL0 ⟨y, hyL0⟩).2) (Finset.disjoint_left.mp hA_disj_A0 (eI ⟨x, hxI⟩).2)
    · exact absurd (hxy ▸ hmem_used0_I x hxI) (hnotin_used0_L2 y hyL2)
    · rw [hf_L0 x hxL0, hf_c] at hxy; exact absurd (hxy.symm ▸ (eL0 ⟨x, hxL0⟩).2) hu_not_A0
    · rw [hf_L0 x hxL0, hf_I y hyI] at hxy
      exact absurd (hxy.symm ▸ (eL0 ⟨x, hxL0⟩).2) (Finset.disjoint_left.mp hA_disj_A0 (eI ⟨y, hyI⟩).2)
    · rw [hf_L0 x hxL0, hf_L0 y hyL0] at hxy
      exact congrArg Subtype.val (eL0.injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ hmem_used0_L0 x hxL0) (hnotin_used0_L2 y hyL2)
    · exact absurd (hxy.symm ▸ hmem_used0_c) (hnotin_used0_L2 x hxL2)
    · exact absurd (hxy.symm ▸ hmem_used0_I y hyI) (hnotin_used0_L2 x hxL2)
    · exact absurd (hxy.symm ▸ hmem_used0_L0 y hyL0) (hnotin_used0_L2 x hxL2)
    · rw [hf_L2 x hxL2, hf_L2 y hyL2] at hxy
      obtain ⟨a, haI, hx_la⟩ := Finset.mem_biUnion.mp hxL2
      obtain ⟨b, hbI, hy_lb⟩ := Finset.mem_biUnion.mp hyL2
      exact hL2_inj a ((hIlist_mem a).mpr haI) b ((hIlist_mem b).mpr hbI) x hx_la y hy_lb hxy
  exact ⟨Copy.mk ⟨f, hf_map⟩ hf_inj⟩

end Erdos580
