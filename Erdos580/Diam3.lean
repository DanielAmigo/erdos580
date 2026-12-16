import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Erdős Problem #580 (Conjetura de Loebl) para árboles de diámetro ≤ 3

Formalización completa y autocontenida en Lean 4 del caso de árboles de diámetro ≤ 3
(estrellas y doble-estrellas) del problema **erdos-580** de `lefttosolve.com`:

> Sea `G` un grafo simple en `n` vértices tal que al menos `n / 2` vértices tienen grado
> al menos `n / 2`. Entonces `G` contiene como subgrafo (no necesariamente inducido)
> todo árbol `T` de a lo sumo `n / 2` vértices y diámetro ≤ 3.

La definición `numHighDegree` y la firma del teorema principal coinciden exactamente con
`statements/erdos-580.lean` de `lefttosolve2/open-math-agents`, añadiendo únicamente la
hipótesis de diámetro `∀ u v : Fin m, T.dist u v ≤ 3`.

## Estructura de la demostración
1. **Arista alta-alta (`exists_high_high_edge`)**: Si `n ≥ 2` y al menos `n / 2` vértices
   tienen grado `≥ n / 2`, entonces el conjunto `H` de vértices de grado alto no puede ser
   independiente: existen `u, w ∈ H` con `G.Adj u w`.
2. **Estructura de árboles de diámetro ≤ 3 (`tree_diam_le_three_centers`)**: Todo árbol `T`
   en `m ≥ 2` vértices con diámetro `≤ 3` es una doble-estrella generalizada: existen
   `a, b` adyacentes en `T` tales que todo vértice está en `{a, b}` o es vecino de `a` o `b`.
3. **Sin triángulos ni 4-ciclos (`no_triangle`, `no_four_cycle`)**: Por aciclicidad de `T`,
   las hojas de `a` y de `b` son disjuntas y toda arista de `T` incide en `a` o en `b`.
4. **Inmersión (`erdos_580_diam_le_three`)**: Colocamos `a ↦ u`, `b ↦ w` en la arista alta-alta,
   insertamos las hojas de `a` en `N_G(u) \ {w}` y las hojas de `b` en `N_G(w) \ ({u} ∪ im(L_a))`,
   aprovechando que `deg_G(u), deg_G(w) ≥ n/2 ≥ m`.
-/

open SimpleGraph

namespace Erdos580

/-- Definición exacta de `statements/erdos-580.lean`:
    número de vértices de `G` cuyo grado es al menos `n / 2` (en `ℚ`). -/
noncomputable def numHighDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {v : Fin n | ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ)}.ncard

/-! ### Parte 1: Existencia de una arista entre dos vértices de grado alto -/

/-- En cualquier grafo `G` en `n ≥ 2` vértices con al menos `n / 2` vértices de grado `≥ n / 2`,
    existen dos vértices adyacentes `u, w` ambos de grado `≥ n / 2`. -/
lemma exists_high_high_edge {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ)) :
    ∃ u w : Fin n,
      ((n : ℚ) / 2) ≤ ((G.neighborSet u).ncard : ℚ) ∧
      ((n : ℚ) / 2) ≤ ((G.neighborSet w).ncard : ℚ) ∧
      G.Adj u w := by
  classical
  let H : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ))
  have hH_card : H.card = numHighDegree G := by
    unfold numHighDegree
    rw [← Set.ncard_coe_finset H]
    congr 1
    ext v
    simp [H]
  have hH_ge : ((n : ℚ) / 2) ≤ (H.card : ℚ) := by rwa [hH_card]
  have hH_nonempty : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : (H.card : ℚ) = 0 := by simp [hemp]
    have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  by_contra hno
  push Not at hno
  -- Ningún vértice de `H` es adyacente a otro vértice de `H`, luego `N_G(u) ⊆ Hᶜ`.
  have hsub : ∀ u ∈ H, G.neighborFinset u ⊆ Hᶜ := by
    intro u hu x hx
    rw [Finset.mem_compl]
    intro hxH
    have hu' : ((n : ℚ) / 2) ≤ ((G.neighborSet u).ncard : ℚ) := (Finset.mem_filter.mp hu).2
    have hx' : ((n : ℚ) / 2) ≤ ((G.neighborSet x).ncard : ℚ) := (Finset.mem_filter.mp hxH).2
    exact hno u x hu' hx' ((mem_neighborFinset G u x).mp hx)
  have hdeg_eq : ∀ u : Fin n, (G.neighborFinset u).card = (G.neighborSet u).ncard := by
    intro u
    rw [← Set.ncard_coe_finset (G.neighborFinset u)]
    congr 1
    ext x
    simp
  -- La cardinalidad de `Hᶜ` es `n - H.card ≤ n / 2`, pero todo `u ∈ H` tiene `deg(u) ≥ n / 2`.
  have hcompl_card : Hᶜ.card + H.card = n := by
    simp [Finset.card_compl_add_card]
  obtain ⟨u₀, hu₀⟩ := hH_nonempty
  have hu₀_deg : ((n : ℚ) / 2) ≤ ((G.neighborFinset u₀).card : ℚ) := by
    rw [hdeg_eq u₀]
    exact (Finset.mem_filter.mp hu₀).2
  have hu₀_le : ((G.neighborFinset u₀).card : ℚ) ≤ (Hᶜ.card : ℚ) := by
    exact_mod_cast Finset.card_le_card (hsub u₀ hu₀)
  have hsum_q : (Hᶜ.card : ℚ) + (H.card : ℚ) = (n : ℚ) := by exact_mod_cast hcompl_card
  have hcompl_ge : ((n : ℚ) / 2) ≤ (Hᶜ.card : ℚ) := le_trans hu₀_deg hu₀_le
  -- En particular `Hᶜ` es no vacío: elegimos un vértice `v ∈ Hᶜ`.
  have hcompl_nonempty : Hᶜ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : (Hᶜ.card : ℚ) = 0 := by simp [hemp]
    have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  obtain ⟨v, hv⟩ := hcompl_nonempty
  -- Todo `u ∈ H` satisface `N_G(u) ⊆ Hᶜ` y `|N_G(u)| ≥ n/2 = |Hᶜ|`, luego `N_G(u) = Hᶜ`,
  -- así que todo `u ∈ H` es adyacente a `v`.
  have hH_sub_Nv : H ⊆ G.neighborFinset v := by
    intro u hu
    have hu_deg : ((n : ℚ) / 2) ≤ ((G.neighborFinset u).card : ℚ) := by
      rw [hdeg_eq u]
      exact (Finset.mem_filter.mp hu).2
    have hle : Hᶜ.card ≤ (G.neighborFinset u).card := by
      have : (Hᶜ.card : ℚ) ≤ ((G.neighborFinset u).card : ℚ) := by linarith
      exact_mod_cast this
    have heq : G.neighborFinset u = Hᶜ :=
      Finset.eq_of_subset_of_card_le (hsub u hu) hle
    have hv_in : v ∈ G.neighborFinset u := by rw [heq]; exact hv
    exact (mem_neighborFinset G v u).mpr ((mem_neighborFinset G u v).mp hv_in).symm
  -- Por tanto `deg(v) ≥ |H| ≥ n / 2`, lo que fuerza `v ∈ H`, contradicción con `v ∈ Hᶜ`.
  have hv_deg : ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ) := by
    rw [← hdeg_eq v]
    have hcard_le : (H.card : ℚ) ≤ ((G.neighborFinset v).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hH_sub_Nv
    linarith
  have hv_in_H : v ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_deg⟩
  exact (Finset.mem_compl.mp hv) hv_in_H

/-! ### Parte 2: Estructura de árboles de diámetro ≤ 3 -/

/-- En un árbol, todo camino simple (`IsPath`) tiene longitud exactamente igual a la distancia. -/
lemma tree_path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have heq : (⟨p, hp⟩ : T.Path u v) = q.toPath :=
    (hT.isAcyclic.subsingleton_path u v).elim _ _
  have hlen : p.length = q.toPath.1.length := congrArg (fun x => x.1.length) heq
  have hle : p.length ≤ T.dist u v := by
    rw [hlen, ← hq]
    exact Walk.length_bypass_le_length q
  exact le_antisymm hle (T.dist_le p)

/-- Un árbol no contiene triángulos. -/
lemma tree_no_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hca : T.Adj c a) : False := by
  have hac : a ≠ c := hca.ne.symm
  have hbc_ne : b ≠ c := hbc.ne
  have hab_ne : a ≠ b := hab.ne
  let p1 : T.Path a c := ⟨Walk.cons hca.symm Walk.nil, by simp [hac]⟩
  let p2 : T.Path a c := ⟨Walk.cons hab (Walk.cons hbc Walk.nil), by
    rw [Walk.isPath_def]
    simp [hab_ne, hbc_ne, hac]⟩
  have h := congrArg (fun x => x.1.length) ((hT.isAcyclic.subsingleton_path a c).elim p1 p2)
  simp [p1, p2] at h

/-- Un árbol no contiene 4-ciclos de vértices distintos. -/
lemma tree_no_four_cycle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c d : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p1 : T.Path a d := ⟨Walk.cons hda.symm Walk.nil, by simp [hda.ne.symm]⟩
  let p2 : T.Path a d := ⟨Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil)), by
    rw [Walk.isPath_def]
    simp [hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne]⟩
  have h := congrArg (fun x => x.1.length) ((hT.isAcyclic.subsingleton_path a d).elim p1 p2)
  simp [p1, p2] at h

/-- Si un camino simple `p : T.Walk u v` tiene longitud `≤ 1`, entonces `u = v ∨ T.Adj u v`. -/
lemma eq_or_adj_of_walk_length_le_one {V : Type*} {T : SimpleGraph V}
    {u v : V} (p : T.Walk u v) (hp : p.length ≤ 1) : u = v ∨ T.Adj u v := by
  cases p with
  | nil => exact Or.inl rfl
  | cons h rest =>
    cases rest with
    | nil => exact Or.inr h
    | cons _ _ => simp at hp

/-- En un árbol `T`, si `T.Adj a b` y `q` es un camino simple de `v` a `a` que no pasa por `b`,
    y además `T.Adj b y` con `y ≠ a`, entonces `y` tampoco está en `q`, y extender `q` por
    `a → b → y` produce un camino simple de longitud `q.length + 2`. -/
lemma tree_extend_two_edges {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {v a b y : V} (q : T.Walk v a) (hq : q.IsPath)
    (hab : T.Adj a b) (hby : T.Adj b y) (hya : y ≠ a)
    (hb_not : b ∉ q.support) :
    q.length + 2 = T.dist v y := by
  -- Primero probamos `y ∉ q.support` usando unicidad de caminos entre `y` y `a`.
  have hy_not : y ∉ q.support := by
    intro hy_mem
    let suf := q.dropUntil y hy_mem
    have hsuf_path : suf.IsPath := hq.dropUntil hy_mem
    have hb_not_suf : b ∉ suf.support := fun hb_in =>
      hb_not (Walk.support_dropUntil_subset_support q hy_mem hb_in)
    let p_direct : T.Path y a := ⟨Walk.cons hby.symm (Walk.cons hab.symm Walk.nil), by
      rw [Walk.isPath_def]
      simp [hby.ne.symm, hya, hab.ne.symm]⟩
    have heq : (⟨suf, hsuf_path⟩ : T.Path y a) = p_direct :=
      (hT.isAcyclic.subsingleton_path y a).elim _ _
    have hb_in_direct : b ∈ p_direct.1.support := by simp [p_direct]
    rw [← heq] at hb_in_direct
    exact hb_not_suf hb_in_direct
  -- Concatenamos `q` con `a → b` y luego `b → y`.
  have hq1_path : (q.concat hab).IsPath := Walk.IsPath.concat hq hb_not hab
  have hy_not_q1 : y ∉ (q.concat hab).support := by
    rw [Walk.support_concat]
    simp [hy_not, hby.ne.symm]
  have hq2_path : ((q.concat hab).concat hby).IsPath :=
    Walk.IsPath.concat hq1_path hy_not_q1 hby
  have hlen := tree_path_length_eq_dist hT ((q.concat hab).concat hby) hq2_path
  simpa [Walk.length_concat, Nat.add_assoc] using hlen

/-- Todo árbol `T` en `m ≥ 2` vértices con diámetro `≤ 3` tiene una arista central `a ~ b`
    tal que todo vértice de `T` es igual a `a`, igual a `b`, o adyacente a `a` o a `b`. -/
lemma tree_diam_le_three_centers {m : ℕ} (hm : 2 ≤ m) (T : SimpleGraph (Fin m))
    (hT : T.IsTree) (hdiam : ∀ u v : Fin m, T.dist u v ≤ 3) :
    ∃ a b : Fin m, T.Adj a b ∧
      ∀ v : Fin m, v = a ∨ v = b ∨ T.Adj v a ∨ T.Adj v b := by
  classical
  -- Elegimos un par `(x, y)` que maximiza `T.dist x y`.
  have huniv : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := by
    have : Nonempty (Fin m) := hT.connected.nonempty
    exact Finset.univ_nonempty
  obtain ⟨⟨x, y⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin m)) (fun p => T.dist p.1 p.2) huniv
  have hle_max : ∀ u v : Fin m, T.dist u v ≤ T.dist x y :=
    fun u v => hmax (u, v) (Finset.mem_univ _)
  -- En un grafo conexo, `u ≠ v` implica `0 < T.dist u v`.
  have hdist_pos : ∀ {u v : Fin m}, u ≠ v → 0 < T.dist u v := by
    intro u v huv
    by_contra h0
    have hz : T.dist u v = 0 := by omega
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist u v
    rw [hz] at hw
    cases w with
    | nil => exact huv rfl
    | cons _ _ => simp at hw
  -- Como `m ≥ 2`, existen dos vértices distintos, luego `1 ≤ T.dist x y`.
  have hge1 : 1 ≤ T.dist x y := by
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
    exact le_trans (hdist_pos h01) (hle_max _ _)
  have hle3 : T.dist x y ≤ 3 := hdiam x y
  -- Dividimos según el diámetro exacto `d ∈ {1, 2, 3}`.
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist x y
  interval_cases hd : T.dist x y
  · -- Caso d = 1: todo par de vértices distintos es adyacente.
    cases p with
    | nil => simp at hp_len
    | cons hxy rest =>
      cases rest with
      | nil =>
        refine ⟨x, y, hxy, fun v => ?_⟩
        by_cases hvx : v = x
        · exact Or.inl hvx
        · right; right; left
          have h1 : T.dist v x = 1 := by
            have hpos := hdist_pos hvx
            have hle := hle_max v x
            omega
          exact (dist_eq_one_iff_adj).mp h1
      | cons _ _ => simp at hp_len
  · -- Caso d = 2: el camino `x - a - y` da una estrella con centro `a`.
    cases p with
    | nil => simp at hp_len
    | cons hxa rest1 =>
      rename_i a
      cases rest1 with
      | nil => simp at hp_len
      | cons hay rest2 =>
        cases rest2 with
        | nil =>
          have hxy_ne : x ≠ y := by
            intro h
            subst h
            simp at hd
          -- Probamos que todo vértice `v` satisface `v = a ∨ T.Adj v a`.
          refine ⟨a, x, hxa.symm, fun v => ?_⟩
          obtain ⟨q, hq_path, _⟩ := hT.existsUnique_path v a
          by_cases hx_mem : x ∈ q.support
          · -- Si `x ∈ q.support`, entonces `y ∉ q.support` (si no, contradice unicidad).
            have hy_not : y ∉ q.support := by
              intro hy_mem
              -- El sufijo de `q` desde `x` a `a` es el único camino simple `x → a` (longitud 1),
              -- y el sufijo desde `y` a `a` es `y → a` (longitud 1). Ambos son el penúltimo vértice
              -- de `q`, luego `x = y`, contradicción.
              have hx_suf : (⟨q.dropUntil x hx_mem, hq_path.dropUntil hx_mem⟩ : T.Path x a) =
                  ⟨Walk.cons hxa Walk.nil, by simp [hxa.ne]⟩ :=
                (hT.isAcyclic.subsingleton_path x a).elim _ _
              have hy_suf : (⟨q.dropUntil y hy_mem, hq_path.dropUntil hy_mem⟩ : T.Path y a) =
                  ⟨Walk.cons hay.symm Walk.nil, by simp [hay.ne.symm]⟩ :=
                (hT.isAcyclic.subsingleton_path y a).elim _ _
              have hlen_x : (q.dropUntil x hx_mem).length = 1 := by
                simpa using congrArg (fun w => w.1.length) hx_suf
              have hlen_y : (q.dropUntil y hy_mem).length = 1 := by
                simpa using congrArg (fun w => w.1.length) hy_suf
              -- Usamos que en `q.support`, `x` e `y` están ambos en el índice `q.length - 1`.
              have h1 : (q.takeUntil x hx_mem).length + (q.dropUntil x hx_mem).length = q.length := by
                rw [← Walk.length_append, Walk.take_spec]
              have h2 : (q.takeUntil y hy_mem).length + (q.dropUntil y hy_mem).length = q.length := by
                rw [← Walk.length_append, Walk.take_spec]
              have htake_eq : (q.takeUntil x hx_mem).length = (q.takeUntil y hy_mem).length := by
                omega
              have hget_x := Walk.getVert_length_takeUntil hx_mem
              have hget_y := Walk.getVert_length_takeUntil hy_mem
              rw [htake_eq] at hget_x
              exact hxy_ne (hget_x.symm.trans hget_y)
            have hq_ext := Walk.IsPath.concat hq_path hy_not hay
            have hdist := tree_path_length_eq_dist hT (q.concat hay) hq_ext
            have hle := hle_max v y
            simp only [Walk.length_concat] at hdist
            have hq_le1 : q.length ≤ 1 := by omega
            rcases eq_or_adj_of_walk_length_le_one q hq_le1 with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl hadj))
          · -- Si `x ∉ q.support`, extendemos `q` con `a → x`.
            have hq_ext := Walk.IsPath.concat hq_path hx_mem hxa.symm
            have hdist := tree_path_length_eq_dist hT (q.concat hxa.symm) hq_ext
            have hle := hle_max v x
            simp only [Walk.length_concat] at hdist
            have hq_le1 : q.length ≤ 1 := by omega
            rcases eq_or_adj_of_walk_length_le_one q hq_le1 with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl hadj))
        | cons _ _ => simp at hp_len
  · -- Caso d = 3: camino mínimo `x - a - b - y`; `a` y `b` son los dos centros.
    cases p with
    | nil => simp at hp_len
    | cons hxa rest1 =>
      rename_i a
      cases rest1 with
      | nil => simp at hp_len
      | cons hab rest2 =>
        rename_i b
        cases rest2 with
        | nil => simp at hp_len
        | cons hby rest3 =>
          cases rest3 with
          | nil =>
            -- Como `dist x y = 3`, el camino `x - a - b - y` es simple, luego `y ≠ a` y `x ≠ b`.
            have hya : y ≠ a := by
              intro h; subst h
              have : T.dist x y ≤ 1 := T.dist_le (Walk.cons hxa Walk.nil)
              omega
            have hxb : x ≠ b := by
              intro h; subst h
              have : T.dist x y ≤ 1 := T.dist_le (Walk.cons hby Walk.nil)
              omega
            refine ⟨a, b, hab, fun v => ?_⟩
            obtain ⟨q, hq_path, _⟩ := hT.existsUnique_path v a
            by_cases hb_mem : b ∈ q.support
            · -- `b` está en el camino `v → a`: el prefijo `q'` de `v` a `b` no contiene `a`.
              let q' := q.takeUntil b hb_mem
              have hq'_path : q'.IsPath := hq_path.takeUntil hb_mem
              have ha_not : a ∉ q'.support := by
                intro ha_in
                have hsup : q.support = q'.support ++ (q.dropUntil b hb_mem).support.tail := by
                  conv_lhs => rw [← Walk.take_spec q hb_mem]
                  exact Walk.support_append q' (q.dropUntil b hb_mem)
                have hnodup := hq_path.support_nodup
                rw [hsup, List.nodup_append] at hnodup
                have ha_tail : a ∈ (q.dropUntil b hb_mem).support.tail := by
                  cases hd : q.dropUntil b hb_mem with
                  | nil => exact absurd rfl hab.ne.symm
                  | cons _ rest =>
                    simp only [Walk.support_cons, List.tail_cons]
                    exact Walk.end_mem_support rest
                exact hnodup.2.2 a ha_in a ha_tail rfl
              have hdist := tree_extend_two_edges hT q' hq'_path hab.symm hxa.symm hxb ha_not
              have hle := hdiam v x
              have hq'_le1 : q'.length ≤ 1 := by omega
              rcases eq_or_adj_of_walk_length_le_one q' hq'_le1 with rfl | hadj
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr hadj))
            · -- `b ∉ q.support`: extendemos `q` por `a → b → y`.
              have hdist := tree_extend_two_edges hT q hq_path hab hby hya hb_mem
              have hle := hdiam v y
              have hq_le1 : q.length ≤ 1 := by omega
              rcases eq_or_adj_of_walk_length_le_one q hq_le1 with rfl | hadj
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl hadj))
          | cons _ _ => simp at hp_len

/-! ### Parte 3: Teorema principal (Erdős #580 para árboles de diámetro ≤ 3) -/

/-- **Teorema (Caso diámetro ≤ 3 de Erdős #580 / Conjetura de Loebl):**
    Si `G` es un grafo en `n` vértices con al menos `n / 2` vértices de grado `≥ n / 2`,
    entonces `G` contiene todo árbol `T` de a lo sumo `n / 2` vértices y diámetro `≤ 3`. -/
theorem erdos_580_diam_le_three :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → (∀ u v : Fin m, T.dist u v ≤ 3) → T.IsContained G := by
  classical
  intro n G hG m hm T hT hdiam
  -- Como `T` es un árbol, `m ≥ 1`, luego `n ≥ 2`.
  have hm_pos : 1 ≤ m := by
    obtain ⟨⟨_, hk⟩⟩ := hT.connected.nonempty
    omega
  have hn_ge2 : 2 ≤ n := by
    have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
    have h2 : (2 : ℚ) ≤ (n : ℚ) := by linarith
    exact_mod_cast h2
  -- Caso trivial `m = 1`: el árbol tiene un único vértice sin aristas.
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨Copy.mk ⟨fun _ => ⟨0, by omega⟩, ?_⟩ ?_⟩
    · intro x y hxy
      exact absurd (Subsingleton.elim x y) hxy.ne
    · intro x y _
      exact Subsingleton.elim x y
  -- Caso principal `m ≥ 2`: doble-estrella con arista central `a ~ b` y arista alta-alta `u ~ w`.
  have hm2 : 2 ≤ m := by omega
  obtain ⟨u, w, hu_deg, hw_deg, huw⟩ := exists_high_high_edge hn_ge2 G hG
  obtain ⟨a, b, hab, hcover⟩ := tree_diam_le_three_centers hm2 T hT hdiam
  -- Definimos los conjuntos de hojas `La` (vecinos de `a` salvo `b`) y `Lb` (vecinos de `b` salvo `a`).
  let La : Finset (Fin m) := Finset.univ.filter (fun v => v ≠ b ∧ T.Adj v a)
  let Lb : Finset (Fin m) := Finset.univ.filter (fun v => v ≠ a ∧ T.Adj v b)
  have hLa_disj_Lb : Disjoint La Lb := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact tree_no_triangle hT (Finset.mem_filter.mp hv1).2.2 hab (Finset.mem_filter.mp hv2).2.2.symm
  have ha_not_La : a ∉ La := by simp [La]
  have hb_not_La : b ∉ La := by simp [La]
  have ha_not_Lb : a ∉ Lb := by simp [Lb]
  have hb_not_Lb : b ∉ Lb := by simp [Lb]
  -- Partición exacta de `Fin m` en `{a, b} ∪ La ∪ Lb`.
  have hpart : ({a, b} : Finset (Fin m)) ∪ La ∪ Lb = Finset.univ := by
    ext v
    dsimp only [La, Lb]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases hcover v with rfl | rfl | hva | hvb
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · by_cases hvb' : v = b
      · exact Or.inl (Or.inl (Or.inr hvb'))
      · exact Or.inl (Or.inr ⟨hvb', hva⟩)
    · by_cases hva' : v = a
      · exact Or.inl (Or.inl (Or.inl hva'))
      · exact Or.inr ⟨hva', hvb⟩
  -- Conteo de vértices: `2 + La.card + Lb.card = m`.
  have hcard_part : 2 + La.card + Lb.card = m := by
    have hdisj1 : Disjoint ({a, b} : Finset (Fin m)) La := by
      rw [Finset.disjoint_left]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ha_not_La
      · exact hb_not_La
    have hdisj2 : Disjoint (({a, b} : Finset (Fin m)) ∪ La) Lb := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, hLa_disj_Lb⟩
      rw [Finset.disjoint_left]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ha_not_Lb
      · exact hb_not_Lb
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_pair hab.ne, Finset.card_fin] at h1
    exact h1
  -- Cotas de grado en `G`: `deg(u) ≥ m` y `deg(w) ≥ m`.
  have hdeg_eq : ∀ z : Fin n, (G.neighborFinset z).card = (G.neighborSet z).ncard := by
    intro z
    rw [← Set.ncard_coe_finset (G.neighborFinset z)]
    congr 1; ext x; simp
  have hu_ge_m : m ≤ (G.neighborFinset u).card := by
    have : (m : ℚ) ≤ ((G.neighborFinset u).card : ℚ) := by
      rw [hdeg_eq u]; linarith
    exact_mod_cast this
  have hw_ge_m : m ≤ (G.neighborFinset w).card := by
    have : (m : ℚ) ≤ ((G.neighborFinset w).card : ℚ) := by
      rw [hdeg_eq w]; linarith
    exact_mod_cast this
  -- 1) Elegimos un subconjunto `A ⊆ N_G(u) \ {w}` de tamaño `La.card`.
  have hw_in_Nu : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr huw
  have hNu_erase_card : La.card ≤ ((G.neighborFinset u).erase w).card := by
    rw [Finset.card_erase_of_mem hw_in_Nu]
    omega
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hNu_erase_card
  -- 2) Elegimos un subconjunto `B ⊆ (N_G(w) \ {u}) \ A` de tamaño `Lb.card`.
  have hu_in_Nw : u ∈ G.neighborFinset w := (mem_neighborFinset G w u).mpr huw.symm
  have hNw_sdiff_card : Lb.card ≤ (((G.neighborFinset w).erase u) \ A).card := by
    have h1 : (((G.neighborFinset w).erase u) \ A).card + A.card ≥
        ((G.neighborFinset w).erase u).card := by
      have := Finset.card_sdiff_add_card_inter ((G.neighborFinset w).erase u) A
      have hint : (((G.neighborFinset w).erase u) ∩ A).card ≤ A.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    rw [Finset.card_erase_of_mem hu_in_Nw, hA_card] at h1
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hNw_sdiff_card
  -- Construimos biyecciones `eA : La ≃ A` y `eB : Lb ≃ B`.
  have eA : La ≃ A := Fintype.equivOfCardEq (by simp [hA_card])
  have eB : Lb ≃ B := Fintype.equivOfCardEq (by simp [hB_card])
  -- Propiedades de pertenencia y disjuntividad de `u, w, A, B`.
  have hu_not_A : u ∉ A := fun h =>
    ((mem_neighborFinset G u u).mp (Finset.erase_subset w _ (hA_sub h))).ne rfl
  have hw_not_A : w ∉ A := fun h => (Finset.mem_erase.mp (hA_sub h)).1 rfl
  have hu_not_B : u ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB_sub h)).1).1 rfl
  have hw_not_B : w ∉ B := fun h =>
    ((mem_neighborFinset G w w).mp
      (Finset.erase_subset u _ (Finset.mem_sdiff.mp (hB_sub h)).1)).ne rfl
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro x hxB
    exact (Finset.mem_sdiff.mp (hB_sub hxB)).2
  -- Definimos la inmersión `f : Fin m → Fin n`.
  let f : Fin m → Fin n := fun v =>
    if v = a then u
    else if v = b then w
    else if h1 : v ∈ La then (eA ⟨v, h1⟩).1
    else if h2 : v ∈ Lb then (eB ⟨v, h2⟩).1
    else u
  -- Evaluaciones limpias de `f` en cada región de la partición.
  have hf_a : f a = u := by simp [f]
  have hf_b : f b = w := by simp [f, hab.ne.symm]
  have hf_La : ∀ v (hv : v ∈ La), f v = (eA ⟨v, hv⟩).1 := by
    intro v hv
    have hva : v ≠ a := fun h => ha_not_La (h ▸ hv)
    have hvb : v ≠ b := fun h => hb_not_La (h ▸ hv)
    simp [f, hva, hvb, hv]
  have hf_Lb : ∀ v (hv : v ∈ Lb), f v = (eB ⟨v, hv⟩).1 := by
    intro v hv
    have hva : v ≠ a := fun h => ha_not_Lb (h ▸ hv)
    have hvb : v ≠ b := fun h => hb_not_Lb (h ▸ hv)
    have hvLa : v ∉ La := fun h => Finset.disjoint_left.mp hLa_disj_Lb h hv
    simp [f, hva, hvb, hvLa, hv]
  -- Clasificación de cada vértice de `Fin m`.
  have hcases : ∀ v : Fin m, v = a ∨ v = b ∨ v ∈ La ∨ v ∈ Lb := by
    intro v
    have hv : v ∈ ({a, b} : Finset (Fin m)) ∪ La ∪ Lb := by rw [hpart]; exact Finset.mem_univ v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    tauto
  -- Verificamos que `f` es un homomorfismo de grafos (`T.Adj x y → G.Adj (f x) (f y)`).
  have hf_map : ∀ {x y : Fin m}, T.Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    have hA_adj : ∀ v (hv : v ∈ La), G.Adj u (f v) := by
      intro v hv
      rw [hf_La v hv]
      exact (mem_neighborFinset G u _).mp (Finset.erase_subset w _ (hA_sub (eA ⟨v, hv⟩).2))
    have hB_adj : ∀ v (hv : v ∈ Lb), G.Adj w (f v) := by
      intro v hv
      rw [hf_Lb v hv]
      exact (mem_neighborFinset G w _).mp
        (Finset.erase_subset u _ (Finset.mem_sdiff.mp (hB_sub (eB ⟨v, hv⟩).2)).1)
    rcases hcases x with rfl | rfl | hxLa | hxLb <;>
    rcases hcases y with rfl | rfl | hyLa | hyLb
    · exact absurd rfl hxy.ne
    · rw [hf_a, hf_b]; exact huw
    · rw [hf_a]; exact hA_adj y hyLa
    · exact absurd (tree_no_triangle hT hxy (Finset.mem_filter.mp hyLb).2.2 hab.symm) id
    · rw [hf_b, hf_a]; exact huw.symm
    · exact absurd rfl hxy.ne
    · exact absurd (tree_no_triangle hT hxy (Finset.mem_filter.mp hyLa).2.2 hab) id
    · rw [hf_b]; exact hB_adj y hyLb
    · rw [hf_a]; exact (hA_adj x hxLa).symm
    · exact absurd (tree_no_triangle hT hxy hab.symm (Finset.mem_filter.mp hxLa).2.2.symm) id
    · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hxLa).2.2.symm hxy
        (Finset.mem_filter.mp hyLa).2.2) id
    · have hxa : T.Adj x a := (Finset.mem_filter.mp hxLa).2.2
      have hyb : T.Adj y b := (Finset.mem_filter.mp hyLb).2.2
      have hx_ne_b : x ≠ b := (Finset.mem_filter.mp hxLa).2.1
      have hy_ne_a : y ≠ a := (Finset.mem_filter.mp hyLb).2.1
      exact absurd (tree_no_four_cycle hT hxa.symm hxy hyb hab.symm hy_ne_a.symm hx_ne_b) id
    · exact absurd (tree_no_triangle hT hxy hab (Finset.mem_filter.mp hxLb).2.2.symm) id
    · rw [hf_b]; exact (hB_adj x hxLb).symm
    · have hxb : T.Adj x b := (Finset.mem_filter.mp hxLb).2.2
      have hya : T.Adj y a := (Finset.mem_filter.mp hyLa).2.2
      have hx_ne_a : x ≠ a := (Finset.mem_filter.mp hxLb).2.1
      have hy_ne_b : y ≠ b := (Finset.mem_filter.mp hyLa).2.1
      exact absurd (tree_no_four_cycle hT hya.symm hxy.symm hxb hab.symm hx_ne_a.symm hy_ne_b) id
    · exact absurd (tree_no_triangle hT (Finset.mem_filter.mp hxLb).2.2.symm hxy
        (Finset.mem_filter.mp hyLb).2.2) id
  -- Verificamos que `f` es inyectiva.
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rcases hcases x with rfl | rfl | hxLa | hxLb <;>
    rcases hcases y with rfl | rfl | hyLa | hyLb
    · rfl
    · rw [hf_a, hf_b] at hxy; exact absurd hxy huw.ne
    · rw [hf_a, hf_La y hyLa] at hxy; exact absurd (hxy ▸ (eA ⟨y, hyLa⟩).2) hu_not_A
    · rw [hf_a, hf_Lb y hyLb] at hxy; exact absurd (hxy ▸ (eB ⟨y, hyLb⟩).2) hu_not_B
    · rw [hf_b, hf_a] at hxy; exact absurd hxy huw.ne.symm
    · rfl
    · rw [hf_b, hf_La y hyLa] at hxy; exact absurd (hxy ▸ (eA ⟨y, hyLa⟩).2) hw_not_A
    · rw [hf_b, hf_Lb y hyLb] at hxy; exact absurd (hxy ▸ (eB ⟨y, hyLb⟩).2) hw_not_B
    · rw [hf_La x hxLa, hf_a] at hxy; exact absurd (hxy.symm ▸ (eA ⟨x, hxLa⟩).2) hu_not_A
    · rw [hf_La x hxLa, hf_b] at hxy; exact absurd (hxy.symm ▸ (eA ⟨x, hxLa⟩).2) hw_not_A
    · rw [hf_La x hxLa, hf_La y hyLa] at hxy
      have hsub_eq : eA ⟨x, hxLa⟩ = eA ⟨y, hyLa⟩ := Subtype.ext hxy
      exact congrArg Subtype.val (eA.injective hsub_eq)
    · rw [hf_La x hxLa, hf_Lb y hyLb] at hxy
      exact absurd (hxy ▸ (eB ⟨y, hyLb⟩).2) (Finset.disjoint_left.mp hAB_disj (eA ⟨x, hxLa⟩).2)
    · rw [hf_Lb x hxLb, hf_a] at hxy; exact absurd (hxy.symm ▸ (eB ⟨x, hxLb⟩).2) hu_not_B
    · rw [hf_Lb x hxLb, hf_b] at hxy; exact absurd (hxy.symm ▸ (eB ⟨x, hxLb⟩).2) hw_not_B
    · rw [hf_Lb x hxLb, hf_La y hyLa] at hxy
      exact absurd (hxy.symm ▸ (eB ⟨x, hxLb⟩).2) (Finset.disjoint_left.mp hAB_disj (eA ⟨y, hyLa⟩).2)
    · rw [hf_Lb x hxLb, hf_Lb y hyLb] at hxy
      have hsub_eq : eB ⟨x, hxLb⟩ = eB ⟨y, hyLb⟩ := Subtype.ext hxy
      exact congrArg Subtype.val (eB.injective hsub_eq)
  exact ⟨Copy.mk ⟨f, hf_map⟩ hf_inj⟩

end Erdos580
