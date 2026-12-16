import Erdos580.Bipartite

/-!
# Nuevas familias infinitas para todo `n` de Erdős #580 (100 % kernel) y corolario `n ≤ 19`

Combinando la prueba formal de **Erdős–Sós (`Erdos548.tree_free_edge_bound`)**, la normalización
exacta (`exists_normalized_host`), el pelado bipartito orientado (`BipartitePeeling`) y nuestros
teoremas de diámetro `≤ 5` y caminos/estrellas, demostramos **sin `native_decide`, sin SAT y solo
con los 3 axiomas estándar `[propext, Classical.choice, Quot.sound]`**:

1. **`erdos_580_at_most_five_internal`**: Erdős #580 para **todo `n`** y **todo árbol** con a lo
   sumo `5` vértices internos (de grado `≥ 2`).
2. **`erdos_580_diam6_caterpillars`**: Erdős #580 para **todo `n`** y **todas las orugas de
   diámetro `≤ 6`** (camino `P_5` con hasta `5` estrellas simultáneas de grado arbitrario).
3. **`erdos_580_bipartite_leaf_bound`**: Teorema maestro combinando la cota superior de Erdős–Sós
   sobre el núcleo `K` con la cota inferior del pelado bipartito orientado.
4. **`erdos_580_many_leaves`**: Erdős #580 para **todo `n`** y **todo árbol** con `f` vértices
   internos y `r = m - f` hojas tales que `2 * f ≤ r + 9` (es decir, `3 * f ≤ m + 9`).
5. **`erdos_580_at_most_six_internal`**: Erdős #580 para **todo `n`** y **todo árbol** con a lo
   sumo `6` vértices internos (incluye **todas las orugas de diámetro `≤ 7`** y todos los árboles
   con núcleo de tamaño `≤ 6`, como las arañas `(3,3,2)` con hojas arbitrarias).
6. **`erdos_580_le_19`**: **Erdős Problem #580 incondicional para todo `n ≤ 19` y todo árbol**,
   como corolario de 8 líneas (sin enumeración de árboles, sin SAT y sin `native_decide`).
7. **Puente exacto con `FormalConjectures/ErdosProblems/580.lean` (PR #7133)**: versiones con la
   hipótesis exacta `n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card`.
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos580.Infinite

/-! ### Parte 1: Bipartición de árboles, núcleo interno y caracterización de caminos -/

/-- Todo árbol finito `T` sobre `Fin m` admite una 2-coloración (bipartición) `side : Fin m → Bool`. -/
lemma tree_bipartition {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    ∃ side : Fin m → Bool, ∀ u v : Fin m, T.Adj u v → side u ≠ side v := by
  obtain ⟨r₀⟩ := hT.connected.nonempty
  refine ⟨fun v => decide (Even (T.dist r₀ v)), ?_⟩
  intro u v huv
  -- Probamos que `T.dist r₀ v = T.dist r₀ u + 1 ∨ T.dist r₀ u = T.dist r₀ v + 1`.
  have hdiff : T.dist r₀ v = T.dist r₀ u + 1 ∨ T.dist r₀ u = T.dist r₀ v + 1 := by
    obtain ⟨w0, hw0⟩ := hT.connected.exists_walk_length_eq_dist r₀ u
    let w : T.Walk r₀ u := w0.bypass
    have hw_path : w.IsPath := w0.bypass_isPath
    have hw_len : w.length = T.dist r₀ u := by
      have h1 : w.length ≤ w0.length := w0.length_bypass_le_length
      have h2 : T.dist r₀ u ≤ w.length := SimpleGraph.dist_le w
      omega
    by_cases hv : v ∈ w.support
    · right
      let w1 : T.Walk r₀ v := w.takeUntil v hv
      let w2 : T.Walk v u := w.dropUntil v hv
      have hw1_path : w1.IsPath := hw_path.takeUntil hv
      have hw2_path : w2.IsPath := hw_path.dropUntil hv
      have hlen_sum : w1.length + w2.length = w.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hw1_dist : w1.length = T.dist r₀ v := tree_path_length_eq_dist hT w1 hw1_path
      let w_edge : T.Walk v u := Walk.cons huv.symm Walk.nil
      have hw_edge_path : w_edge.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne.symm])
      have := hT.isAcyclic.subsingleton_path v u
      have heq : (⟨w2, hw2_path⟩ : T.Path v u) = ⟨w_edge, hw_edge_path⟩ := Subsingleton.elim _ _
      have hw2_len : w2.length = 1 := congrArg (fun x => x.1.length) heq
      omega
    · left
      have hv_rev : v ∉ w.reverse.support := by rw [Walk.support_reverse]; simpa using hv
      let w' : T.Walk v r₀ := Walk.cons huv.symm w.reverse
      have hw'_path : w'.IsPath := Walk.IsPath.cons hw_path.reverse hv_rev
      have hw'_dist : w'.length = T.dist v r₀ := tree_path_length_eq_dist hT w' hw'_path
      have hsymm : T.dist v r₀ = T.dist r₀ v := SimpleGraph.dist_comm
      have hrev : w.reverse.length = w.length := Walk.length_reverse w
      simp only [w', Walk.length_cons] at hw'_dist
      omega
  dsimp only
  rcases hdiff with h | h
  · rw [h]; simp [Nat.even_add_one, -Nat.not_even_iff_odd]
  · rw [h]; simp [Nat.even_add_one, -Nat.not_even_iff_odd]

/-- En todo árbol con `3 ≤ m`, el conjunto `K` de vértices internos (`2 ≤ T.degree v`) cumple:
    1) todo vértice fuera de `K` es una hoja (`T.degree w = 1`);
    2) dos hojas no pueden ser adyacentes;
    3) el único vecino de toda hoja está en `K`;
    4) si `K` es no vacío, `T.induce K` es un árbol. -/
lemma tree_internal_core_props {m : ℕ} (hm3 : 3 ≤ m)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    let K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
    (∀ w ∉ K, T.degree w = 1) ∧
    (∀ w ∉ K, ∀ z ∉ K, ¬ T.Adj w z) ∧
    (∃ parent : Fin m → Fin m, (∀ w ∉ K, parent w ∈ K) ∧
      (∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w)) ∧
    (K.Nonempty → (T.induce (K : Set (Fin m))).IsTree) := by
  dsimp only
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  have hnt : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hdeg_pos : ∀ v : Fin m, 1 ≤ T.degree v := fun v => by
    obtain ⟨u, hvu⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset T v u).mpr hvu⟩
  have hleaf : ∀ w ∉ K, T.degree w = 1 := by
    intro w hw
    have hlt : T.degree w < 2 := by
      by_contra hge; push Not at hge
      exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge⟩)
    have := hdeg_pos w; omega
  have hindep : ∀ w ∉ K, ∀ z ∉ K, ¬ T.Adj w z := by
    intro w hw z hz hwz
    obtain ⟨p1, hp1, huniq1⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf w hw)
    obtain ⟨p2, hp2, huniq2⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf z hz)
    have hz_eq : z = p1 := huniq1 z hwz
    have hw_eq : w = p2 := huniq2 w hwz.symm
    -- Como `m ≥ 3`, existe `u ∉ {w, z}`. Un camino de `w` a `u` solo puede salir hacia `z`,
    -- y desde `z` solo hacia `w` — contradicción!
    have hex_u : ∃ u : Fin m, u ≠ w ∧ u ≠ z := by
      have hcard : ({w, z} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      have hpos : 0 < (Finset.univ \ ({w, z} : Finset (Fin m))).card := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {w, z}
        have h1 : (Finset.univ ∩ ({w, z} : Finset (Fin m))).card ≤ 2 := by simpa using hcard
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hu2 := (Finset.mem_sdiff.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu2
      exact ⟨u, hu2.1, hu2.2⟩
    obtain ⟨u, huw, huz⟩ := hex_u
    obtain ⟨walk⟩ := hT.connected w u
    -- Probamos por inducción sobre `walk` que todo camino que empieza en `w` o `z` termina en `w` o `z`.
    have htrap : ∀ {a b : Fin m} (_p : T.Walk a b), (a = w ∨ a = z) → (b = w ∨ b = z) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        rintro (rfl | rfl)
        · exact ih (Or.inr ((huniq1 b hab).trans hz_eq.symm))
        · exact ih (Or.inl ((huniq2 b hab).trans hw_eq.symm))
    rcases htrap walk (Or.inl rfl) with h | h
    · exact huw h
    · exact huz h
  have hpar_ex : ∀ w : Fin m, w ∉ K → ∃ par : Fin m, par ∈ K ∧ ∀ z : Fin m, T.Adj w z → z = par := by
    intro w hw
    obtain ⟨par, hwp, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf w hw)
    have hparK : par ∈ K := by
      by_contra hnot
      exact hindep w hw par hnot hwp
    exact ⟨par, hparK, huniq⟩
  let parent : Fin m → Fin m := fun w => if hw : w ∉ K then (hpar_ex w hw).choose else w
  refine ⟨hleaf, hindep, ⟨parent, fun w hw => by simp only [parent, dif_pos hw]; exact (hpar_ex w hw).choose_spec.1,
    fun w hw => by simp only [parent, dif_pos hw]; exact (hpar_ex w hw).choose_spec.2⟩, ?_⟩
  intro hK_ne
  have hKK : Kᶜᶜ = K := compl_compl K
  have hres := Bipartite.induce_compl_indep_leaves_isTree T hT Kᶜ
    (fun w hw => hleaf w (Finset.mem_compl.mp hw))
    (fun w hw z hz => hindep w (Finset.mem_compl.mp hw) z (Finset.mem_compl.mp hz))
    (by simpa [hKK] using hK_ne)
  have hset : ((Kᶜᶜ : Finset (Fin m)) : Set (Fin m)) = (K : Set (Fin m)) := by rw [hKK]
  rwa [hset] at hres

/-- Todo árbol con `2 ≤ m` y a lo sumo `2` hojas (`T.degree v ≤ 1`) es un camino `P_m`. -/
lemma tree_two_leaves_is_path {m : ℕ} (hm2 : 2 ≤ m)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hle2 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card ≤ 2) :
    ∃ p : Fin m → Fin m, Function.Injective p ∧
      ∀ i : Fin (m - 1), T.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) := by
  have hnt : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hdeg_pos : ∀ v : Fin m, 1 ≤ T.degree v := fun v => by
    obtain ⟨u, hvu⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset T v u).mpr hvu⟩
  set L₁ : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedges : T.edgeFinset.card + 1 = m := by
    have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
  have hsplit : ∑ v : Fin m, T.degree v =
      (∑ v ∈ L₁, T.degree v) + (∑ v ∈ L₁ᶜ, T.degree v) :=
    (Finset.sum_add_sum_compl L₁ _).symm
  have hL₁_sum : ∑ v ∈ L₁, T.degree v = L₁.card := by
    have h1 : ∀ v ∈ L₁, T.degree v = 1 := fun v hv => by
      have := (Finset.mem_filter.mp hv).2; have := hdeg_pos v; omega
    rw [Finset.sum_congr rfl h1]; simp
  have hcompl_card : L₁ᶜ.card + L₁.card = m := by
    have := Finset.card_compl_add_card L₁; rwa [Fintype.card_fin] at this
  have hdeg_ge2 : ∀ v ∈ L₁ᶜ, 2 ≤ T.degree v := fun v hv => by
    by_contra hlt; push Not at hlt
    exact Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
  -- Todos los vértices tienen grado `≤ 2` y `L₁.card = 2`.
  have hdeg_le2 : ∀ v : Fin m, T.degree v ≤ 2 := by
    intro v
    by_contra hgt; push Not at hgt
    have hv_in : v ∈ L₁ᶜ := Finset.mem_compl.mpr (fun h => by have := (Finset.mem_filter.mp h).2; omega)
    have hsumC : 2 * L₁ᶜ.card + 1 ≤ ∑ u ∈ L₁ᶜ, T.degree u := by
      have h1 : ∑ u ∈ L₁ᶜ, T.degree u = T.degree v + ∑ u ∈ L₁ᶜ.erase v, T.degree u :=
        (Finset.add_sum_erase L₁ᶜ _ hv_in).symm
      have h2 : 2 * (L₁ᶜ.erase v).card ≤ ∑ u ∈ L₁ᶜ.erase v, T.degree u := by
        calc 2 * (L₁ᶜ.erase v).card = ∑ _u ∈ L₁ᶜ.erase v, 2 := by simp [mul_comm]
          _ ≤ ∑ u ∈ L₁ᶜ.erase v, T.degree u :=
            Finset.sum_le_sum (fun u hu => hdeg_ge2 u (Finset.mem_of_mem_erase hu))
      rw [Finset.card_erase_of_mem hv_in] at h2
      have hv_pos : 1 ≤ L₁ᶜ.card := Finset.card_pos.mpr ⟨v, hv_in⟩
      omega
    omega
  have hL₁_eq2 : L₁.card = 2 := by
    have hsumC : ∑ u ∈ L₁ᶜ, T.degree u = 2 * L₁ᶜ.card := by
      have h2 : ∀ u ∈ L₁ᶜ, T.degree u = 2 := fun u hu => by
        have := hdeg_ge2 u hu; have := hdeg_le2 u; omega
      rw [Finset.sum_congr rfl h2]; simp [mul_comm]
    omega
  obtain ⟨x, y, hxy, hL₁_pair⟩ := Finset.card_eq_two.mp hL₁_eq2
  have hx_deg1 : T.degree x = 1 := by
    have hx : x ∈ L₁ := by rw [hL₁_pair]; simp
    have := (Finset.mem_filter.mp hx).2; have := hdeg_pos x; omega
  have hy_deg1 : T.degree y = 1 := by
    have hy : y ∈ L₁ := by rw [hL₁_pair]; simp
    have := (Finset.mem_filter.mp hy).2; have := hdeg_pos y; omega
  obtain ⟨w0⟩ := hT.connected x y
  let w : T.Walk x y := w0.bypass
  have hw_path : w.IsPath := w0.bypass_isPath
  have hw_pos : 1 ≤ w.length := by
    by_contra h0
    exact hxy (w.eq_of_length_eq_zero (by omega))
  -- Probamos que `w` visita todos los vértices de `Fin m`.
  have hcover : ∀ z : Fin m, z ∈ w.support := by
    intro z
    by_contra hz_not
    obtain ⟨u0⟩ := hT.connected x z
    let u : T.Walk x z := u0.bypass
    let idxSet : Finset ℕ := (Finset.range (u.length + 1)).filter (fun i => u.getVert i ∈ w.support)
    have h0_mem : 0 ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image idxSet id ⟨0, h0_mem⟩
    have hi₀_le : i₀ ≤ u.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1; omega
    have hi₀_in : u.getVert i₀ ∈ w.support := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lt : i₀ < u.length := by
      by_contra hge
      have heq : i₀ = u.length := by omega
      rw [heq, Walk.getVert_length] at hi₀_in
      exact hz_not hi₀_in
    let v : Fin m := u.getVert i₀
    let z' : Fin m := u.getVert (i₀ + 1)
    have hvz' : T.Adj v z' := u.adj_getVert_succ hi₀_lt
    have hz'_not : z' ∉ w.support := by
      intro hmem
      have hmem_idx : i₀ + 1 ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
      have := hi₀_max (i₀ + 1) hmem_idx
      simp at this
    -- Localizamos `v` dentro de `w.support`.
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hi₀_in
    have hlen_supp : w.support.length = w.length + 1 := Walk.length_support w
    have hj_le : j ≤ w.length := by omega
    have hv_eq : w.getVert j = v := by
      rw [Walk.getVert_eq_support_getElem w hj_le]; exact hj_eq
    by_cases hj0 : j = 0
    · have hvx : v = x := by rw [← hv_eq, hj0, Walk.getVert_zero]
      have hadj1 : T.Adj x (w.getVert 1) := by
        simpa using w.adj_getVert_succ (by omega : 0 < w.length)
      have h1_in : w.getVert 1 ∈ w.support := Walk.getVert_mem_support w 1
      have hne_nbr : z' ≠ w.getVert 1 := fun h => hz'_not (h ▸ h1_in)
      have hsub : ({z', w.getVert 1} : Finset (Fin m)) ⊆ T.neighborFinset x := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_neighborFinset T x z').mpr (hvx ▸ hvz')
        · exact (mem_neighborFinset T x _).mpr hadj1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_nbr, SimpleGraph.card_neighborFinset_eq_degree, hx_deg1] at hcard
      omega
    · by_cases hje : j = w.length
      · have hvy : v = y := by rw [← hv_eq, hje, Walk.getVert_length]
        have hadj1 : T.Adj y (w.getVert (w.length - 1)) := by
          have h := (w.adj_getVert_succ (by omega : w.length - 1 < w.length)).symm
          have heq1 : w.length - 1 + 1 = w.length := by omega
          rw [heq1, Walk.getVert_length] at h
          exact h
        have h1_in : w.getVert (w.length - 1) ∈ w.support := Walk.getVert_mem_support w (w.length - 1)
        have hne_nbr : z' ≠ w.getVert (w.length - 1) := fun h => hz'_not (h ▸ h1_in)
        have hsub : ({z', w.getVert (w.length - 1)} : Finset (Fin m)) ⊆ T.neighborFinset y := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (mem_neighborFinset T y z').mpr (hvy ▸ hvz')
          · exact (mem_neighborFinset T y _).mpr hadj1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne_nbr, SimpleGraph.card_neighborFinset_eq_degree, hy_deg1] at hcard
        omega
      · -- `0 < j < w.length`: `v` tiene 3 vecinos distintos (`z'`, `w.getVert (j - 1)` y `w.getVert (j + 1)`).
        let n1 : Fin m := w.getVert (j - 1)
        let n2 : Fin m := w.getVert (j + 1)
        have hn1_adj : T.Adj v n1 := by
          have h := (w.adj_getVert_succ (by omega : j - 1 < w.length)).symm
          have heq1 : j - 1 + 1 = j := by omega
          rw [heq1, hv_eq] at h; exact h
        have hn2_adj : T.Adj v n2 := by
          have h := w.adj_getVert_succ (by omega : j < w.length)
          rw [hv_eq] at h; exact h
        have hn1_in : n1 ∈ w.support := Walk.getVert_mem_support w (j - 1)
        have hn2_in : n2 ∈ w.support := Walk.getVert_mem_support w (j + 1)
        have hne1 : z' ≠ n1 := fun h => hz'_not (h ▸ hn1_in)
        have hne2 : z' ≠ n2 := fun h => hz'_not (h ▸ hn2_in)
        have hne12 : n1 ≠ n2 := by
          intro h
          have h1 : n1 = w.support[j - 1]'(by omega) := Walk.getVert_eq_support_getElem w (by omega)
          have h2 : n2 = w.support[j + 1]'(by omega) := Walk.getVert_eq_support_getElem w (by omega)
          rw [h1, h2] at h
          have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h
          omega
        have hsub : ({z', n1, n2} : Finset (Fin m)) ⊆ T.neighborFinset v := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (mem_neighborFinset T v z').mpr hvz'
          · exact (mem_neighborFinset T v n1).mpr hn1_adj
          · exact (mem_neighborFinset T v n2).mpr hn2_adj
        have hcard := Finset.card_le_card hsub
        have hcard3 : ({z', n1, n2} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12]
        rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have := hdeg_le2 v
        omega
  -- Por cobertura + `Nodup`, `w.length = m - 1` y `w.getVert` define el camino hamiltoniano.
  have hsupp_len : w.support.length = m := by
    have h1 : w.support.toFinset = Finset.univ := by
      ext z; simp [hcover z]
    have h2 := List.toFinset_card_of_nodup hw_path.support_nodup
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have hw_len : w.length = m - 1 := by
    have := Walk.length_support w; omega
  refine ⟨fun i => w.getVert i.1, ?_, ?_⟩
  · intro a b hab
    dsimp only at hab
    have ha : a.1 ≤ w.length := by omega
    have hb : b.1 ≤ w.length := by omega
    rw [Walk.getVert_eq_support_getElem w ha, Walk.getVert_eq_support_getElem w hb] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw_path.support_nodup).mp hab)
  · intro i
    exact w.adj_getVert_succ (by rw [hw_len]; exact i.2)

/-! ### Parte 2: Nuevas familias infinitas para todo `n` -/

/-- **Teorema infinito 1 (`erdos_580_at_most_five_internal`):**
    Para **todo `n`** y **todo árbol `T`** de orden `m ≤ n / 2` con a lo sumo `5` vértices internos
    (de grado `≥ 2`, es decir, al menos `m - 5` hojas), `G` contiene `T`. -/
theorem erdos_580_at_most_five_internal {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hf5 : (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card ≤ 5) :
    T.IsContained G := by
  by_cases hm5 : m ≤ 5
  · -- Todo árbol de `≤ 5` vértices tiene diámetro `≤ 4 ≤ 5`.
    refine Diam5.erdos_580_diam_le_five n G hG m hm T hT ?_
    intro u v
    obtain ⟨w0, hw0⟩ := hT.connected.exists_walk_length_eq_dist u v
    let w := w0.bypass
    have h1 : T.dist u v ≤ w.length := SimpleGraph.dist_le w
    have h2 : w.length + 1 ≤ m := by
      have hnd : w.support.Nodup := w0.bypass_isPath.support_nodup
      have := List.toFinset_card_of_nodup hnd
      have hle : w.support.toFinset.card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ w.support.toFinset
      have hlen := Walk.length_support w
      omega
    omega
  · set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
    by_cases hK2 : 2 ≤ K.card
    · -- Reducimos a host normalizado par de orden `2 * k` y enfrentamos ambas cotas de Erdős–Sós.
      obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
      obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
      apply hH0_to_G
      by_contra hnot0
      have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
      obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := tree_internal_core_props (by omega) T hT
      have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
      have hlow := Bipartite.normalized_eL_lower (by omega) hm_le_k H L hL_card hS_indep hL_deg T hT hnotH
      have hup := Bipartite.normalized_eL_upper_core hm_le_k H L hL_card hL_deg T hnotH
        K hK2 (hK_tree hK_ne) parent hpar_in hleaves
      -- `4 * k ≤ 2 * (n/2 - m + 2) * (n/2) ≤ 2 * eL ≤ (K.card - 2) * (n/2) ≤ 3 * (n/2)`, contradicción!
      have hk_pos : 0 < n / 2 := by omega
      have h4k : 4 * (n / 2) ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
        have : 2 * (n / 2) ≤ (n / 2 - m + 2) * (n / 2) := Nat.mul_le_mul_right (n / 2) (by omega)
        omega
      have h3k : (K.card - 2) * (n / 2) ≤ 3 * (n / 2) := Nat.mul_le_mul_right (n / 2) (by omega)
      omega
    · -- `K.card ≤ 1`: como `m ≥ 6`, `T` tiene diámetro `≤ 2 ≤ 5` (es una estrella!).
      refine Diam5.erdos_580_diam_le_five n G hG m hm T hT ?_
      intro u v
      obtain ⟨w0, hw0⟩ := hT.connected.exists_walk_length_eq_dist u v
      let w := w0.bypass
      have hw_path : w.IsPath := w0.bypass_isPath
      have hw_dist : T.dist u v ≤ w.length := SimpleGraph.dist_le w
      by_contra hgt
      have hlen3 : 3 ≤ w.length := by omega
      -- Los vértices `w.getVert 1` y `w.getVert 2` son distintos y ambos tienen grado `≥ 2` (`∈ K`)!
      have h1_inK : w.getVert 1 ∈ K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have ha : T.Adj (w.getVert 1) (w.getVert 0) := (w.adj_getVert_succ (by omega : 0 < w.length)).symm
        have hb : T.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega : 1 < w.length)
        have hne : w.getVert 0 ≠ w.getVert 2 := by
          intro h
          rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
          have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
        have hsub : ({w.getVert 0, w.getVert 2} : Finset (Fin m)) ⊆ T.neighborFinset (w.getVert 1) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (mem_neighborFinset T _ _).mpr ha
          · exact (mem_neighborFinset T _ _).mpr hb
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
      have h2_inK : w.getVert 2 ∈ K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have ha : T.Adj (w.getVert 2) (w.getVert 1) := (w.adj_getVert_succ (by omega : 1 < w.length)).symm
        have hb : T.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega : 2 < w.length)
        have hne : w.getVert 1 ≠ w.getVert 3 := by
          intro h
          rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
          have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
        have hsub : ({w.getVert 1, w.getVert 3} : Finset (Fin m)) ⊆ T.neighborFinset (w.getVert 2) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (mem_neighborFinset T _ _).mpr ha
          · exact (mem_neighborFinset T _ _).mpr hb
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
      have hne12 : w.getVert 1 ≠ w.getVert 2 := (w.adj_getVert_succ (by omega : 1 < w.length)).ne
      have hsub : ({w.getVert 1, w.getVert 2} : Finset (Fin m)) ⊆ K := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne12] at this
      omega

/-- **Corolario (`erdos_580_diam6_caterpillars`):**
    Todas las **orugas de diámetro `≤ 6`** (camino `P_5` con estrellas de tamaño arbitrario
    colgadas simultáneamente en los `5` vértices) satisfacen Erdős #580 para **todo `n`**. -/
theorem erdos_580_diam6_caterpillars {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (spine : Finset (Fin m)) (hspine_card : spine.card ≤ 5)
    (hcat : ∀ w : Fin m, w ∉ spine → T.degree w ≤ 1) :
    T.IsContained G := by
  refine erdos_580_at_most_five_internal G hG hm T hT ?_
  have hsub : Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v) ⊆ spine := by
    intro v hv
    by_contra hnot
    have h1 := hcat v hnot
    have h2 := (Finset.mem_filter.mp hv).2
    omega
  exact (Finset.card_le_card hsub).trans hspine_card

/-- **Teorema maestro (`erdos_580_bipartite_leaf_bound`):**
    Combina la cota superior de Erdős–Sós sobre el núcleo `K` con la cota inferior del pelado
    bipartito orientado sobre un conjunto de hojas `R_B` de un lado de la bipartición. -/
theorem erdos_580_bipartite_leaf_bound {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (K : Finset (Fin m)) (hK2 : 2 ≤ K.card) (hF : (T.induce (K : Set (Fin m))).IsTree)
    (parent : Fin m → Fin m) (hpar_in : ∀ w ∉ K, parent w ∈ K)
    (hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w)
    (side : Fin m → Bool) (hbip : ∀ u v, T.Adj u v → side u ≠ side v)
    (R_B : Finset (Fin m)) (hRB_side : ∀ w ∈ R_B, side w = false)
    (hRB_leaf : ∀ w ∈ R_B, T.degree w = 1)
    (hp1 : 1 ≤ (Finset.univ.filter (fun u => side u = true)).card)
    (hq'1 : 1 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card)
    (hineq : (K.card - 2) * (n / 2) <
      (n / 2) * (n / 2 - m + R_B.card + 2) +
        ((Finset.univ.filter (fun u => side u = true)).card - 1) *
        (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, _, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  have hup := Bipartite.normalized_eL_upper_core hm_le_k H L hL_card hL_deg T hnotH
    K hK2 hF parent hpar_in hleaves
  have hlow := Bipartite.normalized_bipartite_peeling_lower hm_le_k H L hL_card hL_deg T hT hnotH
    side hbip R_B hRB_side hRB_leaf hp1 hq'1
  dsimp only at hlow
  omega

private lemma bool_not_ne_not {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_true_of_ne_false {a b : Bool} (h1 : a ≠ b) (h2 : a = false) : b = true := by
  cases a <;> cases b <;> simp_all

private lemma bool_false_of_ne_true {a b : Bool} (h1 : a ≠ b) (h2 : a = true) : b = false := by
  cases a <;> cases b <;> simp_all

/-- **Teorema infinito 2 (`erdos_580_many_leaves`):**
    Para **todo `n`** y **todo árbol `T`** de orden `m ≤ n / 2`, sean `f` el número de vértices
    internos (`2 ≤ T.degree v`) y `r = m - f` el número de hojas. Si `2 * f ≤ r + 9`
    (equivalentemente `3 * f ≤ m + 9`), entonces `G` contiene `T`. -/
theorem erdos_580_many_leaves {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hle : 2 * (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card ≤
      (m - (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card) + 9) :
    T.IsContained G := by
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  by_cases hf5 : K.card ≤ 5
  · exact erdos_580_at_most_five_internal G hG hm T hT hf5
  by_cases hdiam : ∀ u v : Fin m, T.dist u v ≤ 5
  · exact Diam5.erdos_580_diam_le_five n G hG m hm T hT hdiam
  -- Tenemos `6 ≤ K.card` y diámetro `≥ 6` (luego `m ≥ 7`).
  push Not at hdiam
  obtain ⟨u, v, huv⟩ := hdiam
  have hK6 : 6 ≤ K.card := by omega
  have hm_ge7 : 7 ≤ m := by
    obtain ⟨w0, _⟩ := hT.connected.exists_walk_length_eq_dist u v
    let w := w0.bypass
    have h1 : 6 ≤ w.length := by have := SimpleGraph.dist_le w; omega
    have h2 : w.support.toFinset.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ w.support.toFinset
    have h3 := List.toFinset_card_of_nodup w0.bypass_isPath.support_nodup
    have h4 := Walk.length_support w
    omega
  obtain ⟨hleaf, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := tree_internal_core_props (by omega) T hT
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨side0, hbip0⟩ := tree_bipartition T hT
  -- Dividimos las hojas `Kᶜ` según `side0` y elegimos el lado con más hojas (`≥ K.card - 4`).
  let R0_true : Finset (Fin m) := Kᶜ.filter (fun x => side0 x = true)
  let R0_false : Finset (Fin m) := Kᶜ.filter (fun x => side0 x = false)
  have hR0_sum : R0_true.card + R0_false.card = m - K.card := by
    have hdisj : Disjoint R0_true R0_false := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : R0_true ∪ R0_false = Kᶜ := by
      ext x; simp only [R0_true, R0_false, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; cases h : side0 x <;> simp [hx]
    rw [hunion]
    have := Finset.card_compl_add_card K; rw [Fintype.card_fin] at this; omega
  have hex_side : ∃ side : Fin m → Bool, (∀ a b, T.Adj a b → side a ≠ side b) ∧
      K.card - 4 ≤ (Kᶜ.filter (fun x => side x = false)).card := by
    by_cases h : K.card - 4 ≤ R0_false.card
    · exact ⟨side0, hbip0, h⟩
    · refine ⟨fun x => !(side0 x), fun a b hab => bool_not_ne_not (hbip0 a b hab), ?_⟩
      have heq : Kᶜ.filter (fun x => (!(side0 x)) = false) = R0_true := by
        ext x; simp only [R0_true, Finset.mem_filter, Bool.not_eq_false']
      change K.card - 4 ≤ (Kᶜ.filter (fun x => (!(side0 x)) = false)).card
      rw [heq]; omega
  obtain ⟨side, hbip, hRB_ge⟩ := hex_side
  set R_B : Finset (Fin m) := Kᶜ.filter (fun x => side x = false)
  -- Como `T.dist u v ≥ 6`, un camino simple de longitud `≥ 6` aporta `≥ 2` vértices en `K` de cada color!
  have hboth_ge2 : 2 ≤ (K.filter (fun x => side x = true)).card ∧
      2 ≤ (K.filter (fun x => side x = false)).card := by
    obtain ⟨w0, _⟩ := hT.connected.exists_walk_length_eq_dist u v
    let w : T.Walk u v := w0.bypass
    have hw_path : w.IsPath := w0.bypass_isPath
    have hw_len : 6 ≤ w.length := by have := SimpleGraph.dist_le w; omega
    have hint_inK : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → w.getVert i ∈ K := by
      intro i hi1 hi5
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have ha : T.Adj (w.getVert i) (w.getVert (i - 1)) := by
        have h := (w.adj_getVert_succ (by omega : i - 1 < w.length)).symm
        have heq1 : i - 1 + 1 = i := by omega
        rwa [heq1] at h
      have hb : T.Adj (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ (by omega : i < w.length)
      have hne : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
        intro h
        rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
      have hsub : ({w.getVert (i - 1), w.getVert (i + 1)} : Finset (Fin m)) ⊆ T.neighborFinset (w.getVert i) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr ha
        · exact (mem_neighborFinset T _ _).mpr hb
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
    have hne13 : w.getVert 1 ≠ w.getVert 3 := by
      intro h
      rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
      have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
    have hne24 : w.getVert 2 ≠ w.getVert 4 := by
      intro h
      rw [Walk.getVert_eq_support_getElem w (by omega), Walk.getVert_eq_support_getElem w (by omega)] at h
      have := (List.Nodup.getElem_inj_iff hw_path.support_nodup).mp h; omega
    have hs12 : side (w.getVert 1) ≠ side (w.getVert 2) := hbip _ _ (w.adj_getVert_succ (by omega))
    have hs23 : side (w.getVert 2) ≠ side (w.getVert 3) := hbip _ _ (w.adj_getVert_succ (by omega))
    have hs34 : side (w.getVert 3) ≠ side (w.getVert 4) := hbip _ _ (w.adj_getVert_succ (by omega))
    have hs13 : side (w.getVert 1) = side (w.getVert 3) := bool_eq_of_ne_of_ne hs12 hs23
    have hs24 : side (w.getVert 2) = side (w.getVert 4) := bool_eq_of_ne_of_ne hs23 hs34
    cases h1 : side (w.getVert 1)
    · have h3 : side (w.getVert 3) = false := hs13.symm.trans h1
      have h2 : side (w.getVert 2) = true := bool_true_of_ne_false hs12 h1
      have h4 : side (w.getVert 4) = true := hs24.symm.trans h2
      constructor
      · have hsub : ({w.getVert 2, w.getVert 4} : Finset (Fin m)) ⊆ K.filter (fun x => side x = true) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hint_inK 2 (by omega) (by omega), h2⟩
          · exact Finset.mem_filter.mpr ⟨hint_inK 4 (by omega) (by omega), h4⟩
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne24] at this
      · have hsub : ({w.getVert 1, w.getVert 3} : Finset (Fin m)) ⊆ K.filter (fun x => side x = false) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hint_inK 1 (by omega) (by omega), h1⟩
          · exact Finset.mem_filter.mpr ⟨hint_inK 3 (by omega) (by omega), h3⟩
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne13] at this
    · have h3 : side (w.getVert 3) = true := hs13.symm.trans h1
      have h2 : side (w.getVert 2) = false := bool_false_of_ne_true hs12 h1
      have h4 : side (w.getVert 4) = false := hs24.symm.trans h2
      constructor
      · have hsub : ({w.getVert 1, w.getVert 3} : Finset (Fin m)) ⊆ K.filter (fun x => side x = true) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hint_inK 1 (by omega) (by omega), h1⟩
          · exact Finset.mem_filter.mpr ⟨hint_inK 3 (by omega) (by omega), h3⟩
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne13] at this
      · have hsub : ({w.getVert 2, w.getVert 4} : Finset (Fin m)) ⊆ K.filter (fun x => side x = false) := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hint_inK 2 (by omega) (by omega), h2⟩
          · exact Finset.mem_filter.mpr ⟨hint_inK 4 (by omega) (by omega), h4⟩
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne24] at this
  have hp2 : 2 ≤ (Finset.univ.filter (fun u => side u = true)).card := by
    have hsub : K.filter (fun x => side x = true) ⊆ Finset.univ.filter (fun u => side u = true) :=
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    exact hboth_ge2.1.trans (Finset.card_le_card hsub)
  have hq'2 : 2 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
    have hsub : K.filter (fun x => side x = false) ⊆
        (Finset.univ.filter (fun u => side u = false)) \ R_B := by
      intro x hx
      have hxK := (Finset.mem_filter.mp hx).1
      have hxs := (Finset.mem_filter.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxs⟩, ?_⟩
      intro hxR
      exact Finset.mem_compl.mp (Finset.mem_filter.mp hxR).1 hxK
    exact hboth_ge2.2.trans (Finset.card_le_card hsub)
  have hm_le_k : m ≤ n / 2 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  refine erdos_580_bipartite_leaf_bound G hG hm T hT K (by omega) (hK_tree hK_ne)
    parent hpar_in hleaves side hbip R_B
    (fun w hw => (Finset.mem_filter.mp hw).2)
    (fun w hw => hleaf w (Finset.mem_compl.mp (Finset.mem_filter.mp hw).1))
    (by omega) (by omega) ?_
  have hprod_pos : 1 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
      (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) :=
    Nat.mul_pos (by omega) (by omega)
  have hmul_le : (K.card - 2) * (n / 2) ≤ (n / 2) * (n / 2 - m + R_B.card + 2) := by
    rw [mul_comm (K.card - 2) (n / 2)]
    exact Nat.mul_le_mul_left (n / 2) (by omega)
  omega

/-- **Teorema infinito 3 (`erdos_580_at_most_six_internal`):**
    Para **todo `n`** y **todo árbol `T`** de orden `m ≤ n / 2` con a lo sumo `6` vértices internos
    (incluyendo todas las orugas de diámetro `≤ 7` y todos los árboles con núcleo de tamaño `≤ 6`),
    `G` contiene `T`. -/
theorem erdos_580_at_most_six_internal {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hf6 : (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card ≤ 6) :
    T.IsContained G := by
  by_cases hm2 : m ≤ 2
  · refine Diam5.erdos_580_diam_le_five n G hG m hm T hT ?_
    intro u v
    obtain ⟨w0, _⟩ := hT.connected.exists_walk_length_eq_dist u v
    let w := w0.bypass
    have h1 : T.dist u v ≤ w.length := SimpleGraph.dist_le w
    have h2 : w.support.toFinset.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ w.support.toFinset
    have h3 : w.support.toFinset.card = w.support.length := List.toFinset_card_of_nodup w0.bypass_isPath.support_nodup
    have h4 := Walk.length_support w
    omega
  · set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
    have hleaf_eq : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = m - K.card := by
      have hdisj : Disjoint K (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : K ∪ Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = Finset.univ := by
        ext x; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      omega
    by_cases hr2 : m - K.card ≤ 2
    · obtain ⟨p, hp_inj, hp_adj⟩ := tree_two_leaves_is_path (by omega) T hT (by omega)
      exact Paths.erdos_580_all_paths G hG hm T hT p hp_inj hp_adj
    · exact erdos_580_many_leaves G hG hm T hT (by change 2 * K.card ≤ m - K.card + 9; omega)

/-! ### Parte 3: Corolario incondicional `n ≤ 19` (100 % kernel) y puente con `FormalConjectures` -/

/-- **Teorema (`erdos_580_le_19`):**
    **Erdős Problem #580 es verdadera incondicionalmente para todo `n ≤ 19` y todo árbol `T`**,
    verificado únicamente por el kernel de Lean (sin SAT, sin `native_decide`, sin enumeración de
    árboles): es corolario inmediato de `erdos_580_all_paths` + `erdos_580_at_most_six_internal`. -/
theorem erdos_580_le_19 :
    ∀ (n : ℕ), n ≤ 19 →
    ∀ (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hm9 : m ≤ 9 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  by_cases hm2 : m ≤ 2
  · exact erdos_580_at_most_six_internal G hG hm T hT
      ((Finset.card_le_univ _).trans (by simp; omega))
  · set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
    have hleaf_eq : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = m - K.card := by
      have hdisj : Disjoint K (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : K ∪ Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = Finset.univ := by
        ext x; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      omega
    by_cases hr2 : m - K.card ≤ 2
    · obtain ⟨p, hp_inj, hp_adj⟩ := tree_two_leaves_is_path (by omega) T hT (by omega)
      exact Paths.erdos_580_all_paths G hG hm T hT p hp_inj hp_adj
    · exact erdos_580_at_most_six_internal G hG hm T hT (by change K.card ≤ 6; omega)

/-- Equivalencia exacta entre la hipótesis de `FormalConjectures/ErdosProblems/580.lean` (PR #7133)
    y nuestra hipótesis `numHighDegree`. -/
lemma fc_hyp_to_numHighDegree {n : ℕ} (G : SimpleGraph (Fin n))
    (hfc : n ≤ 2 * (Finset.univ.filter (fun v : Fin n => n ≤ 2 * G.degree v)).card) :
    ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) := by
  have hdeg_eq : ∀ v : Fin n, G.degree v = (G.neighborSet v).ncard := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have hcard_eq : (Finset.univ.filter (fun v : Fin n => n ≤ 2 * G.degree v)).card = numHighDegree G := by
    rw [← Set.ncard_coe_finset]; unfold numHighDegree; congr 1; ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hdeg_eq]
    constructor
    · intro h
      have hq : (n : ℚ) ≤ ((2 * (G.neighborSet v).ncard : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq; linarith
    · intro h
      have hq : (n : ℚ) ≤ ((2 * (G.neighborSet v).ncard : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
  rw [hcard_eq] at hfc
  have hq : (n : ℚ) ≤ ((2 * numHighDegree G : ℕ) : ℚ) := by exact_mod_cast hfc
  push_cast at hq; linarith

/-- **Puente directo con `FormalConjectures/ErdosProblems/580.lean`:**
    Erdős #580 para todo `n` y todo árbol con `≤ 6` vértices internos. -/
theorem erdos_580_fc_at_most_six_internal :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree →
        (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card ≤ 6 →
        T.IsContained G := by
  intro n G hG m hm T hT hf6
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact erdos_580_at_most_six_internal G (fc_hyp_to_numHighDegree G hG) hmq T hT hf6

/-- **Puente directo con `FormalConjectures/ErdosProblems/580.lean`:**
    Erdős #580 para todo `n` y todo árbol con `2 * f ≤ r + 9` (muchas hojas). -/
theorem erdos_580_fc_many_leaves :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree →
        2 * (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card ≤
          (m - (Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)).card) + 9 →
        T.IsContained G := by
  intro n G hG m hm T hT hle
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact erdos_580_many_leaves G (fc_hyp_to_numHighDegree G hG) hmq T hT hle

/-- **Puente directo con `FormalConjectures/ErdosProblems/580.lean`:**
    Erdős #580 incondicional para todo `n ≤ 19`. -/
theorem erdos_580_fc_le_19 :
    ∀ (n : ℕ), n ≤ 19 → ∀ (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact erdos_580_le_19 n hn G (fc_hyp_to_numHighDegree G hG) m hmq T hT

/-- **Puente directo con `FormalConjectures` (`erdos_580.variants.komlos_sos`):**
    Generalización de Komlós–Sós para todo `n > 0`, todo `k` y todo árbol de diámetro `≤ 5`. -/
theorem komlos_sos_fc_diam_le_five :
    ∀ n : ℕ, 0 < n → ∀ (k : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => k ≤ G.degree v)).card →
      ∀ T : SimpleGraph (Fin k), T.IsTree →
        (∀ u v : Fin k, T.dist u v ≤ 5) → T.IsContained G := by
  intro n hn k G hG T hT hdiam
  have hdeg_eq : ∀ v : Fin n, G.degree v = (G.neighborSet v).ncard := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have hcard_eq : (Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card =
      {v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hdeg_eq]
  rw [hcard_eq] at hG
  have hGq : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℚ) := by
    have : (n : ℚ) ≤ ((2 * {v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℕ) : ℚ) := by exact_mod_cast hG
    push_cast at this; linarith
  exact Diam5.piguet_stein_diam_le_five (by omega) (by omega) G hGq T hT hdiam

end Erdos580.Infinite
