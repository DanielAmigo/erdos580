import Erdos580.Spiders
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Orugas de dos estrellas (Piguet–Stein 2008), números de Ramsey de árboles y grafos sin `C₄`

En este módulo completamos la segunda mitad del artículo de **Piguet y Stein (2008, *Electron. J.
Combin.* 15, #R106)** y añadimos el corolario de Ramsey y el teorema para grafos sin `C₄`:

1. **`TwoStarCaterpillar`**: descomposición de un árbol `T` en `m` vértices como un camino central
   ("cuerpo") `p` de longitud `a + c + e` más dos estrellas pegadas en los vértices `p a` y
   `p (a + c)` (las "articulaciones", a distancia `c` sobre `p`), con `ℓ = m - 1 - (a + c + e)`
   hojas fuera de `p`. Coincide con la familia `𝒯(k, ℓ, c)` de Piguet–Stein.
2. **`piguet_stein_two_star_even_of_path`** (Lema 4 de Piguet–Stein 2008): para **todo `n, k`**, si
   `G` tiene `S` independiente y un camino de longitud `k`, entonces contiene toda oruga de dos
   estrellas con `c` par y `c ≤ ℓ`.
3. **`erdos_580_two_star_caterpillar_even`**: **familia infinita incondicional para todo `n`** en
   Erdős #580 (diámetro arbitrariamente grande): toda oruga de dos estrellas con distancia par
   `c ≤ ℓ` entre articulaciones está contenida en `G`.
4. **`piguet_stein_two_star_odd_of_path`** y **`piguet_stein_two_star_caterpillars_of_path`**
   (Lema 5 y Teorema 2 de Piguet–Stein 2008): caso `c` impar bajo las hipótesis `(i)`/`(ii)` de
   Piguet–Stein, mediante rotación de Pósa/Woodall sobre un camino que maximiza `|V(Q) ∩ L|` (e
   incluyendo rotación de ciclo en el caso límite `x_m ~ x_0 ∈ L`).
5. **`piguet_stein_ramsey_diam_le_five`**: **cota incondicional de Ramsey** `r(T₁, T₂) ≤ k + m`
   para todo par de árboles `T₁` (`k` aristas) y `T₂` (`m` aristas) de diámetro `≤ 5` (Corolario 3
   de Piguet–Stein 2008), más la reducción general `ramsey_of_komlos_sos`.
6. **`erdos_580_c4_free`** y **`erdos_580_fc_c4_free`**: todo grafo sin `C₄` (en particular de
   *girth* `≥ 5` o `≥ 7`) satisface Erdős #580 para **todo `n`** y **todo árbol `T`**, vía cota de
   Reiman/Kővári–Sós–Turán + Cauchy–Schwarz (`n ≤ 6`) y `erdos_580_le_21`.
-/

open SimpleGraph
open scoped Classical

namespace Erdos580.Caterpillars

/-! ### Parte 1: Estructura `TwoStarCaterpillar` y extensión greedy desde el cuerpo -/

/-- Una oruga de dos estrellas `C(a, b, c, d, e) ∈ 𝒯(k, ℓ, c)` en `m` vértices:
    tiene un camino simple central `p` de longitud `a + c + e`, dos articulaciones `p a` y
    `p (a + c)`, y todo vértice fuera de `im(p)` es una hoja adyacente únicamente a `p a` o
    únicamente a `p (a + c)`. -/
structure TwoStarCaterpillar {m : ℕ} (T : SimpleGraph (Fin m)) (a c e : ℕ) where
  p : Fin (a + c + e + 1) → Fin m
  hp : Paths.IsSimplePath T (a + c + e) p
  hstar : ∀ w : Fin m, w ∉ Finset.univ.image p →
    (∀ z : Fin m, T.Adj w z → z = p ⟨a, by omega⟩) ∨
    (∀ z : Fin m, T.Adj w z → z = p ⟨a + c, by omega⟩)

/-- Número de hojas fuera del cuerpo: `ℓ = m - (a + c + e + 1)`. -/
lemma TwoStarCaterpillar.body_card_le {m a c e : ℕ} {T : SimpleGraph (Fin m)}
    (C : TwoStarCaterpillar T a c e) : a + c + e + 1 ≤ m := by
  have := Fintype.card_le_of_injective C.p C.hp.1
  simpa using this

/-- Si incrustamos el cuerpo `p` en un subcamino desplazado `q (i + t)` de un camino simple `q` de
    longitud `Llen` en `G` de modo que ambas articulaciones caigan en vértices de grado `≥ m - 1`,
    entonces `T` se incrusta en `G`. -/
lemma embed_two_star_of_shift {n m k Llen a c e : ℕ} (hmk : m ≤ k + 1)
    {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (C : TwoStarCaterpillar T a c e)
    {q : Fin (Llen + 1) → Fin n} (hq : Paths.IsSimplePath G Llen q)
    (t : ℕ) (ht : a + c + e + t ≤ Llen)
    (hjoint1 : k ≤ (G.neighborFinset (q ⟨a + t, by omega⟩)).card)
    (hjoint2 : k ≤ (G.neighborFinset (q ⟨a + c + t, by omega⟩)).card) :
    T.IsContained G := by
  have hbody_le := C.body_card_le
  let K : Finset (Fin m) := Finset.univ.image C.p
  have hmem_idx : ∀ x ∈ K, ∃ i : Fin (a + c + e + 1), C.p i = x := fun x hx => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, hi⟩
  let idxOf : Fin m → Fin (a + c + e + 1) := fun x =>
    if hx : x ∈ K then (hmem_idx x hx).choose else ⟨0, by omega⟩
  have hidxOf_spec : ∀ x (hx : x ∈ K), C.p (idxOf x) = x := fun x hx => by
    simp only [idxOf, dif_pos hx]; exact (hmem_idx x hx).choose_spec
  have hidxOf_p : ∀ i : Fin (a + c + e + 1), idxOf (C.p i) = i := fun i =>
    C.hp.1 (hidxOf_spec (C.p i) (Finset.mem_image_of_mem C.p (Finset.mem_univ i)))
  let parent : Fin m → Fin m := fun w =>
    if ∀ z : Fin m, T.Adj w z → z = C.p ⟨a, by omega⟩
    then C.p ⟨a, by omega⟩
    else C.p ⟨a + c, by omega⟩
  have hpar_in : ∀ w ∉ K, parent w ∈ K := by
    intro w _; unfold parent; split_ifs
    · exact Finset.mem_image_of_mem C.p (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem C.p (Finset.mem_univ _)
  have hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w := by
    intro w hw z hadj
    unfold parent
    split_ifs with h1
    · exact h1 z hadj
    · rcases C.hstar w hw with h | h
      · exact absurd h h1
      · exact h z hadj
  let φ : Fin m → Fin n := fun x => q ⟨(idxOf x).1 + t, by omega⟩
  refine Diam5.extend_embedding_leaves T G K parent hpar_in hleaves φ ?_ ?_ ?_
  · intro x hx y hy hxy
    have hqeq := congrArg Fin.val (hq.1 hxy)
    dsimp at hqeq
    have heq : idxOf x = idxOf y := Fin.ext (by omega)
    rw [← hidxOf_spec x hx, ← hidxOf_spec y hy, heq]
  · intro x hx y hy hadj
    have hx' : C.p (idxOf x) = x := hidxOf_spec x hx
    have hy' : C.p (idxOf y) = y := hidxOf_spec y hy
    have hadj' : T.Adj (C.p (idxOf x)) (C.p (idxOf y)) := by rwa [hx', hy']
    rcases Paths.tree_simplePath_adj_consecutive hT C.hp (idxOf x) (idxOf y) hadj' with h | h
    · have hqadj := hq.2 ⟨(idxOf x).1 + t, by omega⟩
      convert hqadj using 2 <;> (ext; simp; try omega)
    · have hqadj := (hq.2 ⟨(idxOf y).1 + t, by omega⟩).symm
      convert hqadj using 2 <;> (ext; simp; try omega)
  · intro w _
    have hpar_eq : parent w = C.p ⟨a, by omega⟩ ∨ parent w = C.p ⟨a + c, by omega⟩ := by
      dsimp only [parent]; split_ifs <;> simp
    rcases hpar_eq with hpar | hpar
    · have hφ1 : φ (C.p ⟨a, by omega⟩) = q ⟨a + t, by omega⟩ :=
        congrArg q (Fin.ext (by dsimp; rw [hidxOf_p]))
      rw [hpar, hφ1]; exact le_trans (by omega) hjoint1
    · have hφ2 : φ (C.p ⟨a + c, by omega⟩) = q ⟨a + c + t, by omega⟩ :=
        congrArg q (Fin.ext (by dsimp; rw [hidxOf_p]))
      rw [hpar, hφ2]; exact le_trans (by omega) hjoint2

/-! ### Parte 2: Lema 4 de Piguet–Stein (2008) — Caso `c` par -/

/-- En una sucesión booleana de longitud `c` par donde no hay dos `false` consecutivos, si los
    extremos tienen valor distinto entonces existen dos `true` consecutivos. -/
private lemma exists_consec_true_of_even_diff :
    ∀ (c : ℕ), c % 2 = 0 →
      ∀ (P : ℕ → Prop),
      (∀ i < c, ¬ P i → P (i + 1)) →
      (P 0 ↔ ¬ P c) →
      ∃ s < c, P s ∧ P (s + 1) := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro heven P hnoFF hdiff
    by_cases hc0 : c = 0
    · subst hc0; exfalso
      by_cases h0 : P 0
      · exact (hdiff.mp h0) h0
      · exact h0 (hdiff.mpr h0)
    have hc2 : 2 ≤ c := by omega
    by_cases h01 : P 0 ∧ P 1
    · exact ⟨0, by omega, h01⟩
    by_cases h12 : P 1 ∧ P 2
    · exact ⟨1, by omega, h12⟩
    -- Como no hay dos `false` consecutivos ni dos `true` consecutivos en `0, 1, 2`, `P 0 ↔ P 2`!
    have h02 : P 0 ↔ P 2 := by
      by_cases hP0 : P 0
      · have hnotP1 : ¬ P 1 := fun h => h01 ⟨hP0, h⟩
        have hP2 : P 2 := hnoFF 1 (by omega) hnotP1
        exact ⟨fun _ => hP2, fun _ => hP0⟩
      · have hP1 : P 1 := hnoFF 0 (by omega) hP0
        have hnotP2 : ¬ P 2 := fun h => h12 ⟨hP1, h⟩
        exact ⟨fun h => absurd h hP0, fun h => absurd h hnotP2⟩
    have hdiff2 : P 2 ↔ ¬ P c := h02.symm.trans hdiff
    obtain ⟨s', hs', hPs', hPs'1⟩ :=
      ih (c - 2) (by omega) (by omega) (fun i => P (i + 2))
        (fun i hi hni => by
          have := hnoFF (i + 2) (by omega) hni
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (by
          have hceq : c - 2 + 2 = c := by omega
          simpa [hceq] using hdiff2)
    refine ⟨s' + 2, by omega, hPs', ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPs'1

/-- **Lema 4 de Piguet–Stein (2008, *Electron. J. Combin.* 15, #R106):**
    Si `G` tiene el conjunto `S = {v | deg v < k}` independiente y contiene un camino simple `q` de
    longitud `k`, entonces contiene toda oruga de dos estrellas `C(a, b, c, d, e)` de a lo sumo
    `k + 1` vértices con `c` par y `a + c + e + c ≤ k` (es decir, `c ≤ ℓ` cuando `m = k + 1`). -/
theorem piguet_stein_two_star_even_of_path {n m k a c e : ℕ}
    (hmk : m ≤ k + 1) (heven : c % 2 = 0) (hcℓ : a + c + e + c ≤ k)
    {G : SimpleGraph (Fin n)}
    (hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < k →
      (G.neighborFinset y).card < k → ¬ G.Adj x y)
    {q : Fin (k + 1) → Fin n} (hq : Paths.IsSimplePath G k q)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) (C : TwoStarCaterpillar T a c e) :
    T.IsContained G := by
  let inL : Fin n → Prop := fun v => k ≤ (G.neighborFinset v).card
  have hnoSS : ∀ i : ℕ, (hi : i < k) → ¬ inL (q ⟨i, by omega⟩) → inL (q ⟨i + 1, by omega⟩) := by
    intro i hi hni
    by_contra hni1
    have hlt1 : (G.neighborFinset (q ⟨i, by omega⟩)).card < k := Nat.lt_of_not_ge hni
    have hlt2 : (G.neighborFinset (q ⟨i + 1, by omega⟩)).card < k := Nat.lt_of_not_ge hni1
    exact hS_indep _ _ hlt1 hlt2 (hq.2 ⟨i, hi⟩)
  -- Caso especial `a + c + e + 1 = m`: no hay hojas fuera del cuerpo `p` (`T` es un camino).
  by_cases hno_leaves : a + c + e + 1 = m
  · let K : Finset (Fin m) := Finset.univ.image C.p
    have hK_univ : K = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ C.hp.1, Finset.card_fin, Fintype.card_fin, hno_leaves]
    have hmem_idx : ∀ x : Fin m, ∃ i : Fin (a + c + e + 1), C.p i = x := fun x => by
      have hx : x ∈ K := hK_univ ▸ Finset.mem_univ x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, hi⟩
    let idxOf : Fin m → Fin (a + c + e + 1) := fun x => (hmem_idx x).choose
    have hidxOf_spec : ∀ x : Fin m, C.p (idxOf x) = x := fun x => (hmem_idx x).choose_spec
    refine ⟨Copy.mk ⟨fun x => q ⟨(idxOf x).1, by omega⟩, ?_⟩ ?_⟩
    · intro x y hadj
      have hadj' : T.Adj (C.p (idxOf x)) (C.p (idxOf y)) := by rwa [hidxOf_spec x, hidxOf_spec y]
      rcases Paths.tree_simplePath_adj_consecutive hT C.hp (idxOf x) (idxOf y) hadj' with h | h
      · have := hq.2 ⟨(idxOf x).1, by omega⟩
        convert this using 2 <;> (ext; simp; try omega)
      · have := (hq.2 ⟨(idxOf y).1, by omega⟩).symm
        convert this using 2 <;> (ext; simp; try omega)
    · intro x y hxy
      have hv := congrArg Fin.val (hq.1 hxy); dsimp at hv
      have heq : idxOf x = idxOf y := Fin.ext hv
      rw [← hidxOf_spec x, ← hidxOf_spec y, heq]
  -- Si hay al menos una hoja fuera de `p`, entonces `a + c + e + 1 ≤ k`.
  have hbody_lt_m : a + c + e + 1 < m := lt_of_le_of_ne C.body_card_le hno_leaves
  have hbody_le_k : a + c + e + 1 ≤ k := by omega
  by_cases h1 : inL (q ⟨a, by omega⟩)
  · by_cases h2 : inL (q ⟨a + c, by omega⟩)
    · exact embed_two_star_of_shift hmk hT C hq 0 (by omega) h1 h2
    · -- `q a ∈ L` y `q (a + c) ∉ L`, luego `c ≥ 2` y existe `s < c` con `q (a+s), q (a+s+1) ∈ L`.
      have hc_pos : 0 < c := by
        by_contra hc0; have hc0' : c = 0 := by omega
        subst hc0'; exact h2 h1
      obtain ⟨s, hs, hLs, hLs1⟩ :=
        exists_consec_true_of_even_diff c heven (fun i => if hi : a + i ≤ k then inL (q ⟨a + i, by omega⟩) else True)
          (fun i hi hni => by
            rw [dif_pos (by omega)] at hni
            rw [dif_pos (by omega)]
            have := hnoSS (a + i) (by omega) hni
            convert this using 2; ext; dsimp; omega)
          (by
            rw [dif_pos (by omega), dif_pos (by omega)]
            exact ⟨fun _ => h2, fun _ => h1⟩)
      rw [dif_pos (by omega)] at hLs
      rw [dif_pos (by omega)] at hLs1
      by_cases h2s : inL (q ⟨a + c + s, by omega⟩)
      · exact embed_two_star_of_shift hmk hT C hq s (by omega) hLs h2s
      · have h2s1 : inL (q ⟨a + c + (s + 1), by omega⟩) := by
          have := hnoSS (a + c + s) (by omega) h2s
          convert this using 2; ext; dsimp; omega
        have hLs1' : inL (q ⟨a + (s + 1), by omega⟩) := by
          have heq : (⟨a + (s + 1), by omega⟩ : Fin (k + 1)) = ⟨a + s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hLs1
        exact embed_two_star_of_shift hmk hT C hq (s + 1) (by omega) hLs1' h2s1
  · by_cases h2 : inL (q ⟨a + c, by omega⟩)
    · -- `q a ∉ L` y `q (a + c) ∈ L`: mismo argumento de existencia de dos `L` consecutivos.
      have hc_pos : 0 < c := by
        by_contra hc0; have hc0' : c = 0 := by omega
        subst hc0'; exact h1 h2
      obtain ⟨s, hs, hLs, hLs1⟩ :=
        exists_consec_true_of_even_diff c heven (fun i => if hi : a + i ≤ k then inL (q ⟨a + i, by omega⟩) else True)
          (fun i hi hni => by
            rw [dif_pos (by omega)] at hni
            rw [dif_pos (by omega)]
            have := hnoSS (a + i) (by omega) hni
            convert this using 2; ext; dsimp; omega)
          (by
            rw [dif_pos (by omega), dif_pos (by omega)]
            exact ⟨fun h => absurd h h1, fun h => absurd h2 h⟩)
      rw [dif_pos (by omega)] at hLs
      rw [dif_pos (by omega)] at hLs1
      by_cases h2s : inL (q ⟨a + c + s, by omega⟩)
      · exact embed_two_star_of_shift hmk hT C hq s (by omega) hLs h2s
      · have h2s1 : inL (q ⟨a + c + (s + 1), by omega⟩) := by
          have := hnoSS (a + c + s) (by omega) h2s
          convert this using 2; ext; dsimp; omega
        have hLs1' : inL (q ⟨a + (s + 1), by omega⟩) := by
          have heq : (⟨a + (s + 1), by omega⟩ : Fin (k + 1)) = ⟨a + s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hLs1
        exact embed_two_star_of_shift hmk hT C hq (s + 1) (by omega) hLs1' h2s1
    · -- Ambos `q a ∉ L` y `q (a + c) ∉ L`: desplazamos en `t = 1`!
      have h1' : inL (q ⟨a + 1, by omega⟩) := hnoSS a (by omega) h1
      have h2' : inL (q ⟨a + c + 1, by omega⟩) := hnoSS (a + c) (by omega) h2
      exact embed_two_star_of_shift hmk hT C hq 1 (by omega) h1' h2'

/-- **Corolario infinito para Erdős #580 (`erdos_580_two_star_caterpillar_even`, todo `n`):**
    Para todo `n`, todo grafo `G` con `≥ n/2` vértices de grado `≥ n/2` y toda oruga de dos
    estrellas `C(a, b, c, d, e)` de orden `m ≤ n/2` con distancia par `c` entre articulaciones y
    `c ≤ ℓ` (donde `ℓ = m - 1 - (a + c + e)` es el número de hojas fuera del cuerpo), `G` contiene `T`. -/
theorem erdos_580_two_star_caterpillar_even {n m a c e : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (C : TwoStarCaterpillar T a c e)
    (heven : c % 2 = 0) (hcℓ : a + c + e + c + 1 ≤ m) :
    T.IsContained G := by
  have hm_pos : 1 ≤ m := by obtain ⟨⟨_, hk⟩⟩ := hT.connected.nonempty; omega
  have hn_ge2 : 2 ≤ n := by
    have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
    have h2 : (2 : ℚ) ≤ (n : ℚ) := by linarith
    exact_mod_cast h2
  let k : ℕ := (n + 1) / 2
  have hk_iff : ∀ d : ℕ, k ≤ d ↔ ((n : ℚ) / 2) ≤ (d : ℚ) := by
    intro d; constructor
    · intro hd; have h1 : n ≤ 2 * d := by omega
      have h2 : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h2; linarith
    · intro hd; have h1 : n ≤ 2 * d := by
        have : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      omega
  have hm_le_k : m ≤ k := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hG_k : ((n : ℚ) / 2) ≤ ({v : Fin n | k ≤ (G.neighborSet v).ncard}.ncard : ℚ) := by
    have heq : {v : Fin n | k ≤ (G.neighborSet v).ncard} =
        {v : Fin n | ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ)} := by ext v; exact hk_iff _
    rw [heq]; exact hG
  by_contra hnot
  obtain ⟨G', hG'_deg, hG'_not, hS_indep⟩ := Diam5.exists_edge_minimal_counterexample G T hG_k hnot
  have hdeg_eq : ∀ z : Fin n, (G'.neighborFinset z).card = (G'.neighborSet z).ncard := by
    intro z; rw [← Set.ncard_coe_finset (G'.neighborFinset z)]; congr 1; ext x; simp
  have hL_ge' : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => k ≤ (G'.neighborFinset v).card)).card : ℚ) := by
    have hcard_eq : (Finset.univ.filter (fun v : Fin n => k ≤ (G'.neighborFinset v).card)).card =
        {v : Fin n | k ≤ (G'.neighborSet v).ncard}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hdeg_eq]
    rwa [hcard_eq]
  have hS_indep' : ∀ x y : Fin n, (G'.neighborFinset x).card < k →
      (G'.neighborFinset y).card < k → ¬ G'.Adj x y := by
    intro x y hx hy; rw [hdeg_eq] at hx hy; exact hS_indep x y hx hy
  obtain ⟨q, hq⟩ := Paths.exists_long_path_minimal hn_ge2 G' hL_ge' hS_indep'
  exact hG'_not (piguet_stein_two_star_even_of_path (by omega) heven (by omega) hS_indep' hq hT C)

/-! ### Parte 3: Lema 5 y Teorema 2 de Piguet–Stein (2008) — Caso `c` impar y teorema completo -/

/-- Si un camino simple `q` de longitud `Llen ≥ k - 1` (con `a + c + e + c - 1 ≤ Llen`, `c` impar)
    contiene una arista `L-L` en posición `s` con `a ≤ s` y `s + 1 ≤ Llen - e`, entonces podemos
    desplazar el cuerpo `p` sobre `q` de modo que ambas articulaciones caigan en `L`! -/
private lemma embed_two_star_odd_of_LL_edge {n m k Llen a c e : ℕ}
    (hmk : m ≤ k + 1) (hodd : c % 2 = 1) (hLlen : a + c + e + (c - 1) ≤ Llen)
    {G : SimpleGraph (Fin n)}
    (hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < k →
      (G.neighborFinset y).card < k → ¬ G.Adj x y)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) (C : TwoStarCaterpillar T a c e)
    {q : Fin (Llen + 1) → Fin n} (hq : Paths.IsSimplePath G Llen q)
    (s : ℕ) (hs1 : a ≤ s) (hs2 : s + 1 + e ≤ Llen)
    (hLs : k ≤ (G.neighborFinset (q ⟨s, by omega⟩)).card)
    (hLs1 : k ≤ (G.neighborFinset (q ⟨s + 1, by omega⟩)).card) :
    T.IsContained G := by
  let inL : Fin n → Prop := fun v => k ≤ (G.neighborFinset v).card
  have hnoSS : ∀ i : ℕ, (hi : i < Llen) → ¬ inL (q ⟨i, by omega⟩) → inL (q ⟨i + 1, by omega⟩) := by
    intro i hi hni
    by_contra hni1
    have hlt1 : (G.neighborFinset (q ⟨i, by omega⟩)).card < k := Nat.lt_of_not_ge hni
    have hlt2 : (G.neighborFinset (q ⟨i + 1, by omega⟩)).card < k := Nat.lt_of_not_ge hni1
    exact hS_indep _ _ hlt1 hlt2 (hq.2 ⟨i, hi⟩)
  -- Si `s + c + e ≤ Llen`, intentamos `t = s - a` o `t = s + 1 - a`:
  -- en `t = s - a`, `q (a + t) = q s ∈ L`; si `q (s + c) ∈ L` listo, si no `q (s + c + 1) ∈ L` y `q (s + 1) ∈ L`!
  by_cases hright : s + c + e ≤ Llen
  · by_cases hsc : inL (q ⟨s + c, by omega⟩)
    · have h1 : inL (q ⟨a + (s - a), by omega⟩) := by convert hLs using 2; ext; dsimp; omega
      have h2 : inL (q ⟨a + c + (s - a), by omega⟩) := by convert hsc using 2; ext; dsimp; omega
      exact embed_two_star_of_shift hmk hT C hq (s - a) (by omega) h1 h2
    · by_cases hright1 : s + 1 + c + e ≤ Llen
      · have hsc1 : inL (q ⟨s + c + 1, by omega⟩) := hnoSS (s + c) (by omega) hsc
        have h1 : inL (q ⟨a + (s + 1 - a), by omega⟩) := by convert hLs1 using 2; ext; dsimp; omega
        have h2 : inL (q ⟨a + c + (s + 1 - a), by omega⟩) := by convert hsc1 using 2; ext; dsimp; omega
        exact embed_two_star_of_shift hmk hT C hq (s + 1 - a) (by omega) h1 h2
      · -- Aquí `s + c + e = Llen`, así que `s ≥ a + (c - 1)` y miramos hacia la izquierda:
        -- `s + 1 - c ≥ a`: en `t = s + 1 - c - a`, `q (a + c + t) = q (s + 1) ∈ L`; si `q (s + 1 - c) ∈ L`
        -- listo, si no `q (s - c) ∈ L` (porque `q (s - c)` y `q (s + 1 - c)` son adyacentes y `S` es indep.)
        -- y `q s ∈ L`, dando `t = s - c - a`!
        have hsc_ge : a + c ≤ s + 1 := by omega
        by_cases hleft : inL (q ⟨s + 1 - c, by omega⟩)
        · have h1 : inL (q ⟨a + (s + 1 - c - a), by omega⟩) := by convert hleft using 2; ext; dsimp; omega
          have h2 : inL (q ⟨a + c + (s + 1 - c - a), by omega⟩) := by convert hLs1 using 2; ext; dsimp; omega
          exact embed_two_star_of_shift hmk hT C hq (s + 1 - c - a) (by omega) h1 h2
        · -- `q (s + 1 - c) ∉ L`, luego `q (s - c) ∈ L` (si `c ≥ 2` ó `s ≥ a + c`)!
          by_cases hc1 : c = 1
          · -- Si `c = 1`, `s + 1 - c = s`, contradiciendo `hLs`!
            have : inL (q ⟨s + 1 - c, by omega⟩) := by convert hLs using 2; ext; dsimp; omega
            exact absurd this hleft
          · by_cases hsa : a + c ≤ s
            · have hleft0 : inL (q ⟨s - c, by omega⟩) := by
                by_contra hni0
                have hlt1 : (G.neighborFinset (q ⟨s - c, by omega⟩)).card < k := Nat.lt_of_not_ge hni0
                have hlt2 : (G.neighborFinset (q ⟨s + 1 - c, by omega⟩)).card < k := Nat.lt_of_not_ge hleft
                have hadj := hq.2 ⟨s - c, by omega⟩
                have hc1' : (⟨s - c, by omega⟩ : Fin Llen).castSucc = ⟨s - c, by omega⟩ := Fin.ext rfl
                have hc2' : (⟨s - c, by omega⟩ : Fin Llen).succ = ⟨s + 1 - c, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hc1', hc2'] at hadj
                exact hS_indep _ _ hlt1 hlt2 hadj
              have h1 : inL (q ⟨a + (s - c - a), by omega⟩) := by convert hleft0 using 2; ext; dsimp; omega
              have h2 : inL (q ⟨a + c + (s - c - a), by omega⟩) := by convert hLs using 2; ext; dsimp; omega
              exact embed_two_star_of_shift hmk hT C hq (s - c - a) (by omega) h1 h2
            · -- Caso límite exacto: `s = a + c - 1`, `s + c + e = Llen`, `q (s + 1) ∈ L`, `q (s + c) ∉ L`!
              obtain ⟨u, hu, hLu, hLu1⟩ :=
                exists_consec_true_of_even_diff (c - 1) (by omega)
                  (fun i => if hi : s + 1 + i ≤ Llen then inL (q ⟨s + 1 + i, by omega⟩) else True)
                  (fun i hi hni => by
                    rw [dif_pos (by omega)] at hni
                    rw [dif_pos (by omega)]
                    have := hnoSS (s + 1 + i) (by omega) hni
                    convert this using 2; ext; dsimp; omega)
                  (by
                    rw [dif_pos (by omega), dif_pos (by omega)]
                    have h1eq : (⟨s + 1 + 0, by omega⟩ : Fin (Llen + 1)) = ⟨s + 1, by omega⟩ := Fin.ext rfl
                    have h2eq : (⟨s + 1 + (c - 1), by omega⟩ : Fin (Llen + 1)) = ⟨s + c, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [h1eq, h2eq]
                    exact ⟨fun _ => hsc, fun _ => hLs1⟩)
              rw [dif_pos (by omega)] at hLu
              rw [dif_pos (by omega)] at hLu1
              -- Ahora `s' = s + 1 + u` satisface `a + c ≤ s'` y `s' + 1 + e ≤ Llen`!
              by_cases hlu_left : inL (q ⟨s + 1 + u + 1 - c, by omega⟩)
              · have h1 : inL (q ⟨a + (s + 1 + u + 1 - c - a), by omega⟩) := by convert hlu_left using 2; ext; dsimp; omega
                have h2 : inL (q ⟨a + c + (s + 1 + u + 1 - c - a), by omega⟩) := by convert hLu1 using 2; ext; dsimp; omega
                exact embed_two_star_of_shift hmk hT C hq (s + 1 + u + 1 - c - a) (by omega) h1 h2
              · have hlu_left0 : inL (q ⟨s + 1 + u - c, by omega⟩) := by
                  by_contra hni0
                  have hlt1 : (G.neighborFinset (q ⟨s + 1 + u - c, by omega⟩)).card < k := Nat.lt_of_not_ge hni0
                  have hlt2 : (G.neighborFinset (q ⟨s + 1 + u + 1 - c, by omega⟩)).card < k := Nat.lt_of_not_ge hlu_left
                  have hadj := hq.2 ⟨s + 1 + u - c, by omega⟩
                  have hc1' : (⟨s + 1 + u - c, by omega⟩ : Fin Llen).castSucc = ⟨s + 1 + u - c, by omega⟩ := Fin.ext rfl
                  have hc2' : (⟨s + 1 + u - c, by omega⟩ : Fin Llen).succ = ⟨s + 1 + u + 1 - c, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [hc1', hc2'] at hadj
                  exact hS_indep _ _ hlt1 hlt2 hadj
                have h1 : inL (q ⟨a + (s + 1 + u - c - a), by omega⟩) := by convert hlu_left0 using 2; ext; dsimp; omega
                have h2 : inL (q ⟨a + c + (s + 1 + u - c - a), by omega⟩) := by convert hLu using 2; ext; dsimp; omega
                exact embed_two_star_of_shift hmk hT C hq (s + 1 + u - c - a) (by omega) h1 h2
  · -- `s + c + e > Llen`, luego `a + c ≤ s` (pues `a + 2c + e - 1 ≤ Llen`): miramos a la izquierda!
    have hsa : a + c ≤ s := by omega
    by_cases hleft : inL (q ⟨s + 1 - c, by omega⟩)
    · have h1 : inL (q ⟨a + (s + 1 - c - a), by omega⟩) := by convert hleft using 2; ext; dsimp; omega
      have h2 : inL (q ⟨a + c + (s + 1 - c - a), by omega⟩) := by convert hLs1 using 2; ext; dsimp; omega
      exact embed_two_star_of_shift hmk hT C hq (s + 1 - c - a) (by omega) h1 h2
    · have hleft0 : inL (q ⟨s - c, by omega⟩) := by
        by_contra hni0
        have hlt1 : (G.neighborFinset (q ⟨s - c, by omega⟩)).card < k := Nat.lt_of_not_ge hni0
        have hlt2 : (G.neighborFinset (q ⟨s + 1 - c, by omega⟩)).card < k := Nat.lt_of_not_ge hleft
        have hadj := hq.2 ⟨s - c, by omega⟩
        have hc1' : (⟨s - c, by omega⟩ : Fin Llen).castSucc = ⟨s - c, by omega⟩ := Fin.ext rfl
        have hc2' : (⟨s - c, by omega⟩ : Fin Llen).succ = ⟨s + 1 - c, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hc1', hc2'] at hadj
        exact hS_indep _ _ hlt1 hlt2 hadj
      have h1 : inL (q ⟨a + (s - c - a), by omega⟩) := by convert hleft0 using 2; ext; dsimp; omega
      have h2 : inL (q ⟨a + c + (s - c - a), by omega⟩) := by convert hLs using 2; ext; dsimp; omega
      exact embed_two_star_of_shift hmk hT C hq (s - c - a) (by omega) h1 h2

/-- Versión simétrica de `embed_two_star_odd_of_LL_edge` invirtiendo el camino `q`:
    si `q` tiene una arista `L-L` en posición `s` con `e ≤ s` y `s + 1 + a ≤ Llen`, también incrusta `T`! -/
private lemma embed_two_star_odd_of_LL_edge_rev {n m k Llen a c e : ℕ}
    (hmk : m ≤ k + 1) (hodd : c % 2 = 1) (hLlen : a + c + e + (c - 1) ≤ Llen)
    {G : SimpleGraph (Fin n)}
    (hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < k →
      (G.neighborFinset y).card < k → ¬ G.Adj x y)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) (C : TwoStarCaterpillar T a c e)
    {q : Fin (Llen + 1) → Fin n} (hq : Paths.IsSimplePath G Llen q)
    (s : ℕ) (hs1 : e ≤ s) (hs2 : s + 1 + a ≤ Llen)
    (hLs : k ≤ (G.neighborFinset (q ⟨s, by omega⟩)).card)
    (hLs1 : k ≤ (G.neighborFinset (q ⟨s + 1, by omega⟩)).card) :
    T.IsContained G := by
  let qrev : Fin (Llen + 1) → Fin n := fun i => q ⟨Llen - i.1, by omega⟩
  have hqrev : Paths.IsSimplePath G Llen qrev := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; exact Fin.ext (by omega)
    · intro i
      have := (hq.2 ⟨Llen - 1 - i.1, by omega⟩).symm
      convert this using 2 <;> (ext; dsimp; omega)
  have hLs' : k ≤ (G.neighborFinset (qrev ⟨Llen - 1 - s, by omega⟩)).card := by
    have heq : qrev ⟨Llen - 1 - s, by omega⟩ = q ⟨s + 1, by omega⟩ :=
      congrArg q (Fin.ext (by dsimp; omega))
    rw [heq]; exact hLs1
  have hLs1' : k ≤ (G.neighborFinset (qrev ⟨Llen - 1 - s + 1, by omega⟩)).card := by
    have heq : qrev ⟨Llen - 1 - s + 1, by omega⟩ = q ⟨s, by omega⟩ :=
      congrArg q (Fin.ext (by dsimp; omega))
    rw [heq]; exact hLs
  exact embed_two_star_odd_of_LL_edge hmk hodd hLlen hS_indep hT C hqrev (Llen - 1 - s)
    (by omega) (by omega) hLs' hLs1'

/-- Rotación de Pósa de un camino `q` (de longitud `Llen`) usando la arista `q s ~ q Llen`:
    produce el camino `q 0, ..., q s, q Llen, q (Llen - 1), ..., q (s + 1)` con arista `q s ~ q Llen`
    en posición `s`. -/
private lemma posa_rotate_path {n Llen : ℕ} {G : SimpleGraph (Fin n)}
    {q : Fin (Llen + 1) → Fin n} (hq : Paths.IsSimplePath G Llen q)
    (s : ℕ) (hs : s < Llen) (hadj : G.Adj (q ⟨s, by omega⟩) (q ⟨Llen, by omega⟩)) :
    ∃ q' : Fin (Llen + 1) → Fin n,
      Paths.IsSimplePath G Llen q' ∧
      q' ⟨s, by omega⟩ = q ⟨s, by omega⟩ ∧
      q' ⟨s + 1, by omega⟩ = q ⟨Llen, by omega⟩ := by
  let q' : Fin (Llen + 1) → Fin n := fun i =>
    if h : i.1 ≤ s then q ⟨i.1, by omega⟩ else q ⟨Llen + s + 1 - i.1, by omega⟩
  refine ⟨q', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.1 ≤ s <;> by_cases hy : y.1 ≤ s
    · simp only [q', dif_pos hx, dif_pos hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; exact Fin.ext this
    · simp only [q', dif_pos hx, dif_neg hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; omega
    · simp only [q', dif_neg hx, dif_pos hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; omega
    · simp only [q', dif_neg hx, dif_neg hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; exact Fin.ext (by omega)
  · intro i
    by_cases hi1 : i.1 < s
    · have h1 : (i.castSucc : Fin (Llen + 1)).1 ≤ s := by simp; omega
      have h2 : (i.succ : Fin (Llen + 1)).1 ≤ s := by simp; omega
      simp only [q', dif_pos h1, dif_pos h2]
      exact hq.2 i
    · by_cases hi2 : i.1 = s
      · have h1 : (i.castSucc : Fin (Llen + 1)).1 ≤ s := by simp; omega
        have h2 : ¬ (i.succ : Fin (Llen + 1)).1 ≤ s := by simp; omega
        simp only [q', dif_pos h1, dif_neg h2]
        convert hadj using 2 <;> (ext; dsimp; omega)
      · have h1 : ¬ (i.castSucc : Fin (Llen + 1)).1 ≤ s := by simp; omega
        have h2 : ¬ (i.succ : Fin (Llen + 1)).1 ≤ s := by simp; omega
        simp only [q', dif_neg h1, dif_neg h2]
        have := (hq.2 ⟨Llen + s - i.1, by omega⟩).symm
        convert this using 2 <;> (ext; dsimp; omega)
  · simp only [q', dif_pos (le_refl s)]
  · have hns : ¬ s + 1 ≤ s := by omega
    simp only [q', dif_neg hns]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Rotación de ciclo de un camino `q` (de longitud `Llen`) cerrado por `q Llen ~ q 0`,
    empezando en `q r` (`1 ≤ r ≤ Llen`): produce el camino `q r, ..., q Llen, q 0, ..., q (r - 1)`
    con la arista `q Llen ~ q 0` en posición `Llen - r`. -/
private lemma cycle_rotate_path {n Llen : ℕ} {G : SimpleGraph (Fin n)}
    {q : Fin (Llen + 1) → Fin n} (hq : Paths.IsSimplePath G Llen q)
    (hadj0 : G.Adj (q ⟨Llen, by omega⟩) (q ⟨0, by omega⟩))
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ Llen) :
    ∃ q' : Fin (Llen + 1) → Fin n,
      Paths.IsSimplePath G Llen q' ∧
      q' ⟨Llen - r, by omega⟩ = q ⟨Llen, by omega⟩ ∧
      q' ⟨Llen - r + 1, by omega⟩ = q ⟨0, by omega⟩ := by
  let q' : Fin (Llen + 1) → Fin n := fun i =>
    if h : i.1 ≤ Llen - r then q ⟨r + i.1, by omega⟩ else q ⟨i.1 - (Llen - r + 1), by omega⟩
  refine ⟨q', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.1 ≤ Llen - r <;> by_cases hy : y.1 ≤ Llen - r
    · simp only [q', dif_pos hx, dif_pos hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; exact Fin.ext (by omega)
    · simp only [q', dif_pos hx, dif_neg hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; omega
    · simp only [q', dif_neg hx, dif_pos hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; omega
    · simp only [q', dif_neg hx, dif_neg hy] at hxy
      have := congrArg Fin.val (hq.1 hxy); dsimp at this; exact Fin.ext (by omega)
  · intro i
    by_cases hi1 : i.1 < Llen - r
    · have h1 : (i.castSucc : Fin (Llen + 1)).1 ≤ Llen - r := by simp; omega
      have h2 : (i.succ : Fin (Llen + 1)).1 ≤ Llen - r := by simp; omega
      simp only [q', dif_pos h1, dif_pos h2]
      have := hq.2 ⟨r + i.1, by omega⟩
      convert this using 2 <;> (ext; simp; try omega)
    · by_cases hi2 : i.1 = Llen - r
      · have h1 : (i.castSucc : Fin (Llen + 1)).1 ≤ Llen - r := by simp; omega
        have h2 : ¬ (i.succ : Fin (Llen + 1)).1 ≤ Llen - r := by simp; omega
        simp only [q', dif_pos h1, dif_neg h2]
        convert hadj0 using 2 <;> (ext; simp; try omega)
      · have h1 : ¬ (i.castSucc : Fin (Llen + 1)).1 ≤ Llen - r := by simp; omega
        have h2 : ¬ (i.succ : Fin (Llen + 1)).1 ≤ Llen - r := by simp; omega
        simp only [q', dif_neg h1, dif_neg h2]
        have := hq.2 ⟨i.1 - (Llen - r + 1), by omega⟩
        convert this using 2 <;> (ext; simp; try omega)
  · simp only [q', dif_pos (le_refl _)]; congr 1; exact Fin.ext (by dsimp; omega)
  · have hnr : ¬ Llen - r + 1 ≤ Llen - r := by omega
    simp only [q', dif_neg hnr]; congr 1; exact Fin.ext (by dsimp; omega)

/-- **Lema 5 de Piguet–Stein (2008, *Electron. J. Combin.* 15, #R106):**
    Caso `c` impar para orugas de dos estrellas `C(a, b, c, d, e)` con `a, e ≥ 1`, `c ≤ ℓ` y
    `a + c + e + ℓ = k`, `m = k + 1`, bajo las condiciones `(i)` o `(ii)` de Piguet–Stein, dado un
    camino simple de longitud `k` en `G` (con `|L| ≥ n/2` y `S` independiente). -/
theorem piguet_stein_two_star_odd_of_path {n m k a c e : ℕ}
    (hmk : m ≤ k + 1) (ha : 1 ≤ a) (he : 1 ≤ e) (hodd : c % 2 = 1)
    (hcℓ : a + c + e + c ≤ k)
    (hcond : (max a e ≤ (k - 1) / 2 → n / 2 + 2 * min a e ≤ k) ∧
             ((k - 1) / 2 < max a e → n / 4 + a + e + 1 ≤ k))
    {G : SimpleGraph (Fin n)}
    (hL_ge : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => k ≤ (G.neighborFinset v).card)).card : ℚ))
    (hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < k →
      (G.neighborFinset y).card < k → ¬ G.Adj x y)
    {q0 : Fin (k + 1) → Fin n} (hq0 : Paths.IsSimplePath G k q0)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) (C : TwoStarCaterpillar T a c e) :
    T.IsContained G := by
  let L : Finset (Fin n) := Finset.univ.filter (fun v => k ≤ (G.neighborFinset v).card)
  let S : Finset (Fin n) := Lᶜ
  have hS_le : S.card ≤ n / 2 := by
    have h1 : (n : ℚ) / 2 ≤ (L.card : ℚ) := hL_ge
    have h2 : n ≤ 2 * L.card := by
      have : (n : ℚ) ≤ ((2 * L.card : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hLS : L.card + S.card = n := by
      dsimp only [S]
      have := Finset.card_compl_add_card L; rw [Fintype.card_fin] at this; omega
    omega
  have hk_ge1 : 1 ≤ k := by omega
  have hkn : k + 1 ≤ n := by
    have := Fintype.card_le_of_injective q0 hq0.1; simpa using this
  -- 1) Existe un camino de longitud `≥ k - 1` que termina en `L` (de `q0`: o `q0 k ∈ L` o `q0 (k-1) ∈ L`).
  have hex_Q : ∃ (len : ℕ) (h1 : k - 1 ≤ len) (h2 : len < n) (q : Fin (len + 1) → Fin n),
      Paths.IsSimplePath G len q ∧ q ⟨len, by omega⟩ ∈ L := by
    by_cases hkL : q0 ⟨k, by omega⟩ ∈ L
    · exact ⟨k, by omega, by omega, q0, hq0, hkL⟩
    · have hk1L : q0 ⟨k - 1, by omega⟩ ∈ L := by
        by_contra hnot
        have hlt1 : (G.neighborFinset (q0 ⟨k - 1, by omega⟩)).card < k := by
          have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hnot; omega
        have hlt2 : (G.neighborFinset (q0 ⟨k, by omega⟩)).card < k := by
          have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hkL; omega
        have hadj := hq0.2 ⟨k - 1, by omega⟩
        have hc1' : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := Fin.ext rfl
        have hc2' : (⟨k - 1, by omega⟩ : Fin k).succ = ⟨k, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hc1', hc2'] at hadj
        exact hS_indep _ _ hlt1 hlt2 hadj
      refine ⟨k - 1, le_rfl, by omega, fun i => q0 ⟨i.1, by omega⟩, ⟨?_, ?_⟩, hk1L⟩
      · intro x y hxy; have := congrArg Fin.val (hq0.1 hxy); dsimp at this; exact Fin.ext this
      · intro i; exact hq0.2 ⟨i.1, by omega⟩
  -- 2) Elegimos `q` (de longitud `Llen` con `k - 1 ≤ Llen < n`) que maximiza `|(im q) ∩ L|`.
  let scoreSet : Finset ℕ := (Finset.range (n + 1)).filter (fun t =>
    ∃ (len : ℕ) (_ : k - 1 ≤ len) (_ : len < n) (q : Fin (len + 1) → Fin n),
      Paths.IsSimplePath G len q ∧ q ⟨len, by omega⟩ ∈ L ∧ (Finset.univ.image q ∩ L).card = t)
  have hscore_ne : scoreSet.Nonempty := by
    obtain ⟨len, h1, h2, q, hq, hqL⟩ := hex_Q
    refine ⟨(Finset.univ.image q ∩ L).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨len, h1, h2, q, hq, hqL, rfl⟩⟩⟩
    have : (Finset.univ.image q ∩ L).card ≤ n := by
      calc (Finset.univ.image q ∩ L).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    omega
  obtain ⟨tmax, htmax_mem, htmax_ge⟩ := Finset.exists_max_image scoreSet id hscore_ne
  obtain ⟨Llen, hLlen_ge, hLlen_lt, q, hq, hqendL, hq_score⟩ := (Finset.mem_filter.mp htmax_mem).2
  -- 3) Por maximalidad de `tmax`, `q Llen` no tiene vecinos en `L \ im(q)`.
  have hno_ext_L : ∀ y ∈ L, G.Adj (q ⟨Llen, by omega⟩) y → y ∈ Finset.univ.image q := by
    intro y hyL hadj
    by_contra hy_not
    have hy_ne : ∀ i : Fin (Llen + 1), q i ≠ y := fun i hi =>
      hy_not (hi ▸ Finset.mem_image_of_mem q (Finset.mem_univ i))
    let q' : Fin (Llen + 2) → Fin n := fun i => if h : i.1 ≤ Llen then q ⟨i.1, by omega⟩ else y
    have hq' : Paths.IsSimplePath G (Llen + 1) q' := by
      refine ⟨?_, ?_⟩
      · intro x z hxz
        by_cases hx : x.1 ≤ Llen <;> by_cases hz : z.1 ≤ Llen
        · simp only [q', dif_pos hx, dif_pos hz] at hxz
          have := congrArg Fin.val (hq.1 hxz); dsimp at this; exact Fin.ext this
        · simp only [q', dif_pos hx, dif_neg hz] at hxz; exact absurd hxz (hy_ne _)
        · simp only [q', dif_neg hx, dif_pos hz] at hxz; exact absurd hxz.symm (hy_ne _)
        · exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.1 < Llen
        · have h1 : (i.castSucc : Fin (Llen + 2)).1 ≤ Llen := by simp; omega
          have h2 : (i.succ : Fin (Llen + 2)).1 ≤ Llen := by simp; omega
          simp only [q', dif_pos h1, dif_pos h2]; exact hq.2 ⟨i.1, hi⟩
        · have h1 : (i.castSucc : Fin (Llen + 2)).1 ≤ Llen := by simp; omega
          have h2 : ¬ (i.succ : Fin (Llen + 2)).1 ≤ Llen := by simp; omega
          simp only [q', dif_pos h1, dif_neg h2]
          convert hadj using 2; ext; dsimp; omega
    have hLlen1_lt : Llen + 1 < n := by
      have := Fintype.card_le_of_injective q' hq'.1; simp at this; omega
    have hq'end : q' ⟨Llen + 1, by omega⟩ ∈ L := by
      have h : ¬ Llen + 1 ≤ Llen := by omega
      simp only [q', dif_neg h]; exact hyL
    have himg' : Finset.univ.image q' = insert y (Finset.univ.image q) := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 ≤ Llen
        · right; exact ⟨⟨i.1, by omega⟩, by simp [q', dif_pos hi]⟩
        · left; simp [q', dif_neg hi]
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨⟨Llen + 1, by omega⟩, by simp [q']⟩
        · exact ⟨⟨i.1, by omega⟩, by simp [q', dif_pos (by omega : i.1 ≤ Llen)]⟩
    have hcard' : (Finset.univ.image q' ∩ L).card = tmax + 1 := by
      rw [himg', Finset.insert_inter_of_mem hyL, Finset.card_insert_of_notMem, hq_score]
      intro hmem; exact hy_not (Finset.mem_inter.mp hmem).1
    have hmem' : tmax + 1 ∈ scoreSet := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by
        have : (Finset.univ.image q' ∩ L).card ≤ n := by
          calc (Finset.univ.image q' ∩ L).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := Fintype.card_fin n
        omega),
       ⟨Llen + 1, by omega, hLlen1_lt, q', hq', hq'end, hcard'⟩⟩
    have := htmax_ge (tmax + 1) hmem'; simp at this
  -- 4) Sea `A = {i : Fin (Llen + 1) | q i ∈ L ∧ G.Adj (q i) (q Llen)}`.
  --    Como `N(q Llen) ⊆ S ∪ {q i | i ∈ A}`, tenemos `|A| + |S| ≥ k`!
  let A : Finset (Fin (Llen + 1)) := Finset.univ.filter (fun i => q i ∈ L ∧ G.Adj (q i) (q ⟨Llen, by omega⟩))
  have hA_card : k ≤ A.card + S.card := by
    have hsub : G.neighborFinset (q ⟨Llen, by omega⟩) ⊆ A.image q ∪ S := by
      intro y hy
      have hadj : G.Adj (q ⟨Llen, by omega⟩) y := (mem_neighborFinset G _ _).mp hy
      by_cases hyL : y ∈ L
      · apply Finset.mem_union_left
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hno_ext_L y hyL hadj)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL, hadj.symm⟩, rfl⟩
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hyL)
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (A.image q) S
    rw [Finset.card_image_of_injective _ hq.1] at hunion
    have hdeg := (Finset.mem_filter.mp hqendL).2
    omega
  -- Ningún `i ∈ A` es igual a `Llen`.
  have hA_lt : ∀ i ∈ A, i.1 < Llen := by
    intro i hi
    have hadj := (Finset.mem_filter.mp hi).2.2
    have hne : i ≠ ⟨Llen, by omega⟩ := fun h => hadj.ne (by rw [h])
    have : i.1 ≠ Llen := fun h => hne (Fin.ext h)
    omega
  -- 5) Si `0 ∈ A` (es decir `q 0 ∈ L` y `q 0 ~ q Llen`), rotamos el ciclo `C_{Llen+1}` empezando en
  --    `r = min a e + 1` para colocar la arista `L-L` `q Llen ~ q 0` en posición `Llen - min a e - 1`!
  set æ : ℕ := min a e
  set AE : ℕ := max a e
  have hæ_ge1 : 1 ≤ æ := by omega
  have hLlen_ge_big : æ + AE + 2 * c - 1 ≤ Llen := by omega
  by_cases h0A : (⟨0, by omega⟩ : Fin (Llen + 1)) ∈ A
  · have hq0L : q ⟨0, by omega⟩ ∈ L := (Finset.mem_filter.mp h0A).2.1
    have hadj0 : G.Adj (q ⟨Llen, by omega⟩) (q ⟨0, by omega⟩) := (Finset.mem_filter.mp h0A).2.2.symm
    obtain ⟨q', hq', hq'1, hq'2⟩ := cycle_rotate_path hq hadj0 (æ + 1) (by omega) (by omega)
    by_cases hae : a ≤ e
    · exact embed_two_star_odd_of_LL_edge_rev hmk hodd (by omega) hS_indep hT C hq' (Llen - (æ + 1))
        (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hqendL).2)
        (by rw [hq'2]; exact (Finset.mem_filter.mp hq0L).2)
    · exact embed_two_star_odd_of_LL_edge hmk hodd (by omega) hS_indep hT C hq' (Llen - (æ + 1))
        (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hqendL).2)
        (by rw [hq'2]; exact (Finset.mem_filter.mp hq0L).2)
  -- 6) Ahora `0 ∉ A`! Distinguimos `AE ≤ Llen / 2` vs `Llen / 2 < AE`.
  have hA_pos : ∀ i ∈ A, 1 ≤ i.1 := by
    intro i hi
    by_contra h0
    exact h0A ((Fin.ext (by dsimp; omega) : i = ⟨0, by omega⟩) ▸ hi)
  by_cases hAE_le : AE ≤ Llen / 2
  · -- Subcaso 1: `AE ≤ Llen / 2`. Buscamos `i ∈ A` con `æ ≤ i.1 ≤ Llen - æ - 1`.
    -- Los índices prohibidos en `{1, ..., Llen - 1}` son `{1, ..., æ - 1}` (`æ - 1` índices)
    -- y `{Llen - æ, ..., Llen - 1}` (`æ` índices): total `2 * æ - 1`!
    -- Nota: tanto si `AE ≤ k / 2` como si `k / 2 < AE`, `n / 2 + 2 * æ ≤ k`!
    have hk_lb : n / 2 + 2 * æ ≤ k := by
      by_cases hAEk : AE ≤ (k - 1) / 2
      · exact hcond.1 hAEk
      · have h2 := hcond.2 (by omega)
        have hsum : a + e = æ + AE := by omega
        omega
    let Bad : Finset (Fin (Llen + 1)) :=
      Finset.univ.filter (fun i : Fin (Llen + 1) => (1 ≤ i.1 ∧ i.1 < æ) ∨ (Llen - æ ≤ i.1 ∧ i.1 < Llen))
    have hBad_card : Bad.card ≤ 2 * æ - 1 := by
      let B1 : Finset ℕ := (Finset.Ico 1 æ)
      let B2 : Finset ℕ := (Finset.Ico (Llen - æ) Llen)
      have hsub : Bad.image Fin.val ⊆ B1 ∪ B2 := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rcases (Finset.mem_filter.mp hi).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr h)
      have hle : Bad.card ≤ (B1 ∪ B2).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ Fin.val_injective] at this
      have hun : (B1 ∪ B2).card ≤ B1.card + B2.card := Finset.card_union_le B1 B2
      have hB1 : B1.card = æ - 1 := Nat.card_Ico 1 æ
      have hB2 : B2.card = Llen - (Llen - æ) := Nat.card_Ico (Llen - æ) Llen
      omega
    have hgood_pos : 0 < (A \ Bad).card := by
      have := Finset.card_sdiff_add_card_inter A Bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := Bad))
      omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hgood_pos
    have hsA : s ∈ A := (Finset.mem_sdiff.mp hs).1
    have hsBad : s ∉ Bad := (Finset.mem_sdiff.mp hs).2
    have hs_pos := hA_pos s hsA
    have hs_lt := hA_lt s hsA
    have hs_range : æ ≤ s.1 ∧ s.1 + æ + 1 ≤ Llen := by
      by_contra hnot
      refine hsBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      omega
    have hsL : q s ∈ L := (Finset.mem_filter.mp hsA).2.1
    have hsAdj : G.Adj (q s) (q ⟨Llen, by omega⟩) := (Finset.mem_filter.mp hsA).2.2
    obtain ⟨q', hq', hq'1, hq'2⟩ := posa_rotate_path hq s.1 hs_lt hsAdj
    -- Como `AE ≤ Llen / 2`, o bien `s.1 ≥ AE` (luego `s.1 ≥ a` y `s.1 + 1 + e ≤ Llen`),
    -- o bien `s.1 < AE` (luego `s.1 + 1 + AE ≤ Llen`, es decir `s.1 ≥ æ` y `s.1 + 1 + AE ≤ Llen`)!
    by_cases hsAE : AE ≤ s.1
    · by_cases hae : a ≤ e
      · exact embed_two_star_odd_of_LL_edge_rev hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
      · exact embed_two_star_odd_of_LL_edge hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
    · by_cases hae : a ≤ e
      · exact embed_two_star_odd_of_LL_edge hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
      · exact embed_two_star_odd_of_LL_edge_rev hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
  · -- Subcaso 2: `Llen / 2 < AE`. Entonces `(k - 1) / 2 < AE` (pues `Llen ≥ k - 1`), luego vale `(ii)`!
    have hAEk : (k - 1) / 2 < AE := by omega
    have hcond2 : n / 4 + a + e + 1 ≤ k := hcond.2 hAEk
    -- `Bad` excluye `[1, æ - 1]`, `[Llen - AE, AE - 1]` y `[Llen - æ, Llen - 1]`:
    -- tamaño `≤ (æ - 1) + (2 * AE - Llen) + æ = 2 * æ + 2 * AE - Llen - 1`!
    let Bad : Finset (Fin (Llen + 1)) :=
      Finset.univ.filter (fun i : Fin (Llen + 1) =>
        (1 ≤ i.1 ∧ i.1 < æ) ∨ (Llen - AE ≤ i.1 ∧ i.1 < AE) ∨ (Llen - æ ≤ i.1 ∧ i.1 < Llen))
    have hBad_card : Bad.card ≤ 2 * æ + 2 * AE - Llen - 1 := by
      let B1 : Finset ℕ := Finset.Ico 1 æ
      let B2 : Finset ℕ := Finset.Ico (Llen - AE) AE
      let B3 : Finset ℕ := Finset.Ico (Llen - æ) Llen
      have hsub : Bad.image Fin.val ⊆ B1 ∪ (B2 ∪ B3) := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rcases (Finset.mem_filter.mp hi).2 with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr h))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr h))
      have hle : Bad.card ≤ (B1 ∪ (B2 ∪ B3)).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ Fin.val_injective] at this
      have hun1 : (B1 ∪ (B2 ∪ B3)).card ≤ B1.card + (B2 ∪ B3).card := Finset.card_union_le B1 (B2 ∪ B3)
      have hun2 : (B2 ∪ B3).card ≤ B2.card + B3.card := Finset.card_union_le B2 B3
      have hB1 : B1.card = æ - 1 := Nat.card_Ico 1 æ
      have hB2 : B2.card = AE - (Llen - AE) := Nat.card_Ico (Llen - AE) AE
      have hB3 : B3.card = Llen - (Llen - æ) := Nat.card_Ico (Llen - æ) Llen
      omega
    have hgood_pos : 0 < (A \ Bad).card := by
      have := Finset.card_sdiff_add_card_inter A Bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := Bad))
      have hsum : a + e = æ + AE := by omega
      omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hgood_pos
    have hsA : s ∈ A := (Finset.mem_sdiff.mp hs).1
    have hsBad : s ∉ Bad := (Finset.mem_sdiff.mp hs).2
    have hs_pos := hA_pos s hsA
    have hs_lt := hA_lt s hsA
    have hs_cases : (æ ≤ s.1 ∧ s.1 + AE + 1 ≤ Llen) ∨ (AE ≤ s.1 ∧ s.1 + æ + 1 ≤ Llen) := by
      by_contra hnot
      refine hsBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      omega
    have hsL : q s ∈ L := (Finset.mem_filter.mp hsA).2.1
    have hsAdj : G.Adj (q s) (q ⟨Llen, by omega⟩) := (Finset.mem_filter.mp hsA).2.2
    obtain ⟨q', hq', hq'1, hq'2⟩ := posa_rotate_path hq s.1 hs_lt hsAdj
    rcases hs_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hae : a ≤ e
      · exact embed_two_star_odd_of_LL_edge hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
      · exact embed_two_star_odd_of_LL_edge_rev hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
    · by_cases hae : a ≤ e
      · exact embed_two_star_odd_of_LL_edge_rev hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)
      · exact embed_two_star_odd_of_LL_edge hmk hodd (by omega) hS_indep hT C hq' s.1
          (by omega) (by omega) (by rw [hq'1]; exact (Finset.mem_filter.mp hsL).2)
          (by rw [hq'2]; exact (Finset.mem_filter.mp hqendL).2)

/-- **Teorema 2 de Piguet–Stein (2008, *Electron. J. Combin.* 15, #R106):**
    Unifica los Lemas 4 (`c` par) y 5 (`c` impar) para toda oruga de dos estrellas
    `C(a, b, c, d, e) ∈ 𝒯(k, ℓ, c)` con `a, e ≥ 1` y `c ≤ ℓ`: si `c` es par o `ℓ + c ≥ ⌊n/2⌋`,
    y `G` (con `|L| ≥ n/2` y `S` independiente) contiene un camino de longitud `k`, entonces `T ⊆ G`. -/
theorem piguet_stein_two_star_caterpillars_of_path {n m k a c e : ℕ}
    (hmk : m ≤ k + 1) (ha : 1 ≤ a) (he : 1 ≤ e) (hcℓ : a + c + e + c ≤ k)
    (hmain : c % 2 = 0 ∨ n / 2 + a + e ≤ k)
    {G : SimpleGraph (Fin n)}
    (hL_ge : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n => k ≤ (G.neighborFinset v).card)).card : ℚ))
    (hS_indep : ∀ x y : Fin n, (G.neighborFinset x).card < k →
      (G.neighborFinset y).card < k → ¬ G.Adj x y)
    {q0 : Fin (k + 1) → Fin n} (hq0 : Paths.IsSimplePath G k q0)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) (C : TwoStarCaterpillar T a c e) :
    T.IsContained G := by
  by_cases heven : c % 2 = 0
  · exact piguet_stein_two_star_even_of_path hmk heven hcℓ hS_indep hq0 hT C
  · have hodd : c % 2 = 1 := by omega
    have hℓc : n / 2 + a + e ≤ k := by rcases hmain with h | h; exact absurd h heven; exact h
    have hkn : k + 1 ≤ n := by
      have := Fintype.card_le_of_injective q0 hq0.1; simpa using this
    have hn4 : 4 ≤ n := by omega
    refine piguet_stein_two_star_odd_of_path hmk ha he hodd hcℓ ?_ hL_ge hS_indep hq0 hT C
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-! ### Parte 4: Corolario de números de Ramsey de árboles (Piguet–Stein 2008, Corolario 3) -/

/-- Reducción general de Ramsey: en cualquier 2-coloración `G` (aristas rojas) / `Gᶜ` (aristas
    azules) de `K_{k + m}`, o bien `G` tiene `≥ (k + m)/2` vértices de grado `≥ k`, o bien `Gᶜ`
    tiene `≥ (k + m)/2` vértices de grado `≥ m`. -/
lemma ramsey_degree_dichotomy {k m : ℕ} (G : SimpleGraph (Fin (k + m))) :
    (((k + m : ℕ) : ℚ) / 2 ≤ ({v : Fin (k + m) | k ≤ (G.neighborSet v).ncard}.ncard : ℚ)) ∨
    (((k + m : ℕ) : ℚ) / 2 ≤ ({v : Fin (k + m) | m ≤ (Gᶜ.neighborSet v).ncard}.ncard : ℚ)) := by
  let LR : Finset (Fin (k + m)) := Finset.univ.filter (fun v => k ≤ (G.neighborFinset v).card)
  let LB : Finset (Fin (k + m)) := Finset.univ.filter (fun v => m ≤ (Gᶜ.neighborFinset v).card)
  have hcov : LR ∪ LB = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, LR, LB, Finset.mem_filter, true_and]
    have hcompl_deg : (G.neighborFinset v).card + (Gᶜ.neighborFinset v).card = k + m - 1 := by
      have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rw [mem_neighborFinset] at hw1 hw2
        exact hw2.2 hw1
      have hun : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true, compl_adj]
        constructor
        · rintro (h | ⟨hne, _⟩); exact h.ne.symm; exact hne.symm
        · intro hne; by_cases h : G.Adj v w; exact Or.inl h; exact Or.inr ⟨hne.symm, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
    by_cases hkm0 : k + m = 0
    · omega
    · omega
  have hsum : k + m ≤ LR.card + LB.card := by
    have h1 := Finset.card_union_le LR LB
    rw [hcov, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hR_eq : LR.card = {v : Fin (k + m) | k ≤ (G.neighborSet v).ncard}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v
    have hdeg : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
    simp only [Finset.mem_coe, LR, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hdeg]
  have hB_eq : LB.card = {v : Fin (k + m) | m ≤ (Gᶜ.neighborSet v).ncard}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v
    have hdeg : (Gᶜ.neighborFinset v).card = (Gᶜ.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
    simp only [Finset.mem_coe, LB, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hdeg]
  by_cases hR : k + m ≤ 2 * LR.card
  · left
    rw [← hR_eq]
    have hq : ((k + m : ℕ) : ℚ) ≤ ((2 * LR.card : ℕ) : ℚ) := by exact_mod_cast hR
    push_cast at hq ⊢; linarith
  · right
    rw [← hB_eq]
    have hB : k + m ≤ 2 * LB.card := by omega
    have hq : ((k + m : ℕ) : ℚ) ≤ ((2 * LB.card : ℕ) : ℚ) := by exact_mod_cast hB
    push_cast at hq ⊢; linarith

/-- **Corolario de Ramsey de Piguet–Stein (2008, Corolario 3 — incondicional para todo `k, m ≥ 1`):**
    Para cualesquiera árboles `T₁` (de `k` aristas, `k + 1` vértices) y `T₂` (de `m` aristas,
    `m + 1` vértices) ambos de diámetro `≤ 5`, toda 2-coloración de `K_{k + m}` contiene una copia
    roja de `T₁` o una copia azul de `T₂`, es decir `r(T₁, T₂) ≤ k + m`. -/
theorem piguet_stein_ramsey_diam_le_five {k m : ℕ} (hkm : 1 ≤ k + m)
    (G : SimpleGraph (Fin (k + m)))
    (T₁ : SimpleGraph (Fin (k + 1))) (hT₁ : T₁.IsTree) (hd₁ : ∀ u v : Fin (k + 1), T₁.dist u v ≤ 5)
    (T₂ : SimpleGraph (Fin (m + 1))) (hT₂ : T₂.IsTree) (hd₂ : ∀ u v : Fin (m + 1), T₂.dist u v ≤ 5) :
    T₁.IsContained G ∨ T₂.IsContained Gᶜ := by
  rcases ramsey_degree_dichotomy (k := k) (m := m) G with hR | hB
  · exact Or.inl (Diam5.piguet_stein_diam_le_five hkm le_rfl G hR T₁ hT₁ hd₁)
  · exact Or.inr (Diam5.piguet_stein_diam_le_five hkm le_rfl Gᶜ hB T₂ hT₂ hd₂)

/-! ### Parte 5: Grafos sin `C₄` (en particular *girth* `≥ 5` o `≥ 7`) en Erdős #580 -/

/-- Un grafo simple es libre de `C₄` si no tiene cuatro vértices distintos formando un ciclo de
    longitud 4. (Implicado automáticamente por *girth* `≥ 5` o `≥ 7`.) -/
def IsC4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

/-- **Cota de Reiman / Kővári–Sós–Turán sobre pares comunes:**
    Si `G` no contiene `C₄`, entonces para cualquier `L : Finset (Fin n)`, cada par ordenado de
    vértices distintos de `L` tiene a lo sumo un vecino común, luego
    `∑ v, deg_L(v) * (deg_L(v) - 1) ≤ |L| * (|L| - 1)`. -/
lemma c4_free_cherry_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hC4 : IsC4Free G)
    (L : Finset (Fin n)) :
    ∑ v : Fin n, (G.neighborFinset v ∩ L).card * ((G.neighborFinset v ∩ L).card - 1) ≤
      L.card * (L.card - 1) := by
  let P : Fin n → Finset (Fin n × Fin n) := fun v => (G.neighborFinset v ∩ L).offDiag
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) P := by
    intro v₁ _ v₂ _ hne
    change Disjoint (P v₁) (P v₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_offDiag.mp hp1 with ⟨h1a, h1b, hab⟩
    rcases Finset.mem_offDiag.mp hp2 with ⟨h2a, h2b, _⟩
    have hv1a : G.Adj v₁ p.1 := (mem_neighborFinset G v₁ p.1).mp (Finset.mem_inter.mp h1a).1
    have hv1b : G.Adj v₁ p.2 := (mem_neighborFinset G v₁ p.2).mp (Finset.mem_inter.mp h1b).1
    have hv2a : G.Adj v₂ p.1 := (mem_neighborFinset G v₂ p.1).mp (Finset.mem_inter.mp h2a).1
    have hv2b : G.Adj v₂ p.2 := (mem_neighborFinset G v₂ p.2).mp (Finset.mem_inter.mp h2b).1
    exact hC4 p.1 v₁ p.2 v₂ hv1a.ne.symm hab hv2a.ne.symm hv1b.ne hne hv2b.ne.symm
      ⟨hv1a.symm, hv1b, hv2b.symm, hv2a⟩
  have hsub : Finset.univ.biUnion P ⊆ L.offDiag := by
    intro p hp
    obtain ⟨v, _, hpv⟩ := Finset.mem_biUnion.mp hp
    rcases Finset.mem_offDiag.mp hpv with ⟨ha, hb, hab⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hab⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hle
  have hcard_off : ∀ s : Finset (Fin n), s.offDiag.card = s.card * (s.card - 1) := by
    intro s
    rw [Finset.offDiag_card]
    cases h : s.card with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      calc (t + 1) * (t + 1) - (t + 1) = (t + 1) * t + (t + 1) - (t + 1) := by ring_nf
        _ = (t + 1) * t := Nat.add_sub_cancel _ _
  simpa only [P, hcard_off] using hle

/-- **Teorema (`erdos_580_c4_free`, para todo `n` y todo árbol `T`):**
    Todo grafo simple libre de `C₄` (en particular de *girth* `≥ 5` o `≥ 7`) en `n` vértices con
    al menos `n / 2` vértices de grado `≥ n / 2` contiene todo árbol `T` de orden `m ≤ n / 2`.
    (Prueba: doble conteo de Reiman + Cauchy–Schwarz implica `n ≤ 6`, y `erdos_580_le_21` cierra.) -/
theorem erdos_580_c4_free :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsC4Free G →
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → T.IsContained G := by
  intro n G hC4 hG m hm T hT
  have hn_le6 : n ≤ 6 := by
    by_contra hn7
    push Not at hn7
    let k : ℕ := (n + 1) / 2
    let L : Finset (Fin n) := Finset.univ.filter (fun v => k ≤ (G.neighborFinset v).card)
    have hL_card : n ≤ 2 * L.card := by
      have hk_iff : ∀ d : ℕ, k ≤ d ↔ ((n : ℚ) / 2) ≤ (d : ℚ) := by
        intro d; constructor
        · intro hd; have h1 : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by exact_mod_cast (by omega : n ≤ 2 * d)
          push_cast at h1; linarith
        · intro hd; have h1 : n ≤ 2 * d := by
            have : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by push_cast; linarith
            exact_mod_cast this
          omega
      have hdeg_eq : ∀ z : Fin n, (G.neighborFinset z).card = (G.neighborSet z).ncard := by
        intro z; rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      have hcard_eq : L.card = numHighDegree G := by
        unfold numHighDegree
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [L, hdeg_eq, hk_iff]
      have hq : (n : ℚ) / 2 ≤ (L.card : ℚ) := by rw [hcard_eq]; exact hG
      have hq2 : (n : ℚ) ≤ ((2 * L.card : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq2
    -- Suma de grados `D = ∑ v, deg_L(v) = ∑ u ∈ L, deg(u) ≥ |L| * k`.
    let d : Fin n → ℕ := fun v => (G.neighborFinset v ∩ L).card
    have hsum_d : L.card * k ≤ ∑ v : Fin n, d v := by
      have hswap : ∑ v : Fin n, d v = ∑ u ∈ L, (G.neighborFinset u).card := by
        have h1 : ∀ v : Fin n, d v = ∑ u ∈ L, if G.Adj v u then 1 else 0 := by
          intro v
          dsimp only [d]
          rw [← Finset.card_filter]
          congr 1; ext u
          simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, and_comm]
        have h2 : ∀ u : Fin n, (G.neighborFinset u).card = ∑ v : Fin n, if G.Adj v u then 1 else 0 := by
          intro u
          rw [← Finset.card_filter]
          congr 1; ext v
          simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, adj_comm]
        simp_rw [h1, h2]
        exact Finset.sum_comm
      rw [hswap]
      calc L.card * k = ∑ _u ∈ L, k := by simp
        _ ≤ ∑ u ∈ L, (G.neighborFinset u).card :=
            Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
    -- Reiman: `∑ v, d(v)^2 - ∑ v, d(v) ≤ |L| * (|L| - 1)`.
    have hreiman := c4_free_cherry_bound G hC4 L
    have hsq_le : ∑ v : Fin n, (d v) ^ 2 ≤ L.card * (L.card - 1) + ∑ v : Fin n, d v := by
      have hterm : ∀ v : Fin n, (d v) ^ 2 = d v * (d v - 1) + d v := by
        intro v; cases h : d v with
        | zero => simp
        | succ t => simp [sq, Nat.mul_succ, Nat.succ_mul]
      calc ∑ v : Fin n, (d v) ^ 2
          = ∑ v : Fin n, (d v * (d v - 1) + d v) := Finset.sum_congr rfl (fun v _ => hterm v)
        _ = (∑ v : Fin n, d v * (d v - 1)) + ∑ v : Fin n, d v := Finset.sum_add_distrib
        _ ≤ L.card * (L.card - 1) + ∑ v : Fin n, d v := Nat.add_le_add_right hreiman _
    -- Cauchy–Schwarz: `(∑ v, d(v))^2 ≤ n * ∑ v, d(v)^2`.
    have hcs : (∑ v : Fin n, d v) ^ 2 ≤ n * ∑ v : Fin n, (d v) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun v => (d v : ℤ))
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    -- Combinamos `D = ∑ d ≥ |L| * k` con `D^2 ≤ n * (|L|*(|L|-1) + D)`:
    -- `D * (D - n) ≤ n * |L| * (|L| - 1)`.
    set D : ℕ := ∑ v : Fin n, d v
    have hk2_nat : n ≤ 2 * k := by omega
    have hLk_ge_n : n ≤ L.card * k := by nlinarith only [hL_card, hk2_nat, hn7]
    have hD_ge_n : n ≤ D := le_trans hLk_ge_n hsum_d
    have hcomb : D * (D - n) ≤ n * (L.card * (L.card - 1)) := by
      have h1 : D ^ 2 ≤ n * (L.card * (L.card - 1)) + n * D := by
        calc D ^ 2 ≤ n * ∑ v : Fin n, (d v) ^ 2 := hcs
          _ ≤ n * (L.card * (L.card - 1) + D) := Nat.mul_le_mul_left n hsq_le
          _ = n * (L.card * (L.card - 1)) + n * D := by ring
      have h2 : D * (D - n) + n * D = D ^ 2 := by
        zify [hD_ge_n]; ring
      omega
    have hmono : (L.card * k) * (L.card * k - n) ≤ n * (L.card * (L.card - 1)) :=
      le_trans (Nat.mul_le_mul hsum_d (Nat.sub_le_sub_right hsum_d n)) hcomb
    have hL_pos : 1 ≤ L.card := by omega
    have hmonoZ : ((L.card : ℤ) * (k : ℤ)) * ((L.card : ℤ) * (k : ℤ) - (n : ℤ)) ≤
        (n : ℤ) * ((L.card : ℤ) * ((L.card : ℤ) - 1)) := by
      have := Int.ofNat_le.mpr hmono
      push_cast [hLk_ge_n, hL_pos] at this
      exact this
    have hk2 : (n : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast hk2_nat
    have hL2 : (n : ℤ) ≤ 2 * (L.card : ℤ) := by exact_mod_cast hL_card
    have hnZ : (7 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn7
    have hLZ : (1 : ℤ) ≤ (L.card : ℤ) := by exact_mod_cast hL_pos
    have hstep1 : (k : ℤ) * ((L.card : ℤ) * (k : ℤ) - (n : ℤ)) ≤ (n : ℤ) * ((L.card : ℤ) - 1) := by
      nlinarith only [hmonoZ, hLZ]
    have hstep2 : (n : ℤ) * ((L.card : ℤ) * (n : ℤ) - 2 * (n : ℤ)) ≤ 4 * (n : ℤ) * ((L.card : ℤ) - 1) := by
      have ha1 : (0 : ℤ) ≤ (L.card : ℤ) * (n : ℤ) - 2 * (n : ℤ) := by nlinarith only [hL2, hnZ]
      have ha2 : (L.card : ℤ) * (n : ℤ) - 2 * (n : ℤ) ≤ 2 * ((L.card : ℤ) * (k : ℤ) - (n : ℤ)) := by
        nlinarith only [hk2, hLZ]
      nlinarith only [hstep1, hk2, ha1, ha2, hnZ]
    have hstep3 : (L.card : ℤ) * (n : ℤ) - 2 * (n : ℤ) ≤ 4 * ((L.card : ℤ) - 1) := by
      nlinarith only [hstep2, hnZ]
    nlinarith only [hstep3, hL2, hnZ]
  exact Spiders.erdos_580_le_21 n (by omega) G hG m hm T hT

/-- Versión compatible con `FormalConjectures` (PR `#7133`) para grafos sin `C₄`. -/
theorem erdos_580_fc_c4_free :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsC4Free G →
      ((n : ℝ) / 2) ≤ ({v : Fin n | ((n : ℝ) / 2) ≤ (G.degree v : ℝ)}.ncard : ℝ) →
      ∀ (m : ℕ), (m : ℝ) ≤ (n : ℝ) / 2 →
      ∀ (T : SimpleGraph (Fin m)), T.IsTree → T.IsContained G := by
  intro n G hC4 hG m hm T hT
  have hG_q : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) := by
    have hset : {v : Fin n | ((n : ℝ) / 2) ≤ (G.degree v : ℝ)} =
        {v : Fin n | ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ)} := by
      ext v
      have hdeg : G.degree v = (G.neighborSet v).ncard := by
        rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]; congr 1; ext x; simp
      simp only [Set.mem_ofPred_eq, hdeg]
      constructor <;> intro h
      · have h1 : (n : ℝ) ≤ 2 * ((G.neighborSet v).ncard : ℝ) := by linarith
        have h2 : n ≤ 2 * (G.neighborSet v).ncard := by exact_mod_cast h1
        have h3 : (n : ℚ) ≤ ((2 * (G.neighborSet v).ncard : ℕ) : ℚ) := by exact_mod_cast h2
        push_cast at h3; linarith
      · have h1 : (n : ℚ) ≤ 2 * ((G.neighborSet v).ncard : ℚ) := by linarith
        have h2 : n ≤ 2 * (G.neighborSet v).ncard := by exact_mod_cast h1
        have h3 : (n : ℝ) ≤ ((2 * (G.neighborSet v).ncard : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h3; linarith
    unfold numHighDegree
    rw [← hset]
    have h1 : (n : ℝ) ≤ 2 * ({v : Fin n | ((n : ℝ) / 2) ≤ (G.degree v : ℝ)}.ncard : ℝ) := by linarith
    have h2 : n ≤ 2 * {v : Fin n | ((n : ℝ) / 2) ≤ (G.degree v : ℝ)}.ncard := by exact_mod_cast h1
    have h3 : (n : ℚ) ≤ ((2 * {v : Fin n | ((n : ℝ) / 2) ≤ (G.degree v : ℝ)}.ncard : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have hm_q : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have h1 : (2 * m : ℝ) ≤ (n : ℝ) := by linarith
    have h2 : 2 * m ≤ n := by exact_mod_cast h1
    have h3 : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h2
    push_cast at h3; linarith
  exact erdos_580_c4_free n G hC4 hG_q m hm_q T hT

end Erdos580.Caterpillars
