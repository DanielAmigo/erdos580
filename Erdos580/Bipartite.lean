import Erdos580.Erdos548TreeBound
import Erdos580.PathsAndSmallN

/-!
# Normalización exacta, cotas de Erdős–Sós y pelado bipartito orientado para Erdős #580

Este módulo proporciona la infraestructura estructural **100 % kernel** (sin `native_decide` ni
certificados externos) para demostrar familias infinitas de **Erdős Problem #580** para todo `n`:

1. **`reduce_to_even`**: reduce cualquier orden `n` (par o impar) al caso par `2 * k` con `k = n / 2`.
2. **`exists_normalized_host`**: todo grafo en `2 * k` vértices con `≥ k` vértices de grado `≥ k`
   contiene un subgrafo generador `H` con partición `L ∪ S` (`|L| = |S| = k`), `S` independiente y
   **grado exacto `k`** para todo `v ∈ L`.
3. **Identidades de aristas** (`normalized_handshake`, `normalized_total_edges`):
   `2 * e(H[L]) + e(L, S) = k²` y `e(H) + e(H[L]) = k²`.
4. **Cotas de Erdős–Sós** (vía `Erdos548.tree_free_edge_bound`):
   - `normalized_eL_lower`: `(k - m + 2) * k ≤ e(H[L])`.
   - `normalized_eL_upper_core`: `2 * e(H[L]) ≤ (|K| - 2) * k` para cualquier núcleo árbol `K ⊆ T`.
5. **Pelado bipartito orientado** (`rectangular_peeling`, `embed_bipartite_tree_in_bicore`,
   `normalized_bipartite_peeling_lower`):
   `k * (k - m + |R_B| + 2) + (p - 1) * (q' - 1) ≤ 2 * e(H[L])`.
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos580.Bipartite

/-! ### Parte 1: Reducción impar → par y normalización de grado exacto -/

/-- Reducción general al orden par `2 * k` con `k = n / 2` (para cualquier árbol `T` en `m ≤ n / 2`
    vértices). Si `n = 2k + 1`, borrar el último vértice baja los grados y el número de vértices de
    grado alto en a lo sumo `1`. -/
lemma reduce_to_even {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) :
    ∃ (H : SimpleGraph (Fin (2 * (n / 2)))),
      m ≤ n / 2 ∧
      (n / 2) ≤ (Finset.univ.filter (fun v : Fin (2 * (n / 2)) =>
        n / 2 ≤ (H.neighborFinset v).card)).card ∧
      (T.IsContained H → T.IsContained G) := by
  classical
  let k : ℕ := n / 2
  have hm_le_k : m ≤ k := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hdeg_eq : ∀ z : Fin n, (G.neighborFinset z).card = (G.neighborSet z).ncard := by
    intro z; rw [← Set.ncard_coe_finset (G.neighborFinset z)]; congr 1; ext x; simp
  have hk_ceil : (n + 1) / 2 ≤ (Finset.univ.filter (fun v : Fin n =>
      (n + 1) / 2 ≤ (G.neighborFinset v).card)).card := by
    have hiff : ∀ d : ℕ, (n + 1) / 2 ≤ d ↔ ((n : ℚ) / 2) ≤ (d : ℚ) := by
      intro d; constructor
      · intro hd
        have : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by exact_mod_cast (by omega : n ≤ 2 * d)
        push_cast at this; linarith
      · intro hd
        have h1 : n ≤ 2 * d := by
          have : (n : ℚ) ≤ ((2 * d : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
    have hcard_eq : (Finset.univ.filter (fun v : Fin n => (n + 1) / 2 ≤ (G.neighborFinset v).card)).card =
        numHighDegree G := by
      rw [← Set.ncard_coe_finset]; unfold numHighDegree; congr 1; ext v
      simp [hdeg_eq, hiff]
    have hq : ((n : ℚ) / 2) ≤ ((Finset.univ.filter (fun v : Fin n =>
        (n + 1) / 2 ≤ (G.neighborFinset v).card)).card : ℚ) := by rwa [hcard_eq]
    exact (hiff _).mpr hq
  -- Definimos la inclusión `ι : Fin (2 * k) ↪ Fin n` (id si `n` par, `castSucc` si `n` impar).
  let ι : Fin (2 * k) → Fin n := fun i => ⟨i.1, by omega⟩
  have hι_inj : Function.Injective ι := fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
  let H : SimpleGraph (Fin (2 * k)) := G.comap ι
  refine ⟨H, hm_le_k, ?_, ?_⟩
  · by_cases hpar : n = 2 * k
    · -- Caso par: `ι` es biyección, conserva grados y cardinalidad exactamente.
      have hceil_eq : (n + 1) / 2 = k := by omega
      rw [hceil_eq] at hk_ceil
      let A := Finset.univ.filter (fun v : Fin n => k ≤ (G.neighborFinset v).card)
      let B := Finset.univ.filter (fun v : Fin (2 * k) => k ≤ (H.neighborFinset v).card)
      have hmap : A ⊆ B.image ι := by
        intro v hv
        have hv_deg : k ≤ (G.neighborFinset v).card := (Finset.mem_filter.mp hv).2
        let u : Fin (2 * k) := ⟨v.1, by omega⟩
        have huv : ι u = v := Fin.ext rfl
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩, huv⟩
        have hnbr : G.neighborFinset v ⊆ (H.neighborFinset u).image ι := by
          intro w hw
          have hadj : G.Adj (ι u) w := huv.symm ▸ (mem_neighborFinset G v w).mp hw
          let w' : Fin (2 * k) := ⟨w.1, by omega⟩
          refine Finset.mem_image.mpr ⟨w', (mem_neighborFinset H u w').mpr ?_, Fin.ext rfl⟩
          exact hadj
        have hle := Finset.card_le_card hnbr
        rw [Finset.card_image_of_injective _ hι_inj] at hle
        omega
      have hle := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ hι_inj] at hle
      change k ≤ B.card
      have hA_ge : k ≤ A.card := hk_ceil
      omega
    · -- Caso impar (`n = 2 * k + 1`): solo se omite el vértice `⟨2 * k, _⟩`.
      have hn_odd : n = 2 * k + 1 := by omega
      have hceil_eq : (n + 1) / 2 = k + 1 := by omega
      rw [hceil_eq] at hk_ceil
      let lastV : Fin n := ⟨2 * k, by omega⟩
      let A := Finset.univ.filter (fun v : Fin n => k + 1 ≤ (G.neighborFinset v).card)
      let B := Finset.univ.filter (fun v : Fin (2 * k) => k ≤ (H.neighborFinset v).card)
      have hsub : A ⊆ insert lastV (B.image ι) := by
        intro v hv
        by_cases hlast : v = lastV
        · exact hlast ▸ Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          have hv_lt : v.1 < 2 * k := by
            have : v.1 ≠ 2 * k := fun h => hlast (Fin.ext h)
            omega
          let u : Fin (2 * k) := ⟨v.1, hv_lt⟩
          have huv : ι u = v := Fin.ext rfl
          refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩, huv⟩
          have hv_deg : k + 1 ≤ (G.neighborFinset v).card := (Finset.mem_filter.mp hv).2
          have hnbr : G.neighborFinset v ⊆ insert lastV ((H.neighborFinset u).image ι) := by
            intro w hw
            by_cases hwlast : w = lastV
            · exact hwlast ▸ Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              have hw_lt : w.1 < 2 * k := by
                have : w.1 ≠ 2 * k := fun h => hwlast (Fin.ext h)
                omega
              let w' : Fin (2 * k) := ⟨w.1, hw_lt⟩
              have hadj : G.Adj (ι u) (ι w') := by
                have h1 : G.Adj v w := (mem_neighborFinset G v w).mp hw
                rwa [huv]
              exact Finset.mem_image.mpr ⟨w', (mem_neighborFinset H u w').mpr hadj, Fin.ext rfl⟩
          have hle := Finset.card_le_card hnbr
          have hle2 := Finset.card_insert_le lastV ((H.neighborFinset u).image ι)
          rw [Finset.card_image_of_injective _ hι_inj] at hle2
          omega
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le lastV (B.image ι)
      rw [Finset.card_image_of_injective _ hι_inj] at hle2
      change k ≤ B.card
      have hA_ge : k + 1 ≤ A.card := hk_ceil
      omega
  · rintro ⟨f⟩
    exact ⟨⟨⟨ι ∘ f, fun h => f.toHom.map_adj h⟩, hι_inj.comp f.injective⟩⟩

/-- **Normalización de grado exacto:**
    Todo grafo `G` en `2 * k` vértices con al menos `k` vértices de grado `≥ k` posee un subgrafo
    generador `H ≤ G` y un conjunto `L` de cardinalidad exacta `k` tal que `S = Lᶜ` es independiente
    y todo vértice de `L` tiene grado **exactamente `k`** en `H`. -/
lemma exists_normalized_host {k : ℕ} (G : SimpleGraph (Fin (2 * k)))
    (hG : k ≤ (Finset.univ.filter (fun v : Fin (2 * k) => k ≤ (G.neighborFinset v).card)).card) :
    ∃ (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k))),
      H ≤ G ∧ L.card = k ∧
      (∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y) ∧
      (∀ v ∈ L, (H.neighborFinset v).card = k) := by
  classical
  -- Elegimos `L` de tamaño exacto `k` entre los vértices de grado `≥ k`.
  obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hG
  -- Borramos todas las aristas internas de `Lᶜ` para obtener `G₁ ≤ G`.
  let G₁ : SimpleGraph (Fin (2 * k)) :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ L ∨ y ∈ L)
      symm := by constructor; intro x y ⟨h, hL⟩; exact ⟨h.symm, hL.symm⟩
      loopless := by constructor; intro x ⟨h, _⟩; exact h.ne rfl }
  have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
  have hG₁_deg : ∀ v ∈ L, k ≤ (G₁.neighborFinset v).card := by
    intro v hv
    have hdegG : k ≤ (G.neighborFinset v).card := (Finset.mem_filter.mp (hL_sub hv)).2
    have heq : G₁.neighborFinset v = G.neighborFinset v := by
      ext w; simp only [mem_neighborFinset, G₁]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hv⟩⟩
    rw [heq]; exact hdegG
  -- Elegimos un subgrafo `H ≤ G₁` con `∀ v ∈ L, k ≤ deg_H(v)` minimizando `H.edgeSet.ncard`.
  have hdeg_ncard : ∀ (G' : SimpleGraph (Fin (2 * k))) [DecidableRel G'.Adj] (v : Fin (2 * k)),
      (G'.neighborFinset v).card = (G'.neighborSet v).ncard := fun G' _ v => by
    rw [← Set.ncard_coe_finset (G'.neighborFinset v)]; congr 1; ext x; simp
  let P : ℕ → Prop := fun e => ∃ H : SimpleGraph (Fin (2 * k)),
    H ≤ G₁ ∧ (∀ v ∈ L, k ≤ (H.neighborSet v).ncard) ∧ H.edgeSet.ncard = e
  have hP_ex : ∃ e, P e := ⟨G₁.edgeSet.ncard, G₁, le_rfl,
    fun v hv => by rw [← hdeg_ncard]; exact hG₁_deg v hv, rfl⟩
  let e_min := Nat.find hP_ex
  obtain ⟨H, hH_le, hH_deg_nc, hH_edges⟩ := Nat.find_spec hP_ex
  have hH_deg : ∀ v ∈ L, k ≤ (H.neighborFinset v).card := fun v hv => by
    rw [hdeg_ncard]; exact hH_deg_nc v hv
  have hH_min : ∀ H' : SimpleGraph (Fin (2 * k)),
      H' ≤ G₁ → (∀ v ∈ L, k ≤ (H'.neighborSet v).ncard) → e_min ≤ H'.edgeSet.ncard :=
    fun H' h1 h2 => Nat.find_min' hP_ex ⟨H', h1, h2, rfl⟩
  refine ⟨H, L, hH_le.trans hG₁_le, hL_card, ?_, ?_⟩
  · intro x hx y hy hadj
    have h1 := hH_le hadj
    rcases h1.2 with hxL | hyL
    · exact Finset.mem_compl.mp hx hxL
    · exact Finset.mem_compl.mp hy hyL
  · intro v hv
    have hge : k ≤ (H.neighborFinset v).card := hH_deg v hv
    by_contra hne
    have hgt : k < (H.neighborFinset v).card := lt_of_le_of_ne hge (Ne.symm hne)
    -- Como `v ∉ N_H(v)` y `|L| = k`, `|N_H(v) ∩ L| ≤ k - 1`, luego existe `s ∈ N_H(v) \ L`.
    have hsubL : H.neighborFinset v ∩ L ⊆ L.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hw).2⟩
      intro hvw
      exact ((mem_neighborFinset H v v).mp (hvw ▸ (Finset.mem_inter.mp hw).1)).ne rfl
    have hinter_le : (H.neighborFinset v ∩ L).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hsubL
      rw [Finset.card_erase_of_mem hv, hL_card] at h1
      exact h1
    have hsdiff_pos : 0 < (H.neighborFinset v \ L).card := by
      have := Finset.card_sdiff_add_card_inter (H.neighborFinset v) L
      omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hsdiff_pos
    have hvs : H.Adj v s := (mem_neighborFinset H v s).mp (Finset.mem_sdiff.mp hs).1
    have hs_notL : s ∉ L := (Finset.mem_sdiff.mp hs).2
    -- Borramos la arista `s(v, s)`: no reduce el grado de ningún otro vértice de `L` y `deg(v)` queda `≥ k`.
    let H' : SimpleGraph (Fin (2 * k)) := H.deleteEdges {s(v, s)}
    have hH'_le : H' ≤ G₁ := (deleteEdges_le _).trans hH_le
    have hH'_deg : ∀ u ∈ L, k ≤ (H'.neighborFinset u).card := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        have heq : H'.neighborFinset u = (H.neighborFinset u).erase s := by
          ext w
          simp only [mem_neighborFinset, H', deleteEdges_adj, Set.mem_singleton_iff,
            Finset.mem_erase, Sym2.eq_iff]
          constructor
          · rintro ⟨hadj, hne⟩
            refine ⟨fun hws => hne (Or.inl ⟨trivial, hws⟩), hadj⟩
          · rintro ⟨hws, hadj⟩
            refine ⟨hadj, ?_⟩
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hws h2
            · exact hs_notL (h1 ▸ hu)
        rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset H u s).mpr hvs)]
        omega
      · have heq : H'.neighborFinset u = H.neighborFinset u := by
          ext w
          simp only [mem_neighborFinset, H', deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          refine ⟨fun h => h.1, fun hadj => ⟨hadj, ?_⟩⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact huv h1
          · exact hs_notL (h1 ▸ hu)
        rw [heq]
        exact hH_deg u hu
    have hlt_edges : H'.edgeSet.ncard < H.edgeSet.ncard := by
      apply Set.ncard_lt_ncard
      · refine ⟨edgeSet_mono (deleteEdges_le _), ?_⟩
        intro hsub
        have hmem : s(v, s) ∈ H.edgeSet := hvs
        have hmem' : s(v, s) ∈ H'.edgeSet := hsub hmem
        simp [H', edgeSet_deleteEdges] at hmem'
      · exact Set.toFinite _
    have hge_min := hH_min H' hH'_le (fun u hu => by rw [← hdeg_ncard]; exact hH'_deg u hu)
    omega

/-! ### Parte 2: Conteo de aristas y cotas de Erdős–Sós en el host normalizado -/

/-- Número de aristas en `H` que cruzan de `X` a `Y` (contadas desde `X`). -/
noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (H.neighborFinset x ∩ Y).card

lemma cutEdges_symm {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X Y : Finset V) :
    cutEdges H X Y = cutEdges H Y X := by
  classical
  unfold cutEdges
  have h1 : ∀ x, (H.neighborFinset x ∩ Y).card = ∑ y ∈ Y, if H.Adj x y then 1 else 0 := fun x => by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext y; simp [mem_neighborFinset, and_comm]
  have h2 : ∀ y, (H.neighborFinset y ∩ X).card = ∑ x ∈ X, if H.Adj x y then 1 else 0 := fun y => by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext x; simp [mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Suma de grados internos en `L`: `∑ v ∈ L, |N_H(v) ∩ L| = 2 * e(H[L])`. -/
lemma sum_internal_deg_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (L : Finset V) :
    ∑ v ∈ L, (H.neighborFinset v ∩ L).card =
      2 * (H.induce (L : Set V)).edgeSet.ncard := by
  classical
  let HL := H.induce (L : Set V)
  have hsum := HL.sum_degrees_eq_twice_card_edges
  have hedge : HL.edgeFinset.card = HL.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  rw [hedge] at hsum
  rw [← hsum]
  rw [← Finset.sum_coe_sort L (fun v => (H.neighborFinset v ∩ L).card)]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have himg : (HL.neighborFinset v).image Subtype.val = H.neighborFinset v.1 ∩ L := by
    ext w
    simp only [Finset.mem_image, mem_neighborFinset, HL, induce_adj, Finset.mem_inter]
    constructor
    · rintro ⟨⟨u, hu⟩, hadj, rfl⟩; exact ⟨hadj, hu⟩
    · rintro ⟨hadj, hw⟩; exact ⟨⟨w, hw⟩, hadj, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

/-- **Identidad de handshake en el host normalizado:** `2 * e(H[L]) + e(L, S) = k²`. -/
lemma normalized_handshake {k : ℕ} (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k) :
    2 * (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard + cutEdges H L Lᶜ = k * k := by
  classical
  rw [← sum_internal_deg_eq_twice_edges H L]
  unfold cutEdges
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ v ∈ L, (H.neighborFinset v ∩ L).card + (H.neighborFinset v ∩ Lᶜ).card = k := by
    intro v hv
    have hdisj : Disjoint (H.neighborFinset v ∩ L) (H.neighborFinset v ∩ Lᶜ) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      Finset.union_compl, Finset.inter_univ]
    exact hL_deg v hv
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hL_card]

/-- **Identidad total de aristas en el host normalizado:** `e(H) + e(H[L]) = k²`. -/
lemma normalized_total_edges {k : ℕ} (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k)
    (hS_indep : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k) :
    H.edgeSet.ncard + (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard = k * k := by
  classical
  have hhand := normalized_handshake H L hL_card hL_deg
  have hsum_all := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  rw [hedge] at hsum_all
  have hsplit : ∑ v : Fin (2 * k), H.degree v =
      (∑ v ∈ L, (H.neighborFinset v).card) + (∑ s ∈ Lᶜ, (H.neighborFinset s).card) := by
    simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.sum_add_sum_compl L _).symm
  have hsumL : ∑ v ∈ L, (H.neighborFinset v).card = k * k := by
    rw [Finset.sum_congr rfl (fun v hv => hL_deg v hv), Finset.sum_const, smul_eq_mul, hL_card]
  have hsumS : ∑ s ∈ Lᶜ, (H.neighborFinset s).card = cutEdges H L Lᶜ := by
    rw [cutEdges_symm]
    unfold cutEdges
    refine Finset.sum_congr rfl ?_
    intro s hs
    apply congrArg Finset.card; ext w
    simp only [Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun hadj => ⟨hadj, ?_⟩, fun h => h.1⟩
    by_contra hw
    exact hS_indep s hs w (Finset.mem_compl.mpr hw) hadj
  omega

/-- **Cota inferior de Erdős–Sós en el host normalizado:**
    Si `H` evita un árbol `T` de `m` vértices (`2 ≤ m ≤ k`), entonces `(k - m + 2) * k ≤ e(H[L])`
    (en particular, `2 * k ≤ e(H[L])`). -/
lemma normalized_eL_lower {k m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k)
    (hS_indep : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (hfree : ¬ T.IsContained H) :
    (k - m + 2) * k ≤ (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard := by
  have htot := normalized_total_edges H L hL_card hS_indep hL_deg
  have h548 := Erdos548.tree_free_edge_bound T hT (by simpa using hm2) H
    (by simp only [Fintype.card_fin]; omega) hfree
  simp only [Fintype.card_fin] at h548
  -- `2 * H.edgeSet.ncard ≤ (m - 2) * (2 * k)` y `H.edgeSet.ncard + eL = k * k`.
  have hle : H.edgeSet.ncard ≤ (m - 2) * k := by
    have : 2 * H.edgeSet.ncard ≤ 2 * ((m - 2) * k) := by nlinarith only [h548]
    omega
  have hsum : (m - 2) * k + (k - m + 2) * k = k * k := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- **Cota superior de Erdős–Sós para un núcleo árbol `K ⊆ T`:**
    Si `K` induce un árbol de orden `≥ 2` y todo vértice fuera de `K` es una hoja cuyo único vecino
    está en `K`, entonces `2 * e(H[L]) ≤ (K.card - 2) * k`. -/
lemma normalized_eL_upper_core {k m : ℕ} (hmk : m ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hfree : ¬ T.IsContained H)
    (K : Finset (Fin m)) (hK2 : 2 ≤ K.card)
    (hF : (T.induce (K : Set (Fin m))).IsTree)
    (parent : Fin m → Fin m) (hpar_in : ∀ w ∉ K, parent w ∈ K)
    (hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w) :
    2 * (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard ≤ (K.card - 2) * k := by
  classical
  have hk_pos : 0 < k := by
    have := Finset.card_le_univ K; rw [Fintype.card_fin] at this; omega
  have hF_free : ¬ (T.induce (K : Set (Fin m))).IsContained (H.induce (L : Set (Fin (2 * k)))) := by
    rintro ⟨f⟩
    let φ : Fin m → Fin (2 * k) := fun x =>
      if hx : x ∈ K then (f ⟨x, hx⟩).1 else ⟨0, by omega⟩
    refine hfree (Diam5.extend_embedding_leaves T H K parent hpar_in hleaves φ ?_ ?_ ?_)
    · intro x hx y hy hxy
      simp only [φ, dif_pos hx, dif_pos hy] at hxy
      have := f.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
    · intro x hx y hy hxy
      simp only [φ, dif_pos hx, dif_pos hy]
      exact f.toHom.map_adj (show (T.induce (K : Set (Fin m))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    · intro w hw
      have hpK : parent w ∈ K := hpar_in w hw
      have hφ_inL : φ (parent w) ∈ L := by simp only [φ, dif_pos hpK]; exact (f ⟨parent w, hpK⟩).2
      have hdeg := hL_deg (φ (parent w)) hφ_inL
      omega
  have hcardK : Fintype.card (K : Set (Fin m)) = K.card := by simp
  have hcardL : Fintype.card (L : Set (Fin (2 * k))) = k := by simp [hL_card]
  have h548 := Erdos548.tree_free_edge_bound
    (T.induce (K : Set (Fin m))) hF (by rw [hcardK]; exact hK2)
    (H.induce (L : Set (Fin (2 * k)))) (by rw [hcardL]; exact hk_pos) hF_free
  rw [hcardK, hcardL] at h548
  exact h548

/-! ### Parte 3: Pelado bipartito orientado (`BipartitePeeling`) -/

/-- Un subgrafo bipartito no vacío `(A, B) ⊆ (X, Y)` con grados mínimos orientados `b + 1` en `A`
    y `a + 1` en `B`. -/
def HasBicore {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X Y : Finset V) (a b : ℕ) : Prop :=
  ∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧
    a + 1 ≤ A.card ∧ b + 1 ≤ B.card ∧
    (∀ x ∈ A, b + 1 ≤ (H.neighborFinset x ∩ B).card) ∧
    (∀ y ∈ B, a + 1 ≤ (H.neighborFinset y ∩ A).card)

lemma cutEdges_le_mul {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X Y : Finset V) :
    cutEdges H X Y ≤ X.card * Y.card := by
  classical
  unfold cutEdges
  calc ∑ x ∈ X, (H.neighborFinset x ∩ Y).card
      ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum (fun _ _ => Finset.card_le_card Finset.inter_subset_right)
    _ = X.card * Y.card := by simp

/-- **Pelado rectangular:** si `(X, Y)` no contiene un `(a, b)`-bicore (con `a ≤ |X|`, `b ≤ |Y|`),
    entonces `e(X, Y) + a * b ≤ b * |X| + a * |Y|`. -/
lemma rectangular_peeling {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X Y : Finset V)
    (a b : ℕ) (hX : a ≤ X.card) (hY : b ≤ Y.card) (hno : ¬ HasBicore H X Y a b) :
    cutEdges H X Y + a * b ≤ b * X.card + a * Y.card := by
  classical
  have go : ∀ N : ℕ, ∀ A B : Finset V, A.card + B.card = N →
      a ≤ A.card → b ≤ B.card → ¬ HasBicore H A B a b →
      cutEdges H A B + a * b ≤ b * A.card + a * B.card := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro A B hN hA hB hnoAB
      by_cases ha : A.card = a
      · have h := cutEdges_le_mul H A B; rw [ha] at h ⊢; nlinarith only [h]
      by_cases hb : B.card = b
      · have h := cutEdges_le_mul H A B; rw [hb] at h ⊢; nlinarith only [h]
      have hA1 : a + 1 ≤ A.card := by omega
      have hB1 : b + 1 ≤ B.card := by omega
      by_cases hl : ∀ x ∈ A, b + 1 ≤ (H.neighborFinset x ∩ B).card
      · have hr : ¬ ∀ y ∈ B, a + 1 ≤ (H.neighborFinset y ∩ A).card := fun hr =>
          hnoAB ⟨A, B, Finset.Subset.refl _, Finset.Subset.refl _, hA1, hB1, hl, hr⟩
        push Not at hr
        obtain ⟨y, hy, hydeg⟩ := hr
        have hcardB : (B.erase y).card + 1 = B.card := by rw [Finset.card_erase_of_mem hy]; omega
        have hno' : ¬ HasBicore H A (B.erase y) a b := by
          rintro ⟨C, D, hC, hD, h1, h2, h3, h4⟩
          exact hnoAB ⟨C, D, hC, hD.trans (Finset.erase_subset y B), h1, h2, h3, h4⟩
        have hi := ih (A.card + (B.erase y).card) (by omega) A (B.erase y) rfl hA (by omega) hno'
        have herase : cutEdges H A (B.erase y) + (H.neighborFinset y ∩ A).card = cutEdges H A B := by
          rw [cutEdges_symm H A (B.erase y), cutEdges_symm H A B]
          unfold cutEdges
          exact Finset.sum_erase_add B (fun z => (H.neighborFinset z ∩ A).card) hy
        nlinarith only [hi, herase, hydeg, hcardB, show a * ((B.erase y).card + 1) = a * B.card by rw [hcardB]]
      · push Not at hl
        obtain ⟨x, hx, hxdeg⟩ := hl
        have hcardA : (A.erase x).card + 1 = A.card := by rw [Finset.card_erase_of_mem hx]; omega
        have hno' : ¬ HasBicore H (A.erase x) B a b := by
          rintro ⟨C, D, hC, hD, h1, h2, h3, h4⟩
          exact hnoAB ⟨C, D, hC.trans (Finset.erase_subset x A), hD, h1, h2, h3, h4⟩
        have hi := ih ((A.erase x).card + B.card) (by omega) (A.erase x) B rfl (by omega) hB hno'
        have herase : cutEdges H (A.erase x) B + (H.neighborFinset x ∩ B).card = cutEdges H A B := by
          unfold cutEdges
          exact Finset.sum_erase_add A (fun z => (H.neighborFinset z ∩ B).card) hx
        nlinarith only [hi, herase, hxdeg, hcardA, show b * ((A.erase x).card + 1) = b * A.card by rw [hcardA]]
  exact go (X.card + Y.card) X Y rfl hX hY hno

/-- Todo árbol finito con al menos `2` vértices posee una hoja (vértice de grado `1`). -/
lemma exists_tree_leaf {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) (hF : F.IsTree) (hU : 2 ≤ Fintype.card U) :
    ∃ w p : U, F.degree w = 1 ∧ F.Adj w p ∧ ∀ z : U, F.Adj w z → z = p := by
  classical
  have hsum := F.sum_degrees_eq_twice_card_edges
  have hedges : F.edgeFinset.card + 1 = Fintype.card U := by
    have := hF.card_edgeFinset
    omega
  have hex_lt2 : ∃ w : U, F.degree w < 2 := by
    by_contra hall
    push Not at hall
    have hge : 2 * Fintype.card U ≤ ∑ v : U, F.degree v := by
      calc 2 * Fintype.card U = ∑ _v : U, 2 := by simp [mul_comm]
        _ ≤ ∑ v : U, F.degree v := Finset.sum_le_sum (fun v _ => hall v)
    omega
  obtain ⟨w, hw_lt2⟩ := hex_lt2
  have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hwp⟩ := hF.connected.preconnected.exists_adj_of_nontrivial w
  have hw_pos : 1 ≤ F.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨p, (mem_neighborFinset F w p).mpr hwp⟩
  have hw1 : F.degree w = 1 := by omega
  obtain ⟨p', hwp', huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw1
  exact ⟨w, p', hw1, hwp', huniq⟩

/-- Incrustación ávida de un árbol bipartito `F` (con partes de tamaños `≤ p₀` y `≤ q₀`) en dos
    conjuntos disjuntos `(A, B)` con grados mínimos `q₀` en `A` y `p₀` en `B`. -/
lemma embed_bipartite_tree_in_bicore {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (p₀ q₀ : ℕ) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_deg : ∀ x ∈ A, q₀ ≤ (H.neighborFinset x ∩ B).card)
    (hB_deg : ∀ y ∈ B, p₀ ≤ (H.neighborFinset y ∩ A).card) :
    ∀ (N : ℕ) (U : Type) [Fintype U] [DecidableEq U]
      (F : SimpleGraph U) (_hF : F.IsTree) (_hN : Fintype.card U = N) (_hpos : 1 ≤ N)
      (side : U → Bool) (_hbip : ∀ u v, F.Adj u v → side u ≠ side v)
      (_hp : (Finset.univ.filter (fun u => side u = true)).card ≤ p₀)
      (_hq : (Finset.univ.filter (fun u => side u = false)).card ≤ q₀),
      ∃ f : U → V, Function.Injective f ∧
        (∀ u v, F.Adj u v → H.Adj (f u) (f v)) ∧
        (∀ u, (side u = true → f u ∈ A) ∧ (side u = false → f u ∈ B)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro U _ _ F hF hN hpos side hbip hp hq
    classical
    by_cases hN1 : N = 1
    · have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hA_ne
      obtain ⟨y₀, hy₀⟩ := hB_ne
      refine ⟨fun u => if side u = true then x₀ else y₀,
        fun a b _ => Subsingleton.elim a b,
        fun u v huv => absurd (Subsingleton.elim u v) huv.ne, ?_⟩
      intro u
      cases h : side u
      · simp [h, hy₀]
      · simp [h, hx₀]
    · have hU2 : 2 ≤ Fintype.card U := by omega
      obtain ⟨w, par, hw_deg, hw_adj, hw_uniq⟩ := exists_tree_leaf F hF hU2
      let U' : Type := ({w}ᶜ : Set U)
      let F' : SimpleGraph U' := F.induce ({w}ᶜ : Set U)
      have hF' : F'.IsTree :=
        ⟨hF.connected.induce_compl_singleton_of_degree_eq_one hw_deg, hF.isAcyclic.induce _⟩
      have hcard' : Fintype.card U' = N - 1 := by
        simp only [U', Fintype.card_compl_set, Fintype.card_unique, hN]
      let side' : U' → Bool := fun u => side u.1
      have hbip' : ∀ u v : U', F'.Adj u v → side' u ≠ side' v := fun u v h => hbip u.1 v.1 h
      have hpart_le : ∀ b : Bool,
          (Finset.univ.filter (fun u : U' => side' u = b)).card ≤
            (Finset.univ.filter (fun u : U => side u = b)).card := by
        intro b
        have hsub : (Finset.univ.filter (fun u : U' => side' u = b)).image Subtype.val ⊆
            Finset.univ.filter (fun u : U => side u = b) := by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hle
      obtain ⟨f', hf'_inj, hf'_adj, hf'_side⟩ :=
        ih (N - 1) (by omega) U' F' hF' hcard' (by omega) side' hbip'
          ((hpart_le true).trans hp) ((hpart_le false).trans hq)
      have hpar_ne : par ≠ w := hw_adj.ne.symm
      let par' : U' := ⟨par, hpar_ne⟩
      -- Buscamos una imagen libre `img_w` para la hoja `w` adyacente a `f' par'`.
      have hex_img : ∃ v : V, H.Adj (f' par') v ∧ (∀ u : U', f' u ≠ v) ∧
          (side w = true → v ∈ A) ∧ (side w = false → v ∈ B) := by
        cases hsw : side w
        · -- `side w = false`, luego `side par = true`, así `f' par' ∈ A`.
          have hspar : side par = true := by
            have := hbip w par hw_adj; rw [hsw] at this; cases h : side par <;> simp_all
          have hfp_inA : f' par' ∈ A := (hf'_side par').1 hspar
          have hdegB : q₀ ≤ (H.neighborFinset (f' par') ∩ B).card := hA_deg (f' par') hfp_inA
          let usedB : Finset V := (Finset.univ.filter (fun u : U' => side' u = false)).image f'
          have hused_lt : usedB.card < q₀ := by
            have hsub : (Finset.univ.filter (fun u : U' => side' u = false)).image Subtype.val ⊆
                (Finset.univ.filter (fun u : U => side u = false)).erase w := by
              intro x hx
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩
            have hw_mem : w ∈ Finset.univ.filter (fun u : U => side u = false) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsw⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_erase_of_mem hw_mem] at hle
            have hpos_q : 1 ≤ (Finset.univ.filter (fun u : U => side u = false)).card :=
              Finset.card_pos.mpr ⟨w, hw_mem⟩
            have hcard_u : usedB.card = (Finset.univ.filter (fun u : U' => side' u = false)).card :=
              Finset.card_image_of_injective _ hf'_inj
            omega
          have hpos_diff : 0 < ((H.neighborFinset (f' par') ∩ B) \ usedB).card := by
            have := Finset.card_sdiff_add_card_inter (H.neighborFinset (f' par') ∩ B) usedB
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.neighborFinset (f' par') ∩ B) (s₂ := usedB))
            omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_diff
          have hv_mem := Finset.mem_sdiff.mp hv
          have hv_adj : H.Adj (f' par') v := (mem_neighborFinset H _ _).mp (Finset.mem_inter.mp hv_mem.1).1
          have hv_inB : v ∈ B := (Finset.mem_inter.mp hv_mem.1).2
          refine ⟨v, hv_adj, ?_, by simp, fun _ => hv_inB⟩
          intro u hu
          cases hsu : side' u
          · exact hv_mem.2 (hu ▸ Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsu⟩, rfl⟩)
          · exact Finset.disjoint_left.mp hAB (hu ▸ (hf'_side u).1 hsu) hv_inB
        · -- `side w = true`, luego `side par = false`, así `f' par' ∈ B`.
          have hspar : side par = false := by
            have := hbip w par hw_adj; rw [hsw] at this; cases h : side par <;> simp_all
          have hfp_inB : f' par' ∈ B := (hf'_side par').2 hspar
          have hdegA : p₀ ≤ (H.neighborFinset (f' par') ∩ A).card := hB_deg (f' par') hfp_inB
          let usedA : Finset V := (Finset.univ.filter (fun u : U' => side' u = true)).image f'
          have hused_lt : usedA.card < p₀ := by
            have hsub : (Finset.univ.filter (fun u : U' => side' u = true)).image Subtype.val ⊆
                (Finset.univ.filter (fun u : U => side u = true)).erase w := by
              intro x hx
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩
            have hw_mem : w ∈ Finset.univ.filter (fun u : U => side u = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsw⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_erase_of_mem hw_mem] at hle
            have hpos_p : 1 ≤ (Finset.univ.filter (fun u : U => side u = true)).card :=
              Finset.card_pos.mpr ⟨w, hw_mem⟩
            have hcard_u : usedA.card = (Finset.univ.filter (fun u : U' => side' u = true)).card :=
              Finset.card_image_of_injective _ hf'_inj
            omega
          have hpos_diff : 0 < ((H.neighborFinset (f' par') ∩ A) \ usedA).card := by
            have := Finset.card_sdiff_add_card_inter (H.neighborFinset (f' par') ∩ A) usedA
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.neighborFinset (f' par') ∩ A) (s₂ := usedA))
            omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_diff
          have hv_mem := Finset.mem_sdiff.mp hv
          have hv_adj : H.Adj (f' par') v := (mem_neighborFinset H _ _).mp (Finset.mem_inter.mp hv_mem.1).1
          have hv_inA : v ∈ A := (Finset.mem_inter.mp hv_mem.1).2
          refine ⟨v, hv_adj, ?_, fun _ => hv_inA, by simp⟩
          intro u hu
          cases hsu : side' u
          · exact Finset.disjoint_left.mp hAB hv_inA (hu ▸ (hf'_side u).2 hsu)
          · exact hv_mem.2 (hu ▸ Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsu⟩, rfl⟩)
      obtain ⟨v, hv_adj, hv_fresh, hv_sideA, hv_sideB⟩ := hex_img
      let f : U → V := fun u => if h : u = w then v else f' ⟨u, h⟩
      refine ⟨f, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a = w <;> by_cases hb : b = w
        · exact ha.trans hb.symm
        · simp only [f, dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hv_fresh _)
        · simp only [f, dif_neg ha, dif_pos hb] at hab; exact absurd hab (hv_fresh _)
        · simp only [f, dif_neg ha, dif_neg hb] at hab
          exact congrArg Subtype.val (hf'_inj hab)
      · intro a b hab
        by_cases ha : a = w
        · subst ha
          have hb_eq : b = par := hw_uniq b hab
          subst hb_eq
          simp only [f, dif_pos rfl, dif_neg hpar_ne]
          exact hv_adj.symm
        · by_cases hb : b = w
          · subst hb
            have ha_eq : a = par := hw_uniq a hab.symm
            subst ha_eq
            simp only [f, dif_neg hpar_ne, dif_pos rfl]
            exact hv_adj
          · simp only [f, dif_neg ha, dif_neg hb]
            exact hf'_adj ⟨a, ha⟩ ⟨b, hb⟩ hab
      · intro u
        by_cases hu : u = w
        · subst hu; simp only [f, dif_pos rfl]; exact ⟨hv_sideA, hv_sideB⟩
        · simp only [f, dif_neg hu]; exact hf'_side ⟨u, hu⟩

/-- Quitar cualquier conjunto independiente `R` de hojas de un árbol `T` (con `Rᶜ` no vacío) deja
    un árbol inducido. -/
lemma induce_compl_indep_leaves_isTree {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) (hT : T.IsTree) :
    ∀ (R : Finset U),
      (∀ w ∈ R, T.degree w = 1) →
      (∀ w ∈ R, ∀ z ∈ R, ¬ T.Adj w z) →
      Rᶜ.Nonempty →
      (T.induce ((Rᶜ : Finset U) : Set U)).IsTree := by
  classical
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ _ _
    obtain ⟨u⟩ := hT.connected.nonempty
    have : Nonempty (((∅ : Finset U)ᶜ : Finset U) : Set U) := ⟨⟨u, by simp⟩⟩
    have hconn : (T.induce (((∅ : Finset U)ᶜ : Finset U) : Set U)).Connected := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨p⟩ := hT.connected a.1 b.1
      exact ⟨p.induce (((∅ : Finset U)ᶜ : Finset U) : Set U) (fun z _ => by simp)⟩
    exact ⟨hconn, hT.isAcyclic.induce _⟩
  | @insert w R hw_not ih =>
    intro hdeg hindep hne
    have hneR : Rᶜ.Nonempty := by
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp hu (Finset.mem_insert_of_mem h))⟩
    have hTR : (T.induce ((Rᶜ : Finset U) : Set U)).IsTree :=
      ih (fun x hx => hdeg x (Finset.mem_insert_of_mem hx))
         (fun x hx y hy => hindep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
         hneR
    have hw_in : w ∈ ((Rᶜ : Finset U) : Set U) := by simp [hw_not]
    let w' : ((Rᶜ : Finset U) : Set U) := ⟨w, hw_in⟩
    have hw'_deg : (T.induce ((Rᶜ : Finset U) : Set U)).degree w' = 1 := by
      have hw1 : T.degree w = 1 := hdeg w (Finset.mem_insert_self w R)
      obtain ⟨p, hwp, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw1
      have hp_notR : p ∉ R := fun hpR =>
        hindep w (Finset.mem_insert_self w R) p (Finset.mem_insert_of_mem hpR) hwp
      refine SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨⟨p, by simp [hp_notR]⟩, hwp, ?_⟩
      intro z hz
      exact Subtype.ext (huniq z.1 hz)
    have hstep := hTR.connected.induce_compl_singleton_of_degree_eq_one hw'_deg
    -- Transferimos conectividad por el isomorfismo natural `((insert w R)ᶜ) ≃ ({w'}ᶜ : Set (Rᶜ))`.
    have hconn : (T.induce (((insert w R)ᶜ : Finset U) : Set U)).Connected := by
      obtain ⟨u, hu⟩ := hne
      have : Nonempty (((insert w R)ᶜ : Finset U) : Set U) := ⟨⟨u, hu⟩⟩
      refine ⟨fun a b => ?_⟩
      have ha1 : a.1 ∈ ((Rᶜ : Finset U) : Set U) := by
        have := Finset.mem_compl.mp (Finset.mem_coe.mp a.2)
        exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (fun h => this (Finset.mem_insert_of_mem h)))
      have ha2 : (⟨a.1, ha1⟩ : ((Rᶜ : Finset U) : Set U)) ≠ w' := by
        intro h
        have := Finset.mem_compl.mp (Finset.mem_coe.mp a.2)
        exact this ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_self w R)
      have hb1 : b.1 ∈ ((Rᶜ : Finset U) : Set U) := by
        have := Finset.mem_compl.mp (Finset.mem_coe.mp b.2)
        exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (fun h => this (Finset.mem_insert_of_mem h)))
      have hb2 : (⟨b.1, hb1⟩ : ((Rᶜ : Finset U) : Set U)) ≠ w' := by
        intro h
        have := Finset.mem_compl.mp (Finset.mem_coe.mp b.2)
        exact this ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_self w R)
      obtain ⟨p⟩ := hstep ⟨⟨a.1, ha1⟩, ha2⟩ ⟨⟨b.1, hb1⟩, hb2⟩
      let f : ({w'}ᶜ : Set ((Rᶜ : Finset U) : Set U)) → (((insert w R)ᶜ : Finset U) : Set U) :=
        fun x => ⟨x.1.1, by
          refine Finset.mem_coe.mpr (Finset.mem_compl.mpr ?_)
          rw [Finset.mem_insert]; rintro (h | h)
          · exact x.2 (Subtype.ext h)
          · exact Finset.mem_compl.mp (Finset.mem_coe.mp x.1.2) h⟩
      have hf : ∀ x y, ((T.induce ((Rᶜ : Finset U) : Set U)).induce {w'}ᶜ).Adj x y →
          (T.induce (((insert w R)ᶜ : Finset U) : Set U)).Adj (f x) (f y) := fun _ _ h => h
      exact ⟨p.map ⟨f, hf _ _⟩⟩
    exact ⟨hconn, hT.isAcyclic.induce _⟩

/-- **Cota inferior de pelado bipartito orientado en el host normalizado:**
    Si `T` tiene bipartición `side`, conjunto de hojas `R_B` en el lado `false`, con
    `p = |{side = true}| ≥ 1` y `q' = |{side = false} \ R_B| ≥ 1`, y `H` evita `T`, entonces
    `k * (k - m + R_B.card + 2) + (p - 1) * (q' - 1) ≤ 2 * e(H[L])`. -/
lemma normalized_bipartite_peeling_lower {k m : ℕ} (hmk : m ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (hfree : ¬ T.IsContained H)
    (side : Fin m → Bool) (hbip : ∀ u v, T.Adj u v → side u ≠ side v)
    (R_B : Finset (Fin m)) (hRB_side : ∀ w ∈ R_B, side w = false)
    (hRB_leaf : ∀ w ∈ R_B, T.degree w = 1)
    (hp1 : 1 ≤ (Finset.univ.filter (fun u => side u = true)).card)
    (hq'1 : 1 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card) :
    let p := (Finset.univ.filter (fun u => side u = true)).card
    let q' := ((Finset.univ.filter (fun u => side u = false)) \ R_B).card
    k * (k - m + R_B.card + 2) + (p - 1) * (q' - 1) ≤
      2 * (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard := by
  classical
  dsimp only
  set p := (Finset.univ.filter (fun u => side u = true)).card
  set q' := ((Finset.univ.filter (fun u => side u = false)) \ R_B).card
  have hRB_sub : R_B ⊆ Finset.univ.filter (fun u => side u = false) :=
    fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hRB_side w hw⟩
  have hp_add_q : p + (Finset.univ.filter (fun u => side u = false)).card = m := by
    have hdisj : Disjoint (Finset.univ.filter (fun u => side u = true))
        (Finset.univ.filter (fun u => side u = false)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun u => side u = true) ∪
        Finset.univ.filter (fun u => side u = false) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases side u <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hq'_add : q' + R_B.card = (Finset.univ.filter (fun u => side u = false)).card :=
    Finset.card_sdiff_add_card_eq_card hRB_sub
  have hp_le_k : p - 1 ≤ L.card := by omega
  have hq'_le_k : q' - 1 ≤ Lᶜ.card := by
    have := Finset.card_compl_add_card L
    rw [Fintype.card_fin, hL_card] at this
    omega
  -- Probamos que `(L, Lᶜ)` no puede contener un `(p - 1, q' - 1)`-bicore en `H`.
  have hno_bicore : ¬ HasBicore H L Lᶜ (p - 1) (q' - 1) := by
    rintro ⟨A, B, hAL, hBS, hA_card, hB_card, hA_deg, hB_deg⟩
    have hAB_disj : Disjoint A B := Disjoint.mono hAL hBS disjoint_compl_right
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hRB_indep : ∀ w ∈ R_B, ∀ z ∈ R_B, ¬ T.Adj w z := fun w hw z hz hadj =>
      hbip w z hadj ((hRB_side w hw).trans (hRB_side z hz).symm)
    let K : Finset (Fin m) := R_Bᶜ
    have hK_ne : K.Nonempty := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < p)
      have hst : side u = true := (Finset.mem_filter.mp hu).2
      exact ⟨u, Finset.mem_compl.mpr (fun h => by have := hRB_side u h; simp_all)⟩
    have hTK : (T.induce (K : Set (Fin m))).IsTree :=
      induce_compl_indep_leaves_isTree T hT R_B hRB_leaf hRB_indep hK_ne
    have hK_pos : 1 ≤ Fintype.card (K : Set (Fin m)) := by
      have : Fintype.card (K : Set (Fin m)) = K.card := by simp
      rw [this]; exact Finset.card_pos.mpr hK_ne
    have hp_K : (Finset.univ.filter (fun u : (K : Set (Fin m)) => side u.1 = true)).card ≤ p := by
      have hsub : (Finset.univ.filter (fun u : (K : Set (Fin m)) => side u.1 = true)).image Subtype.val ⊆
          Finset.univ.filter (fun u : Fin m => side u = true) := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
    have hq'_K : (Finset.univ.filter (fun u : (K : Set (Fin m)) => side u.1 = false)).card ≤ q' := by
      have hsub : (Finset.univ.filter (fun u : (K : Set (Fin m)) => side u.1 = false)).image Subtype.val ⊆
          (Finset.univ.filter (fun u : Fin m => side u = false)) \ R_B := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, ?_⟩
        exact Finset.mem_compl.mp (Finset.mem_coe.mp u.2)
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
    obtain ⟨f, hf_inj, hf_adj, hf_side⟩ :=
      embed_bipartite_tree_in_bicore H A B hAB_disj p q' hA_ne hB_ne
        (fun x hx => by have := hA_deg x hx; omega)
        (fun y hy => by have := hB_deg y hy; omega)
        (Fintype.card (K : Set (Fin m))) (K : Set (Fin m))
        (T.induce (K : Set (Fin m))) hTK rfl hK_pos
        (fun u => side u.1) (fun u v h => hbip u.1 v.1 h) hp_K hq'_K
    -- Extendemos `f` a las hojas `R_B` mediante `extend_embedding_leaves` (todos sus padres están en `L`).
    have hpar_ex : ∀ w : Fin m, w ∉ K → ∃ par : Fin m, par ∈ K ∧ side par = true ∧
        ∀ z : Fin m, T.Adj w z → z = par := by
      intro w hw
      have hwR : w ∈ R_B := by simpa [K] using hw
      obtain ⟨par, hwp, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hRB_leaf w hwR)
      have hpar_true : side par = true := by
        have := hbip w par hwp; rw [hRB_side w hwR] at this; cases h : side par <;> simp_all
      have hpar_K : par ∈ K := Finset.mem_compl.mpr (fun h => by have := hRB_side par h; simp_all)
      exact ⟨par, hpar_K, hpar_true, huniq⟩
    let parent : Fin m → Fin m := fun w => if hw : w ∉ K then (hpar_ex w hw).choose else w
    have hpar_in : ∀ w ∉ K, parent w ∈ K := fun w hw => by
      simp only [parent, dif_pos hw]; exact (hpar_ex w hw).choose_spec.1
    have hpar_true : ∀ w ∉ K, side (parent w) = true := fun w hw => by
      simp only [parent, dif_pos hw]; exact (hpar_ex w hw).choose_spec.2.1
    have hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w := fun w hw => by
      simp only [parent, dif_pos hw]; exact (hpar_ex w hw).choose_spec.2.2
    have hk_pos : 0 < k := by omega
    let φ : Fin m → Fin (2 * k) := fun x => if hx : x ∈ K then f ⟨x, hx⟩ else ⟨0, by omega⟩
    refine hfree (Diam5.extend_embedding_leaves T H K parent hpar_in hleaves φ ?_ ?_ ?_)
    · intro x hx y hy hxy
      simp only [φ, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hf_inj hxy)
    · intro x hx y hy hxy
      simp only [φ, dif_pos hx, dif_pos hy]
      exact hf_adj ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · intro w hw
      have hpK := hpar_in w hw
      have hφ_inL : φ (parent w) ∈ L := by
        simp only [φ, dif_pos hpK]
        exact hAL ((hf_side ⟨parent w, hpK⟩).1 (hpar_true w hw))
      have hdeg := hL_deg (φ (parent w)) hφ_inL
      omega
  have hpeel := rectangular_peeling H L Lᶜ (p - 1) (q' - 1) hp_le_k hq'_le_k hno_bicore
  have hhand := normalized_handshake H L hL_card hL_deg
  have hS_card : Lᶜ.card = k := by
    have := Finset.card_compl_add_card L; rw [Fintype.card_fin, hL_card] at this; omega
  rw [hL_card, hS_card] at hpeel
  -- `cutEdges H L Lᶜ + (p - 1) * (q' - 1) ≤ (q' - 1) * k + (p - 1) * k`
  -- y `2 * eL + cutEdges H L Lᶜ = k * k`, con `p + q' + R_B.card = m`.
  have hsum_pq : (q' - 1) + (p - 1) + (k - m + R_B.card + 2) = k := by omega
  have hmul : (q' - 1) * k + (p - 1) * k + k * (k - m + R_B.card + 2) = k * k := by
    calc (q' - 1) * k + (p - 1) * k + k * (k - m + R_B.card + 2)
        = ((q' - 1) + (p - 1) + (k - m + R_B.card + 2)) * k := by ring
      _ = k * k := by rw [hsum_pq]
  omega

end Erdos580.Bipartite
