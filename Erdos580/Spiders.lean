import Erdos580.ErdosGallaiCycles
import Erdos580.InfiniteFamilies

/-!
# Arañas de 3 ramas vía ciclos largos para todo `n` y Erdős #580 completo para `n ≤ 21` (100 % kernel)

Combinando el teorema de **Erdős–Gallai para ciclos (`ErdosGallaiCycles.lean`)**, el lema de
división por cuerda y nuestra infraestructura de normalización exacta + pelado bipartito,
demostramos **100 % en el kernel de Lean (sin SAT, sin `native_decide`, solo los 3 axiomas
estándar `[propext, Classical.choice, Quot.sound]`)**:

1. **Lemas estructurales de arañas sobre ciclos (para todo `n, k, b, d`):**
   - `normalized_L_connected`: todos los vértices de `L` están en la misma componente conexa de `H`.
   - `spider_two_of_proper_cycle`: todo ciclo propio `C` en `H[L]` de longitud `b + d - 1 ≤ c < k`
     fuerza la presencia de la araña `T(2, b, d)` en `H`.
   - `spider_two_of_hamiltonian_cycle`: si `H[L]` es hamiltoniano y `H` evita `T(2, b, d)`, entonces
     `e(L, S) ≤ k * ⌊k / 2⌋`.
   - `spider_three_of_cycle`: si `H[L]` tiene un ciclo de longitud `b + d ≤ c ≤ k` y `H` evita
     `T(3, b, d)`, entonces `e(L, S) ≤ k * max(⌊c / 2⌋, k - c)`.
2. **Nuevos teoremas infinitos de arañas para todo `n`:**
   - `erdos_580_spider_two_sublinear`: Erdős #580 para **todo `n`** y toda araña `T(2, b, d)` con
     `2 * m ≤ n / 2 + 7`.
   - `erdos_580_spider_three_sublinear`: Erdős #580 para **todo `n`** y toda araña `T(3, b, d)` con
     `2 * m ≤ n / 2 + 9`.
3. **Corolario incondicional `erdos_580_le_21` y puente `erdos_580_fc_le_21`:**
   **Erdős Problem #580 completo para todo `n ≤ 21` y todo árbol** (los 200 tipos de árboles hasta
   10 vértices), **sin enumeración, sin SAT y sin `native_decide`**.
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos580.Spiders

/-! ### Parte 1: Descomposición estructural de una araña de 3 ramas `T(a, b, d)` -/

/-- Descomposición de un árbol `T` en `m = a + b + d + 1` vértices como araña de 3 ramas
    `T(a, b, d)` con centro `p₁ 0 = p₂ 0 = p₃ 0`. -/
structure SpiderDecomp {m : ℕ} (T : SimpleGraph (Fin m)) (a b d : ℕ) where
  ha : 1 ≤ a
  hb : 1 ≤ b
  hd : 1 ≤ d
  hm : a + b + d + 1 = m
  p₁ : Fin (a + 1) → Fin m
  p₂ : Fin (b + 1) → Fin m
  p₃ : Fin (d + 1) → Fin m
  hp₁ : Paths.IsSimplePath T a p₁
  hp₂ : Paths.IsSimplePath T b p₂
  hp₃ : Paths.IsSimplePath T d p₃
  hroot₁₂ : p₁ ⟨0, by omega⟩ = p₂ ⟨0, by omega⟩
  hroot₁₃ : p₁ ⟨0, by omega⟩ = p₃ ⟨0, by omega⟩
  hdisj₁₂ : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)), 0 < i.1 → 0 < j.1 → p₁ i ≠ p₂ j
  hdisj₁₃ : ∀ (i : Fin (a + 1)) (j : Fin (d + 1)), 0 < i.1 → 0 < j.1 → p₁ i ≠ p₃ j
  hdisj₂₃ : ∀ (i : Fin (b + 1)) (j : Fin (d + 1)), 0 < i.1 → 0 < j.1 → p₂ i ≠ p₃ j

namespace SpiderDecomp

variable {m a b d : ℕ} {T : SimpleGraph (Fin m)} (D : SpiderDecomp T a b d)

/-- Centro de la araña. -/
def root : Fin m := D.p₁ ⟨0, by omega⟩

lemma hroot₂₃ : D.p₂ ⟨0, by omega⟩ = D.p₃ ⟨0, by omega⟩ := D.hroot₁₂.symm.trans D.hroot₁₃

/-- Las tres ramas cubren todos los vértices de `Fin m`. -/
lemma cover (x : Fin m) :
    (∃ i : Fin (a + 1), D.p₁ i = x) ∨
    (∃ j : Fin (b + 1), 0 < j.1 ∧ D.p₂ j = x) ∨
    (∃ l : Fin (d + 1), 0 < l.1 ∧ D.p₃ l = x) := by
  let S₁ : Finset (Fin m) := Finset.univ.image D.p₁
  let S₂ : Finset (Fin m) := (Finset.univ.filter (fun j : Fin (b + 1) => 0 < j.1)).image D.p₂
  let S₃ : Finset (Fin m) := (Finset.univ.filter (fun l : Fin (d + 1) => 0 < l.1)).image D.p₃
  have hS₁ : S₁.card = a + 1 := by rw [Finset.card_image_of_injective _ D.hp₁.1, Finset.card_fin]
  have hS₂ : S₂.card = b := by
    rw [Finset.card_image_of_injective _ D.hp₂.1]
    have h0 : (⟨0, by omega⟩ : Fin (b + 1)) ∈ (Finset.univ : Finset (Fin (b + 1))) := Finset.mem_univ _
    have heq : Finset.univ.filter (fun j : Fin (b + 1) => 0 < j.1) = Finset.univ.erase ⟨0, by omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h h0 => by rw [h0] at h; dsimp at h; omega, fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))⟩
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]; omega
  have hS₃ : S₃.card = d := by
    rw [Finset.card_image_of_injective _ D.hp₃.1]
    have h0 : (⟨0, by omega⟩ : Fin (d + 1)) ∈ (Finset.univ : Finset (Fin (d + 1))) := Finset.mem_univ _
    have heq : Finset.univ.filter (fun l : Fin (d + 1) => 0 < l.1) = Finset.univ.erase ⟨0, by omega⟩ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h h0 => by rw [h0] at h; dsimp at h; omega, fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))⟩
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]; omega
  have hd₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro y h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
    have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, D.hroot₁₂] at hij
      have := congrArg Fin.val (D.hp₂.1 hij); dsimp at this; omega
    · exact D.hdisj₁₂ i j (by omega) hjpos hij.symm
  have hd₁₃ : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]; intro y h1 h3
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨l, hl, hil⟩ := Finset.mem_image.mp h3
    have hlpos : 0 < l.1 := (Finset.mem_filter.mp hl).2
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, D.hroot₁₃] at hil
      have := congrArg Fin.val (D.hp₃.1 hil); dsimp at this; omega
    · exact D.hdisj₁₃ i l (by omega) hlpos hil.symm
  have hd₂₃ : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro y h2 h3
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨l, hl, hjl⟩ := Finset.mem_image.mp h3
    exact D.hdisj₂₃ j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2 hjl.symm
  have hunion : S₁ ∪ (S₂ ∪ S₃) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd₁₂, hd₁₃⟩),
      Finset.card_union_of_disjoint hd₂₃, hS₁, hS₂, hS₃, Fintype.card_fin]
    have := D.hm; omega
  have hx : x ∈ S₁ ∪ (S₂ ∪ S₃) := hunion ▸ Finset.mem_univ x
  rcases Finset.mem_union.mp hx with h1 | h23
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact Or.inl ⟨i, hi⟩
  · rcases Finset.mem_union.mp h23 with h2 | h3
    · obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp h2
      exact Or.inr (Or.inl ⟨j, (Finset.mem_filter.mp hj).2, hje⟩)
    · obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp h3
      exact Or.inr (Or.inr ⟨l, (Finset.mem_filter.mp hl).2, hle⟩)

private lemma walk_support_cons {V : Type*} {G : SimpleGraph V} {x y : V} (w : G.Walk x y) :
    w.support = x :: w.support.tail := by
  cases w <;> rfl

/-- No hay aristas cruzadas entre vértices estrictamente positivos de dos ramas distintas. -/
lemma no_cross_edge (_D : SpiderDecomp T a b d) (hT : T.IsTree) {r₁ r₂ : ℕ}
    {q₁ : Fin (r₁ + 1) → Fin m} {q₂ : Fin (r₂ + 1) → Fin m}
    (hq₁ : Paths.IsSimplePath T r₁ q₁) (hq₂ : Paths.IsSimplePath T r₂ q₂)
    (hroot : q₁ ⟨0, by omega⟩ = q₂ ⟨0, by omega⟩)
    (hdisj : ∀ (i : Fin (r₁ + 1)) (j : Fin (r₂ + 1)), 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (i : Fin (r₁ + 1)) (j : Fin (r₂ + 1)) (hi : 0 < i.1) (hj : 0 < j.1) :
    ¬ T.Adj (q₁ i) (q₂ j) := by
  intro hadj
  obtain ⟨w₁, hw₁_path, hw₁_len, hw₁_supp⟩ := Paths.simplePath_subwalk hq₁ i.1 0 (by omega)
  obtain ⟨w₂, hw₂_path, hw₂_len, hw₂_supp⟩ := Paths.simplePath_subwalk hq₂ j.1 0 (by omega)
  have hc1 : q₁ ⟨0 + i.1, by omega⟩ = q₁ i := congrArg q₁ (Fin.ext (by dsimp; omega))
  have hc2 : q₂ ⟨0 + j.1, by omega⟩ = q₂ j := congrArg q₂ (Fin.ext (by dsimp; omega))
  let u₁ : T.Walk (q₁ i) (q₂ ⟨0, by omega⟩) := w₁.reverse.copy hc1 hroot
  let u₂ : T.Walk (q₂ ⟨0, by omega⟩) (q₂ j) := w₂.copy rfl hc2
  have hu₁_path : u₁.IsPath := Walk.IsPath.mk'
    (by rw [Walk.support_copy, Walk.support_reverse]; exact List.nodup_reverse.mpr hw₁_path.support_nodup)
  have hu₂_path : u₂.IsPath := Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hw₂_path.support_nodup)
  let u : T.Walk (q₁ i) (q₂ j) := u₁.append u₂
  have hu_path : u.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append]
    have hnd1 : u₁.support.Nodup := hu₁_path.support_nodup
    have hnd2 : u₂.support.tail.Nodup := hu₂_path.support_nodup.tail
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro x hx1 y hy2 hxy; subst hxy
    -- `x ∈ u₁.support` y `x ∈ u₂.support.tail` (luego `x ≠ q₂ 0`).
    have hx_ne_root : x ≠ q₂ ⟨0, by omega⟩ := by
      have hhead : u₂.support = q₂ ⟨0, by omega⟩ :: u₂.support.tail := walk_support_cons u₂
      have hnd_all := hu₂_path.support_nodup
      rw [hhead, List.nodup_cons] at hnd_all
      intro h; exact hnd_all.1 (h ▸ hy2)
    have hx_in1 : x ∈ w₁.support := by
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hx1; exact hx1
    have hx_in2 : x ∈ w₂.support := by
      have := List.mem_of_mem_tail hy2
      rwa [Walk.support_copy] at this
    obtain ⟨t₁, _, _, ht₁⟩ := hw₁_supp x hx_in1
    obtain ⟨t₂, _, _, ht₂⟩ := hw₂_supp x hx_in2
    have ht₁_pos : 0 < t₁.1 := by
      by_contra h0
      have ht0 : t₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ht0, hroot] at ht₁; exact hx_ne_root ht₁
    have ht₂_pos : 0 < t₂.1 := by
      by_contra h0
      have ht0 : t₂ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ht0] at ht₂; exact hx_ne_root ht₂
    exact hdisj t₁ t₂ ht₁_pos ht₂_pos (ht₁.symm.trans ht₂)
  let w1 : T.Walk (q₁ i) (q₂ j) := Walk.cons hadj Walk.nil
  have hw1_path : w1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
  have := hT.isAcyclic.subsingleton_path (q₁ i) (q₂ j)
  have heq : (⟨u, hu_path⟩ : T.Path (q₁ i) (q₂ j)) = ⟨w1, hw1_path⟩ := Subsingleton.elim _ _
  have hlen : u.length = 1 := congrArg (fun z => z.1.length) heq
  have hu_len : u.length = i.1 + j.1 := by
    simp only [u, u₁, u₂, Walk.length_append, Walk.length_copy, Walk.length_reverse, hw₁_len, hw₂_len]
  omega

/-- En un árbol araña `T(a, b, d)`, el único vecino de la hoja `p₁ a` es `p₁ (a - 1)`. -/
lemma leaf₁_unique_adj (hT : T.IsTree) (z : Fin m)
    (hadj : T.Adj (D.p₁ ⟨a, by omega⟩) z) : z = D.p₁ ⟨a - 1, by omega⟩ := by
  rcases D.cover z with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₁ ⟨a, by omega⟩ i hadj with h | h
    · dsimp at h; omega
    · congr 1; exact Fin.ext (by dsimp at h ⊢; omega)
  · exact absurd hadj (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ ⟨a, by omega⟩ j (by dsimp; have := D.ha; omega) hj)
  · exact absurd hadj (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ ⟨a, by omega⟩ l (by dsimp; have := D.ha; omega) hl)

lemma leaf₂_unique_adj (hT : T.IsTree) (z : Fin m)
    (hadj : T.Adj (D.p₂ ⟨b, by omega⟩) z) : z = D.p₂ ⟨b - 1, by omega⟩ := by
  rcases D.cover z with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, D.hroot₁₂] at hadj ⊢
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨b, by omega⟩ ⟨0, by omega⟩ hadj with h | h
      · dsimp at h; omega
      · congr 1; exact Fin.ext (by dsimp at h ⊢; omega)
    · exact absurd hadj.symm (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i ⟨b, by omega⟩ (by omega) (by dsimp; have := D.hb; omega))
  · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨b, by omega⟩ j hadj with h | h
    · dsimp at h; omega
    · congr 1; exact Fin.ext (by dsimp at h ⊢; omega)
  · exact absurd hadj (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ ⟨b, by omega⟩ l (by dsimp; have := D.hb; omega) hl)

lemma leaf₃_unique_adj (hT : T.IsTree) (z : Fin m)
    (hadj : T.Adj (D.p₃ ⟨d, by omega⟩) z) : z = D.p₃ ⟨d - 1, by omega⟩ := by
  rcases D.cover z with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, D.hroot₁₃] at hadj ⊢
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨d, by omega⟩ ⟨0, by omega⟩ hadj with h | h
      · dsimp at h; omega
      · congr 1; exact Fin.ext (by dsimp at h ⊢; omega)
    · exact absurd hadj.symm (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i ⟨d, by omega⟩ (by omega) (by dsimp; have := D.hd; omega))
  · exact absurd hadj.symm (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j ⟨d, by omega⟩ hj (by dsimp; have := D.hd; omega))
  · rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨d, by omega⟩ l hadj with h | h
    · dsimp at h; omega
    · congr 1; exact Fin.ext (by dsimp at h ⊢; omega)

end SpiderDecomp

/-! ### Parte 2: Conectividad de `L` y puente desde un ciclo propio -/

/-- En un host normalizado `(H, L)` en `2 * k` vértices, todos los vértices de `L` pertenecen a la
    misma componente conexa de `H` (pues cada componente de un `v ∈ L` tiene `≥ k + 1` vértices). -/
lemma normalized_L_connected {k : ℕ} (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k) :
    ∀ u ∈ L, ∀ w ∈ L, H.Reachable u w := by
  intro u hu w hw
  by_contra hnot
  let Cu : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => H.Reachable u x)
  let Cw : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => H.Reachable w x)
  have hdisj : Disjoint Cu Cw := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hnot ((Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hx2).2.symm)
  have hCu : k + 1 ≤ Cu.card := by
    have hsub : insert u (H.neighborFinset u) ⊆ Cu := by
      intro x hx; simp only [Finset.mem_insert, mem_neighborFinset] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | hadj
      · exact Reachable.rfl
      · exact hadj.reachable
    have hu_notN : u ∉ H.neighborFinset u := fun h => ((mem_neighborFinset H u u).mp h).ne rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_notN, hL_deg u hu] at this
    exact this
  have hCw : k + 1 ≤ Cw.card := by
    have hsub : insert w (H.neighborFinset w) ⊆ Cw := by
      intro x hx; simp only [Finset.mem_insert, mem_neighborFinset] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | hadj
      · exact Reachable.rfl
      · exact hadj.reachable
    have hw_notN : w ∉ H.neighborFinset w := fun h => ((mem_neighborFinset H w w).mp h).ne rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_notN, hL_deg w hw] at this
    exact this
  have hle : (Cu ∪ Cw).card ≤ 2 * k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Cu ∪ Cw)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Desde todo ciclo propio `C` en `L` (`c < k`) existe una salida de longitud 1 o 2 hacia un
    vértice `y ∈ L \ im(C)`: bien arista directa `C i₀ ~ y`, bien puente `C i₀ ~ s ~ y` (`s ∈ Lᶜ`). -/
lemma exists_exit_from_proper_cycle {k c : ℕ}
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k)
    (hS_indep : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (C : Fin c → Fin (2 * k)) (hC : Cycles.IsSimpleCycle H c C)
    (hC_inL : ∀ i : Fin c, C i ∈ L) (hck : c < k) :
    ∃ (i₀ : Fin c) (y : Fin (2 * k)), y ∈ L ∧ y ∉ Finset.univ.image C ∧
      (H.Adj (C i₀) y ∨ ∃ s ∈ Lᶜ, H.Adj (C i₀) s ∧ H.Adj s y) := by
  let imgC : Finset (Fin (2 * k)) := Finset.univ.image C
  have himg_card : imgC.card = c := by rw [Finset.card_image_of_injective _ hC.2.1, Finset.card_fin]
  have himg_sub : imgC ⊆ L := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hC_inL i
  have hdiff_pos : 0 < (L \ imgC).card := by
    have := Finset.card_sdiff_add_card_eq_card himg_sub; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hdiff_pos
  have hzL : z ∈ L := (Finset.mem_sdiff.mp hz).1
  have hz_notC : z ∉ imgC := (Finset.mem_sdiff.mp hz).2
  have hc_pos : 0 < c := by have := hC.1; omega
  obtain ⟨w⟩ := normalized_L_connected H L hL_deg (C ⟨0, hc_pos⟩) (hC_inL ⟨0, hc_pos⟩) z hzL
  let idxSet : Finset ℕ := (Finset.range (w.length + 1)).filter (fun t => w.getVert t ∈ imgC)
  have h0_mem : 0 ∈ idxSet := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simp [imgC]⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image idxSet id ⟨0, h0_mem⟩
  have ht₀_le : t₀ ≤ w.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1; omega
  have ht₀_in : w.getVert t₀ ∈ imgC := (Finset.mem_filter.mp ht₀_mem).2
  have ht₀_lt : t₀ < w.length := by
    by_contra hge
    have heq : t₀ = w.length := by omega
    rw [heq, Walk.getVert_length] at ht₀_in
    exact hz_notC ht₀_in
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.mem_image.mp ht₀_in
  let v₁ : Fin (2 * k) := w.getVert (t₀ + 1)
  have hv₁_adj : H.Adj (C i₀) v₁ := hi₀_eq ▸ w.adj_getVert_succ ht₀_lt
  have hv₁_notC : v₁ ∉ imgC := by
    intro hmem
    have := ht₀_max (t₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
    simp at this
  by_cases hv₁L : v₁ ∈ L
  · exact ⟨i₀, v₁, hv₁L, hv₁_notC, Or.inl hv₁_adj⟩
  · have hv₁_inS : v₁ ∈ Lᶜ := Finset.mem_compl.mpr hv₁L
    have ht₁_lt : t₀ + 1 < w.length := by
      by_contra hge
      have heq : t₀ + 1 = w.length := by omega
      have : v₁ = z := by dsimp [v₁]; rw [heq, Walk.getVert_length]
      exact hv₁L (this ▸ hzL)
    let v₂ : Fin (2 * k) := w.getVert (t₀ + 2)
    have hv₂_adj : H.Adj v₁ v₂ := w.adj_getVert_succ ht₁_lt
    have hv₂_notC : v₂ ∉ imgC := by
      intro hmem
      have := ht₀_max (t₀ + 2) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
      simp at this
    have hv₂L : v₂ ∈ L := by
      by_contra hnot
      exact hS_indep v₁ hv₁_inS v₂ (Finset.mem_compl.mpr hnot) hv₂_adj
    exact ⟨i₀, v₂, hv₂L, hv₂_notC, Or.inr ⟨v₁, hv₁_inS, hv₁_adj, hv₂_adj⟩⟩

/-! ### Parte 3: Incrustación de arañas `T(2, b, d)` y `T(3, b, d)` sobre un ciclo en `L` -/

/-- Conjunto de los `b + d - 1` vértices reservados en el ciclo `C` alrededor de `i₀`:
    `b - 1` pasos hacia adelante y `d - 1` pasos hacia atrás. -/
def cycleCoreSet {V : Type*} [DecidableEq V] {c : ℕ} (hc : 0 < c) (C : Fin c → V)
    (i₀ : Fin c) (b d : ℕ) : Finset V :=
  ((Finset.range b).image (fun j => C ⟨(i₀.1 + j) % c, Nat.mod_lt _ hc⟩)) ∪
  ((Finset.range d).image (fun l => C ⟨(i₀.1 + c - l % c) % c, Nat.mod_lt _ hc⟩))

/-- Incrustación auxiliar de `T(a, b, d)` (`a = 2` o `a = 3`) usando los `b + d - 1` vértices
    reservados del ciclo `C` más un puente de 2 aristas `C i₀ ~ s ~ y` (`s ∈ Lᶜ`, `y ∈ L` fuera de
    la zona reservada del ciclo). -/
lemma embed_spider_from_cycle_bridge {k m a b d c : ℕ}
    (ha23 : a = 2 ∨ a = 3) (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (hbc : b + d - 1 ≤ c)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T a b d)
    (C : Fin c → Fin (2 * k)) (hC : Cycles.IsSimpleCycle H c C) (hC_inL : ∀ i, C i ∈ L)
    (i₀ : Fin c) (s y : Fin (2 * k))
    (hs_inS : s ∈ Lᶜ) (hy_inL : y ∈ L)
    (hy_free : y ∉ cycleCoreSet (by have := hC.1; omega) C i₀ b d)
    (his : H.Adj (C i₀) s) (hsy : H.Adj s y) :
    T.IsContained H := by
  have hc_pos : 0 < c := by have := hC.1; omega
  -- Definimos los índices cíclicos `fwd j = (i₀ + j) % c` (`j < b`) y `bwd l = (i₀ + c - l) % c` (`1 ≤ l < d`).
  let fwd : ℕ → Fin c := fun j => ⟨(i₀.1 + j) % c, Nat.mod_lt _ hc_pos⟩
  let bwd : ℕ → Fin c := fun l => ⟨(i₀.1 + c - l) % c, Nat.mod_lt _ hc_pos⟩
  have hfwd_adj : ∀ j : ℕ, H.Adj (C (fwd j)) (C (fwd (j + 1))) := fun j => by
    have hstep := hC.2.2 (fwd j)
    convert hstep using 2; ext; dsimp [fwd]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hbwd_adj : ∀ l : ℕ, l + 1 ≤ c → H.Adj (C (bwd l)) (C (bwd (l + 1))) := fun l hl => by
    have hstep := (hC.2.2 (bwd (l + 1))).symm
    convert hstep using 2; ext; dsimp [bwd]
    rw [Nat.mod_add_mod]
    have h1 : i₀.1 + c - (l + 1) + 1 = i₀.1 + c - l := by omega
    rw [h1]
  have hfwd_zero : fwd 0 = i₀ := Fin.ext (by dsimp [fwd]; rw [Nat.mod_eq_of_lt i₀.2])
  have hbwd_zero : bwd 0 = i₀ := Fin.ext (by dsimp [bwd]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
  -- Inyectividad de `fwd` (`0 ≤ j < b`) y `bwd` (`1 ≤ l < d`) entre sí.
  have hfwd_inj : ∀ j₁ j₂ : ℕ, j₁ < b → j₂ < b → fwd j₁ = fwd j₂ → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hv := congrArg Fin.val heq; dsimp [fwd] at hv
    have h1c : j₁ < c := by omega
    have h2c : j₂ < c := by omega
    by_cases ha1 : i₀.1 + j₁ < c <;> by_cases ha2 : i₀.1 + j₂ < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hbwd_inj : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ < d → 1 ≤ l₂ → l₂ < d → bwd l₁ = bwd l₂ → l₁ = l₂ := by
    intro l₁ l₂ h1a h1b h2a h2b heq
    have hv := congrArg Fin.val heq; dsimp [bwd] at hv
    have h1c : l₁ < c := by omega
    have h2c : l₂ < c := by omega
    by_cases ha1 : i₀.1 + c - l₁ < c <;> by_cases ha2 : i₀.1 + c - l₂ < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hfwd_ne_bwd : ∀ j l : ℕ, j < b → 1 ≤ l → l < d → fwd j ≠ bwd l := by
    intro j l hj hl1 hl2 heq
    have hv := congrArg Fin.val heq; dsimp [fwd, bwd] at hv
    by_cases ha1 : i₀.1 + j < c <;> by_cases ha2 : i₀.1 + c - l < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hy_ne_fwd : ∀ j : ℕ, j < b → C (fwd j) ≠ y := fun j hj h => by
    apply hy_free
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, h⟩)
  have hy_ne_bwd : ∀ l : ℕ, 1 ≤ l → l < d → C (bwd l) ≠ y := fun l hl1 hl2 h => by
    apply hy_free
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl2, ?_⟩)
    have hl_mod : l % c = l := Nat.mod_eq_of_lt (by omega)
    simpa [bwd, hl_mod] using h
  have hs_ne_C : ∀ idx : Fin c, C idx ≠ s := fun idx h =>
    Finset.mem_compl.mp hs_inS (h ▸ hC_inL idx)
  have hs_ne_y : s ≠ y := fun h => Finset.mem_compl.mp hs_inS (h ▸ hy_inL)
  -- Definimos `K` (núcleo a incrustar) y la asignación explícita `φ`.
  let leaf₂ : Fin m := D.p₂ ⟨b, by omega⟩
  let leaf₃ : Fin m := D.p₃ ⟨d, by omega⟩
  let leaf₁ : Fin m := D.p₁ ⟨a, by omega⟩
  let K : Finset (Fin m) := if a = 2 then ({leaf₂, leaf₃} : Finset (Fin m))ᶜ
    else ({leaf₁, leaf₂, leaf₃} : Finset (Fin m))ᶜ
  let parent : Fin m → Fin m := fun w =>
    if w = leaf₂ then D.p₂ ⟨b - 1, by omega⟩
    else if w = leaf₃ then D.p₃ ⟨d - 1, by omega⟩
    else D.p₁ ⟨a - 1, by omega⟩
  -- Definimos `φ` por casos sobre las tres ramas usando `D.cover`.
  let φ : Fin m → Fin (2 * k) := fun x =>
    if h1 : ∃ i : Fin (a + 1), D.p₁ i = x then
      if h1.choose.1 = 0 then C i₀ else if h1.choose.1 = 1 then s else y
    else if h2 : ∃ j : Fin (b + 1), 0 < j.1 ∧ D.p₂ j = x then
      C (fwd h2.choose.1)
    else if h3 : ∃ l : Fin (d + 1), 0 < l.1 ∧ D.p₃ l = x then
      C (bwd h3.choose.1)
    else C i₀
  have hφ_p₁ : ∀ i : Fin (a + 1), φ (D.p₁ i) = if i.1 = 0 then C i₀ else if i.1 = 1 then s else y := by
    intro i
    have hex : ∃ i' : Fin (a + 1), D.p₁ i' = D.p₁ i := ⟨i, rfl⟩
    simp only [φ, dif_pos hex]
    have hch : hex.choose = i := D.hp₁.1 hex.choose_spec
    rw [hch]
  have hφ_p₂ : ∀ j : Fin (b + 1), 0 < j.1 → φ (D.p₂ j) = C (fwd j.1) := by
    intro j hj
    have hnot1 : ¬ ∃ i : Fin (a + 1), D.p₁ i = D.p₂ j := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₂] at hi; have := congrArg Fin.val (D.hp₂.1 hi); dsimp at this; omega
      · exact D.hdisj₁₂ i j (by omega) hj hi
    have hex2 : ∃ j' : Fin (b + 1), 0 < j'.1 ∧ D.p₂ j' = D.p₂ j := ⟨j, hj, rfl⟩
    simp only [φ, dif_neg hnot1, dif_pos hex2]
    have hch : hex2.choose = j := D.hp₂.1 hex2.choose_spec.2
    rw [hch]
  have hφ_p₃ : ∀ l : Fin (d + 1), 0 < l.1 → φ (D.p₃ l) = C (bwd l.1) := by
    intro l hl
    have hnot1 : ¬ ∃ i : Fin (a + 1), D.p₁ i = D.p₃ l := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₃] at hi; have := congrArg Fin.val (D.hp₃.1 hi); dsimp at this; omega
      · exact D.hdisj₁₃ i l (by omega) hl hi
    have hnot2 : ¬ ∃ j : Fin (b + 1), 0 < j.1 ∧ D.p₂ j = D.p₃ l := by
      rintro ⟨j, hj, hij⟩; exact D.hdisj₂₃ j l hj hl hij
    have hex3 : ∃ l' : Fin (d + 1), 0 < l'.1 ∧ D.p₃ l' = D.p₃ l := ⟨l, hl, rfl⟩
    simp only [φ, dif_neg hnot1, dif_neg hnot2, dif_pos hex3]
    have hch : hex3.choose = l := D.hp₃.1 hex3.choose_spec.2
    rw [hch]
  have hφ_p₂0 : φ (D.p₂ ⟨0, by omega⟩) = C (fwd 0) := by
    rw [← D.hroot₁₂, hφ_p₁]; simp [hfwd_zero]
  have hφ_p₃0 : φ (D.p₃ ⟨0, by omega⟩) = C (bwd 0) := by
    rw [← D.hroot₁₃, hφ_p₁]; simp [hbwd_zero]
  -- Caracterizamos pertenencia a `K` en cada rama.
  have hK_p₁ : ∀ i : Fin (a + 1), D.p₁ i ∈ K → i.1 ≤ 2 := by
    intro i hi
    rcases ha23 with rfl | rfl
    · omega
    · simp only [K, show ¬ (3 = 2) by omega, ↓reduceIte, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hi
      have hne : i ≠ ⟨3, by omega⟩ := fun h => hi.1 (congrArg D.p₁ h)
      have : i.1 ≠ 3 := fun h => hne (Fin.ext h)
      omega
  have hK_p₂ : ∀ j : Fin (b + 1), D.p₂ j ∈ K → j.1 < b := by
    intro j hj
    have hne : D.p₂ j ≠ leaf₂ := by
      rcases ha23 with rfl | rfl <;> simp only [K, ↓reduceIte, show ¬ (3 = 2) by omega,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      · exact hj.1
      · exact hj.2.1
    have : j.1 ≠ b := fun h => hne (congrArg D.p₂ (Fin.ext h))
    omega
  have hK_p₃ : ∀ l : Fin (d + 1), D.p₃ l ∈ K → l.1 < d := by
    intro l hl
    have hne : D.p₃ l ≠ leaf₃ := by
      rcases ha23 with rfl | rfl <;> simp only [K, ↓reduceIte, show ¬ (3 = 2) by omega,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      · exact hl.2
      · exact hl.2.2
    have : l.1 ≠ d := fun h => hne (congrArg D.p₃ (Fin.ext h))
    omega
  have hpar_in : ∀ w ∉ K, parent w ∈ K := by
    intro w hw
    have hne12 : D.p₁ ⟨a - 1, by omega⟩ ≠ leaf₂ := by
      intro h; exact D.hdisj₁₂ ⟨a - 1, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hne13 : D.p₁ ⟨a - 1, by omega⟩ ≠ leaf₃ := by
      intro h; exact D.hdisj₁₃ ⟨a - 1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hne21 : D.p₂ ⟨b - 1, by omega⟩ ≠ leaf₁ := by
      intro h; exact D.hdisj₁₂ ⟨a, by omega⟩ ⟨b - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hne23 : D.p₂ ⟨b - 1, by omega⟩ ≠ leaf₃ := by
      intro h; exact D.hdisj₂₃ ⟨b - 1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hne31 : D.p₃ ⟨d - 1, by omega⟩ ≠ leaf₁ := by
      intro h; exact D.hdisj₁₃ ⟨a, by omega⟩ ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hne32 : D.p₃ ⟨d - 1, by omega⟩ ≠ leaf₂ := by
      intro h; exact D.hdisj₂₃ ⟨b, by omega⟩ ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hne11 : D.p₁ ⟨a - 1, by omega⟩ ≠ leaf₁ := fun h => by
      have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
    have hne22 : D.p₂ ⟨b - 1, by omega⟩ ≠ leaf₂ := fun h => by
      have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
    have hne33 : D.p₃ ⟨d - 1, by omega⟩ ≠ leaf₃ := fun h => by
      have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    by_cases h2 : w = leaf₂
    · simp only [parent, if_pos h2]
      rcases ha23 with rfl | rfl <;> simp [K, hne22, hne23, hne21]
    · by_cases h3 : w = leaf₃
      · simp only [parent, if_neg h2, if_pos h3]
        rcases ha23 with rfl | rfl <;> simp [K, hne32, hne33, hne31]
      · simp only [parent, if_neg h2, if_neg h3]
        rcases ha23 with rfl | rfl
        · exfalso
          simp only [K, ↓reduceIte, Finset.mem_compl, not_not, Finset.mem_insert,
            Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact h2 rfl
          · exact h3 rfl
        · simp only [K, show ¬ (3 = 2) by omega, ↓reduceIte, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne11, hne12, hne13⟩
  have hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w := by
    intro w hw z hadj
    rcases ha23 with rfl | rfl <;> simp only [K, ↓reduceIte, show ¬ (3 = 2) by omega,
      Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] at hw
    · rcases hw with rfl | rfl
      · simp only [parent, ↓reduceIte]; exact D.leaf₂_unique_adj hT z hadj
      · have hne23 : leaf₃ ≠ leaf₂ := fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
        simp only [parent, if_neg hne23, ↓reduceIte]; exact D.leaf₃_unique_adj hT z hadj
    · rcases hw with rfl | rfl | rfl
      · have hne12 : leaf₁ ≠ leaf₂ := fun h => D.hdisj₁₂ ⟨3, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
        have hne13 : leaf₁ ≠ leaf₃ := fun h => D.hdisj₁₃ ⟨3, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
        simp only [parent, if_neg hne12, if_neg hne13]; exact D.leaf₁_unique_adj hT z hadj
      · simp only [parent, ↓reduceIte]; exact D.leaf₂_unique_adj hT z hadj
      · have hne23 : leaf₃ ≠ leaf₂ := fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
        simp only [parent, if_neg hne23, ↓reduceIte]; exact D.leaf₃_unique_adj hT z hadj
  -- Aplicamos `extend_embedding_leaves` sobre `K`!
  refine Diam5.extend_embedding_leaves T H K parent hpar_in hleaves φ ?_ ?_ ?_
  · -- Inyectividad de `φ` en `K`.
    intro x₁ hx₁ x₂ hx₂ heq
    rcases D.cover x₁ with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover x₂ with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · have hi1 := hK_p₁ i₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₁, hφ_p₁] at heq
      by_cases h10 : i₁.1 = 0 <;> by_cases h20 : i₂.1 = 0
      · congr 1; exact Fin.ext (by omega)
      · simp only [if_pos h10, if_neg h20] at heq
        split_ifs at heq
        · exact absurd heq (hs_ne_C i₀)
        · exact absurd (hfwd_zero ▸ heq) (hy_ne_fwd 0 (by omega))
      · simp only [if_neg h10, if_pos h20] at heq
        split_ifs at heq
        · exact absurd heq.symm (hs_ne_C i₀)
        · exact absurd (hfwd_zero ▸ heq.symm) (hy_ne_fwd 0 (by omega))
      · by_cases h11 : i₁.1 = 1 <;> by_cases h21 : i₂.1 = 1
        · congr 1; exact Fin.ext (by omega)
        · simp only [if_neg h10, if_neg h20, if_pos h11, if_neg h21] at heq; exact absurd heq hs_ne_y
        · simp only [if_neg h10, if_neg h20, if_neg h11, if_pos h21] at heq; exact absurd heq.symm hs_ne_y
        · congr 1; exact Fin.ext (by omega)
    · have hi1 := hK_p₁ i₁ hx₁; have hj2' := hK_p₂ j₂ hx₂
      rw [hφ_p₁, hφ_p₂ j₂ hj₂] at heq
      by_cases h10 : i₁.1 = 0
      · simp only [if_pos h10] at heq
        have := hfwd_inj 0 j₂.1 (by omega) hj2' (hfwd_zero.trans (hC.2.1 heq)); omega
      · simp only [if_neg h10] at heq
        split_ifs at heq
        · exact absurd heq.symm (hs_ne_C _)
        · exact absurd heq.symm (hy_ne_fwd j₂.1 hj2')
    · have hi1 := hK_p₁ i₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₁, hφ_p₃ l₂ hl₂] at heq
      by_cases h10 : i₁.1 = 0
      · simp only [if_pos h10] at heq
        exact absurd (hfwd_zero.trans (hC.2.1 heq)) (hfwd_ne_bwd 0 l₂.1 (by omega) hl₂ hl2')
      · simp only [if_neg h10] at heq
        split_ifs at heq
        · exact absurd heq.symm (hs_ne_C _)
        · exact absurd heq.symm (hy_ne_bwd l₂.1 hl₂ hl2')
    · have hj1' := hK_p₂ j₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₂ j₁ hj₁, hφ_p₁] at heq
      by_cases h20 : i₂.1 = 0
      · simp only [if_pos h20] at heq
        have := hfwd_inj j₁.1 0 hj1' (by omega) ((hC.2.1 heq).trans hfwd_zero.symm); omega
      · simp only [if_neg h20] at heq
        split_ifs at heq
        · exact absurd heq (hs_ne_C _)
        · exact absurd heq (hy_ne_fwd j₁.1 hj1')
    · have hj1' := hK_p₂ j₁ hx₁; have hj2' := hK_p₂ j₂ hx₂
      rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂] at heq
      congr 1; exact Fin.ext (hfwd_inj j₁.1 j₂.1 hj1' hj2' (hC.2.1 heq))
    · have hj1' := hK_p₂ j₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₂ j₁ hj₁, hφ_p₃ l₂ hl₂] at heq
      exact absurd (hC.2.1 heq) (hfwd_ne_bwd j₁.1 l₂.1 hj1' hl₂ hl2')
    · have hl1' := hK_p₃ l₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₁] at heq
      by_cases h20 : i₂.1 = 0
      · simp only [if_pos h20] at heq
        exact absurd (hfwd_zero.trans (hC.2.1 heq.symm)) (hfwd_ne_bwd 0 l₁.1 (by omega) hl₁ hl1')
      · simp only [if_neg h20] at heq
        split_ifs at heq
        · exact absurd heq (hs_ne_C _)
        · exact absurd heq (hy_ne_bwd l₁.1 hl₁ hl1')
    · have hl1' := hK_p₃ l₁ hx₁; have hj2' := hK_p₂ j₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₂ j₂ hj₂] at heq
      exact absurd (hC.2.1 heq.symm) (hfwd_ne_bwd j₂.1 l₁.1 hj2' hl₁ hl1')
    · have hl1' := hK_p₃ l₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂] at heq
      congr 1; exact Fin.ext (hbwd_inj l₁.1 l₂.1 hl₁ hl1' hl₂ hl2' (hC.2.1 heq))
  · -- Preservación de aristas en `K`.
    intro x₁ hx₁ x₂ hx₂ hadj
    rcases D.cover x₁ with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover x₂ with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · have hi1 := hK_p₁ i₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₁, hφ_p₁]
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₁ i₁ i₂ hadj with h | h
      · by_cases h0 : i₁.1 = 0
        · have h21 : i₂.1 = 1 := by omega
          simp [h0, h21, his]
        · have h11 : i₁.1 = 1 := by omega
          have h22 : i₂.1 = 2 := by omega
          simp [h11, h22, hsy]
      · by_cases h0 : i₂.1 = 0
        · have h11 : i₁.1 = 1 := by omega
          simp [h0, h11, his.symm]
        · have h21 : i₂.1 = 1 := by omega
          have h12 : i₁.1 = 2 := by omega
          simp [h21, h12, hsy.symm]
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hadj ⊢
        rw [hφ_p₂0, hφ_p₂ j₂ hj₂]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨0, by omega⟩ j₂ hadj with h | h
        · have hj1 : j₂.1 = 1 := by dsimp at h; omega
          rw [hj1]; exact hfwd_adj 0
        · dsimp at h; omega
      · exact absurd hadj (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₁ j₂ (by omega) hj₂)
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hadj ⊢
        rw [hφ_p₃0, hφ_p₃ l₂ hl₂]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨0, by omega⟩ l₂ hadj with h | h
        · have hl1 : l₂.1 = 1 := by dsimp at h; omega
          rw [hl1]; exact hbwd_adj 0 (by omega)
        · dsimp at h; omega
      · exact absurd hadj (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₁ l₂ (by omega) hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hadj ⊢
        rw [hφ_p₂ j₁ hj₁, hφ_p₂0]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ ⟨0, by omega⟩ hadj with h | h
        · dsimp at h; omega
        · have hj1 : j₁.1 = 1 := by dsimp at h; omega
          rw [hj1]; exact (hfwd_adj 0).symm
      · exact absurd hadj.symm (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₂ j₁ (by omega) hj₁)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂]
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ j₂ hadj with h | h
      · rw [← h]; exact hfwd_adj j₁.1
      · rw [← h]; exact (hfwd_adj j₂.1).symm
    · exact absurd hadj (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₁ l₂ hj₁ hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hadj ⊢
        rw [hφ_p₃ l₁ hl₁, hφ_p₃0]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ ⟨0, by omega⟩ hadj with h | h
        · dsimp at h; omega
        · have hl1 : l₁.1 = 1 := by dsimp at h; omega
          rw [hl1]; exact (hbwd_adj 0 (by omega)).symm
      · exact absurd hadj.symm (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₂ l₁ (by omega) hl₁)
    · exact absurd hadj.symm (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₂ l₁ hj₂ hl₁)
    · have hl1' := hK_p₃ l₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂]
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ l₂ hadj with h | h
      · rw [← h]; exact hbwd_adj l₁.1 (by omega)
      · rw [← h]; exact (hbwd_adj l₂.1 (by omega)).symm
  · -- Todo padre de una hoja fuera de `K` cae en `L` (grado `k ≥ m - 1`).
    intro w hw
    have hpar_inL : φ (parent w) ∈ L := by
      by_cases h2 : w = leaf₂
      · simp only [parent, if_pos h2]
        rw [hφ_p₂ ⟨b - 1, by omega⟩ (by dsimp; omega)]; exact hC_inL _
      · by_cases h3 : w = leaf₃
        · simp only [parent, if_neg h2, if_pos h3]
          rw [hφ_p₃ ⟨d - 1, by omega⟩ (by dsimp; omega)]; exact hC_inL _
        · simp only [parent, if_neg h2, if_neg h3]
          rcases ha23 with rfl | rfl
          · exfalso
            simp only [K, ↓reduceIte, Finset.mem_compl, not_not, Finset.mem_insert,
              Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact h2 rfl
            · exact h3 rfl
          · rw [hφ_p₁ ⟨2, by omega⟩]; simp [hy_inL]
    have := hL_deg (φ (parent w)) hpar_inL; omega

/-- Variante directa (arista `C i₀ ~ y` en `L`) para `T(2, b, d)` sobre un ciclo `C` en `L`. -/
lemma embed_spider_two_from_cycle_edge {k m b d c : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (hbc : b + d - 1 ≤ c)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 2 b d)
    (C : Fin c → Fin (2 * k)) (hC : Cycles.IsSimpleCycle H c C) (hC_inL : ∀ i, C i ∈ L)
    (i₀ : Fin c) (y : Fin (2 * k)) (hy_inL : y ∈ L)
    (hy_free : y ∉ cycleCoreSet (by have := hC.1; omega) C i₀ b d)
    (hiy : H.Adj (C i₀) y) :
    T.IsContained H := by
  have hc_pos : 0 < c := by have := hC.1; omega
  let fwd : ℕ → Fin c := fun j => ⟨(i₀.1 + j) % c, Nat.mod_lt _ hc_pos⟩
  let bwd : ℕ → Fin c := fun l => ⟨(i₀.1 + c - l) % c, Nat.mod_lt _ hc_pos⟩
  have hfwd_adj : ∀ j : ℕ, H.Adj (C (fwd j)) (C (fwd (j + 1))) := fun j => by
    have hstep := hC.2.2 (fwd j)
    convert hstep using 2; ext; dsimp [fwd]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hbwd_adj : ∀ l : ℕ, l + 1 ≤ c → H.Adj (C (bwd l)) (C (bwd (l + 1))) := fun l hl => by
    have hstep := (hC.2.2 (bwd (l + 1))).symm
    convert hstep using 2; ext; dsimp [bwd]
    rw [Nat.mod_add_mod]
    have h1 : i₀.1 + c - (l + 1) + 1 = i₀.1 + c - l := by omega
    rw [h1]
  have hfwd_zero : fwd 0 = i₀ := Fin.ext (by dsimp [fwd]; rw [Nat.mod_eq_of_lt i₀.2])
  have hbwd_zero : bwd 0 = i₀ := Fin.ext (by dsimp [bwd]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
  have hfwd_inj : ∀ j₁ j₂ : ℕ, j₁ < b → j₂ < b → fwd j₁ = fwd j₂ → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hv := congrArg Fin.val heq; dsimp [fwd] at hv
    by_cases ha1 : i₀.1 + j₁ < c <;> by_cases ha2 : i₀.1 + j₂ < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hbwd_inj : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ < d → 1 ≤ l₂ → l₂ < d → bwd l₁ = bwd l₂ → l₁ = l₂ := by
    intro l₁ l₂ h1a h1b h2a h2b heq
    have hv := congrArg Fin.val heq; dsimp [bwd] at hv
    by_cases ha1 : i₀.1 + c - l₁ < c <;> by_cases ha2 : i₀.1 + c - l₂ < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hfwd_ne_bwd : ∀ j l : ℕ, j < b → 1 ≤ l → l < d → fwd j ≠ bwd l := by
    intro j l hj hl1 hl2 heq
    have hv := congrArg Fin.val heq; dsimp [fwd, bwd] at hv
    by_cases ha1 : i₀.1 + j < c <;> by_cases ha2 : i₀.1 + c - l < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hy_ne_fwd : ∀ j : ℕ, j < b → C (fwd j) ≠ y := fun j hj h =>
    hy_free (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, h⟩))
  have hy_ne_bwd : ∀ l : ℕ, 1 ≤ l → l < d → C (bwd l) ≠ y := fun l hl1 hl2 h => by
    apply hy_free
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl2, ?_⟩)
    have hl_mod : l % c = l := Nat.mod_eq_of_lt (by omega)
    simpa [bwd, hl_mod] using h
  let leaf₁ : Fin m := D.p₁ ⟨2, by omega⟩
  let leaf₂ : Fin m := D.p₂ ⟨b, by omega⟩
  let leaf₃ : Fin m := D.p₃ ⟨d, by omega⟩
  let K : Finset (Fin m) := ({leaf₁, leaf₂, leaf₃} : Finset (Fin m))ᶜ
  let parent : Fin m → Fin m := fun w =>
    if w = leaf₂ then D.p₂ ⟨b - 1, by omega⟩
    else if w = leaf₃ then D.p₃ ⟨d - 1, by omega⟩
    else D.p₁ ⟨1, by omega⟩
  let φ : Fin m → Fin (2 * k) := fun x =>
    if h1 : ∃ i : Fin 3, D.p₁ i = x then
      if h1.choose.1 = 0 then C i₀ else y
    else if h2 : ∃ j : Fin (b + 1), 0 < j.1 ∧ D.p₂ j = x then
      C (fwd h2.choose.1)
    else if h3 : ∃ l : Fin (d + 1), 0 < l.1 ∧ D.p₃ l = x then
      C (bwd h3.choose.1)
    else C i₀
  have hφ_p₁ : ∀ i : Fin 3, φ (D.p₁ i) = if i.1 = 0 then C i₀ else y := by
    intro i
    have hex : ∃ i' : Fin 3, D.p₁ i' = D.p₁ i := ⟨i, rfl⟩
    simp only [φ, dif_pos hex]
    rw [D.hp₁.1 hex.choose_spec]
  have hφ_p₂ : ∀ j : Fin (b + 1), 0 < j.1 → φ (D.p₂ j) = C (fwd j.1) := by
    intro j hj
    have hnot1 : ¬ ∃ i : Fin 3, D.p₁ i = D.p₂ j := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₂] at hi; have := congrArg Fin.val (D.hp₂.1 hi); dsimp at this; omega
      · exact D.hdisj₁₂ i j (by omega) hj hi
    have hex2 : ∃ j' : Fin (b + 1), 0 < j'.1 ∧ D.p₂ j' = D.p₂ j := ⟨j, hj, rfl⟩
    simp only [φ, dif_neg hnot1, dif_pos hex2]
    rw [D.hp₂.1 hex2.choose_spec.2]
  have hφ_p₃ : ∀ l : Fin (d + 1), 0 < l.1 → φ (D.p₃ l) = C (bwd l.1) := by
    intro l hl
    have hnot1 : ¬ ∃ i : Fin 3, D.p₁ i = D.p₃ l := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, D.hroot₁₃] at hi; have := congrArg Fin.val (D.hp₃.1 hi); dsimp at this; omega
      · exact D.hdisj₁₃ i l (by omega) hl hi
    have hnot2 : ¬ ∃ j : Fin (b + 1), 0 < j.1 ∧ D.p₂ j = D.p₃ l := by
      rintro ⟨j, hj, hij⟩; exact D.hdisj₂₃ j l hj hl hij
    have hex3 : ∃ l' : Fin (d + 1), 0 < l'.1 ∧ D.p₃ l' = D.p₃ l := ⟨l, hl, rfl⟩
    simp only [φ, dif_neg hnot1, dif_neg hnot2, dif_pos hex3]
    rw [D.hp₃.1 hex3.choose_spec.2]
  have hφ_p₂0 : φ (D.p₂ ⟨0, by omega⟩) = C (fwd 0) := by
    rw [← D.hroot₁₂, hφ_p₁]; simp [hfwd_zero]
  have hφ_p₃0 : φ (D.p₃ ⟨0, by omega⟩) = C (bwd 0) := by
    rw [← D.hroot₁₃, hφ_p₁]; simp [hbwd_zero]
  have hK_p₁ : ∀ i : Fin 3, D.p₁ i ∈ K → i.1 ≤ 1 := by
    intro i hi
    simp only [K, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have : i.1 ≠ 2 := fun h => hi.1 (congrArg D.p₁ (Fin.ext h))
    omega
  have hK_p₂ : ∀ j : Fin (b + 1), D.p₂ j ∈ K → j.1 < b := by
    intro j hj
    simp only [K, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have : j.1 ≠ b := fun h => hj.2.1 (congrArg D.p₂ (Fin.ext h))
    omega
  have hK_p₃ : ∀ l : Fin (d + 1), D.p₃ l ∈ K → l.1 < d := by
    intro l hl
    simp only [K, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have : l.1 ≠ d := fun h => hl.2.2 (congrArg D.p₃ (Fin.ext h))
    omega
  have hpar_in : ∀ w ∉ K, parent w ∈ K := by
    intro w _
    have hne11 : D.p₁ ⟨1, by omega⟩ ≠ leaf₁ := fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
    have hne12 : D.p₁ ⟨1, by omega⟩ ≠ leaf₂ := fun h => D.hdisj₁₂ ⟨1, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hne13 : D.p₁ ⟨1, by omega⟩ ≠ leaf₃ := fun h => D.hdisj₁₃ ⟨1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hne21 : D.p₂ ⟨b - 1, by omega⟩ ≠ leaf₁ := fun h => D.hdisj₁₂ ⟨2, by omega⟩ ⟨b - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hne22 : D.p₂ ⟨b - 1, by omega⟩ ≠ leaf₂ := fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
    have hne23 : D.p₂ ⟨b - 1, by omega⟩ ≠ leaf₃ := fun h => D.hdisj₂₃ ⟨b - 1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hne31 : D.p₃ ⟨d - 1, by omega⟩ ≠ leaf₁ := fun h => D.hdisj₁₃ ⟨2, by omega⟩ ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hne32 : D.p₃ ⟨d - 1, by omega⟩ ≠ leaf₂ := fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
    have hne33 : D.p₃ ⟨d - 1, by omega⟩ ≠ leaf₃ := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
    by_cases h2 : w = leaf₂
    · simp only [parent, if_pos h2]; simp [K, hne21, hne22, hne23]
    · by_cases h3 : w = leaf₃
      · simp only [parent, if_neg h2, if_pos h3, K, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hne31, hne32, hne33⟩
      · simp only [parent, if_neg h2, if_neg h3, K, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hne11, hne12, hne13⟩
  have hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w := by
    intro w hw z hadj
    simp only [K, Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · have hne12 : leaf₁ ≠ leaf₂ := fun h => D.hdisj₁₂ ⟨2, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
      have hne13 : leaf₁ ≠ leaf₃ := fun h => D.hdisj₁₃ ⟨2, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
      simp only [parent, if_neg hne12, if_neg hne13]; exact D.leaf₁_unique_adj hT z hadj
    · simp only [parent, ↓reduceIte]; exact D.leaf₂_unique_adj hT z hadj
    · have hne23 : leaf₃ ≠ leaf₂ := fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
      simp only [parent, if_neg hne23, ↓reduceIte]; exact D.leaf₃_unique_adj hT z hadj
  refine Diam5.extend_embedding_leaves T H K parent hpar_in hleaves φ ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases D.cover x₁ with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover x₂ with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · have hi1 := hK_p₁ i₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₁, hφ_p₁] at heq
      by_cases h10 : i₁.1 = 0 <;> by_cases h20 : i₂.1 = 0
      · congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [if_pos h10, if_neg h20] at heq; exact absurd (hfwd_zero ▸ heq) (hy_ne_fwd 0 (by omega))
      · simp only [if_neg h10, if_pos h20] at heq; exact absurd (hfwd_zero ▸ heq.symm) (hy_ne_fwd 0 (by omega))
      · congr 1; exact Fin.ext (by dsimp; omega)
    · have hi1 := hK_p₁ i₁ hx₁; have hj2' := hK_p₂ j₂ hx₂
      rw [hφ_p₁, hφ_p₂ j₂ hj₂] at heq
      by_cases h10 : i₁.1 = 0
      · simp only [if_pos h10] at heq
        have := hfwd_inj 0 j₂.1 (by omega) hj2' (hfwd_zero.trans (hC.2.1 heq)); omega
      · simp only [if_neg h10] at heq; exact absurd heq.symm (hy_ne_fwd j₂.1 hj2')
    · have hi1 := hK_p₁ i₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₁, hφ_p₃ l₂ hl₂] at heq
      by_cases h10 : i₁.1 = 0
      · simp only [if_pos h10] at heq
        exact absurd (hfwd_zero.trans (hC.2.1 heq)) (hfwd_ne_bwd 0 l₂.1 (by omega) hl₂ hl2')
      · simp only [if_neg h10] at heq; exact absurd heq.symm (hy_ne_bwd l₂.1 hl₂ hl2')
    · have hj1' := hK_p₂ j₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₂ j₁ hj₁, hφ_p₁] at heq
      by_cases h20 : i₂.1 = 0
      · simp only [if_pos h20] at heq
        have := hfwd_inj j₁.1 0 hj1' (by omega) ((hC.2.1 heq).trans hfwd_zero.symm); omega
      · simp only [if_neg h20] at heq; exact absurd heq (hy_ne_fwd j₁.1 hj1')
    · have hj1' := hK_p₂ j₁ hx₁; have hj2' := hK_p₂ j₂ hx₂
      rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂] at heq
      congr 1; exact Fin.ext (hfwd_inj j₁.1 j₂.1 hj1' hj2' (hC.2.1 heq))
    · have hj1' := hK_p₂ j₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₂ j₁ hj₁, hφ_p₃ l₂ hl₂] at heq
      exact absurd (hC.2.1 heq) (hfwd_ne_bwd j₁.1 l₂.1 hj1' hl₂ hl2')
    · have hl1' := hK_p₃ l₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₁] at heq
      by_cases h20 : i₂.1 = 0
      · simp only [if_pos h20] at heq
        exact absurd (hfwd_zero.trans (hC.2.1 heq.symm)) (hfwd_ne_bwd 0 l₁.1 (by omega) hl₁ hl1')
      · simp only [if_neg h20] at heq; exact absurd heq (hy_ne_bwd l₁.1 hl₁ hl1')
    · have hl1' := hK_p₃ l₁ hx₁; have hj2' := hK_p₂ j₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₂ j₂ hj₂] at heq
      exact absurd (hC.2.1 heq.symm) (hfwd_ne_bwd j₂.1 l₁.1 hj2' hl₁ hl1')
    · have hl1' := hK_p₃ l₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂] at heq
      congr 1; exact Fin.ext (hbwd_inj l₁.1 l₂.1 hl₁ hl1' hl₂ hl2' (hC.2.1 heq))
  · intro x₁ hx₁ x₂ hx₂ hadj
    rcases D.cover x₁ with ⟨i₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ | ⟨l₁, hl₁, rfl⟩ <;>
    rcases D.cover x₂ with ⟨i₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · have hi1 := hK_p₁ i₁ hx₁; have hi2 := hK_p₁ i₂ hx₂
      rw [hφ_p₁, hφ_p₁]
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₁ i₁ i₂ hadj with h | h
      · have h0 : i₁.1 = 0 := by omega
        have h1 : i₂.1 = 1 := by omega
        simp [h0, h1, hiy]
      · have h0 : i₂.1 = 0 := by omega
        have h1 : i₁.1 = 1 := by omega
        simp [h0, h1, hiy.symm]
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hadj ⊢
        rw [hφ_p₂0, hφ_p₂ j₂ hj₂]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨0, by omega⟩ j₂ hadj with h | h
        · have hj1 : j₂.1 = 1 := by dsimp at h; omega
          rw [hj1]; exact hfwd_adj 0
        · dsimp at h; omega
      · exact absurd hadj (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₁ j₂ (by omega) hj₂)
    · by_cases hi0 : i₁.1 = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hadj ⊢
        rw [hφ_p₃0, hφ_p₃ l₂ hl₂]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨0, by omega⟩ l₂ hadj with h | h
        · have hl1 : l₂.1 = 1 := by dsimp at h; omega
          rw [hl1]; exact hbwd_adj 0 (by omega)
        · dsimp at h; omega
      · exact absurd hadj (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₁ l₂ (by omega) hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₂] at hadj ⊢
        rw [hφ_p₂ j₁ hj₁, hφ_p₂0]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ ⟨0, by omega⟩ hadj with h | h
        · dsimp at h; omega
        · have hj1 : j₁.1 = 1 := by dsimp at h; omega
          rw [hj1]; exact (hfwd_adj 0).symm
      · exact absurd hadj.symm (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ i₂ j₁ (by omega) hj₁)
    · rw [hφ_p₂ j₁ hj₁, hφ_p₂ j₂ hj₂]
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ j₁ j₂ hadj with h | h
      · rw [← h]; exact hfwd_adj j₁.1
      · rw [← h]; exact (hfwd_adj j₂.1).symm
    · exact absurd hadj (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₁ l₂ hj₁ hl₂)
    · by_cases hi0 : i₂.1 = 0
      · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, D.hroot₁₃] at hadj ⊢
        rw [hφ_p₃ l₁ hl₁, hφ_p₃0]
        rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ ⟨0, by omega⟩ hadj with h | h
        · dsimp at h; omega
        · have hl1 : l₁.1 = 1 := by dsimp at h; omega
          rw [hl1]; exact (hbwd_adj 0 (by omega)).symm
      · exact absurd hadj.symm (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ i₂ l₁ (by omega) hl₁)
    · exact absurd hadj.symm (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ j₂ l₁ hj₂ hl₁)
    · have hl1' := hK_p₃ l₁ hx₁; have hl2' := hK_p₃ l₂ hx₂
      rw [hφ_p₃ l₁ hl₁, hφ_p₃ l₂ hl₂]
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ l₁ l₂ hadj with h | h
      · rw [← h]; exact hbwd_adj l₁.1 (by omega)
      · rw [← h]; exact (hbwd_adj l₂.1 (by omega)).symm
  · intro w _
    have hpar_inL : φ (parent w) ∈ L := by
      by_cases h2 : w = leaf₂
      · simp only [parent, if_pos h2]
        rw [hφ_p₂ ⟨b - 1, by omega⟩ (by dsimp; omega)]; exact hC_inL _
      · by_cases h3 : w = leaf₃
        · simp only [parent, if_neg h2, if_pos h3]
          rw [hφ_p₃ ⟨d - 1, by omega⟩ (by dsimp; omega)]; exact hC_inL _
        · simp only [parent, if_neg h2, if_neg h3]
          rw [hφ_p₁ ⟨1, by omega⟩]; simp [hy_inL]
    have := hL_deg (φ (parent w)) hpar_inL; omega

/-- **Teorema S1 (`spider_two_of_proper_cycle`, para todo `k, b, d`):**
    Si el host normalizado `(H, L)` tiene un ciclo propio `C` en `L` de longitud `b + d - 1 ≤ c < k`,
    entonces `H` contiene la araña `T(2, b, d)`. -/
theorem spider_two_of_proper_cycle {k m b d c : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (hbc : b + d - 1 ≤ c) (hck : c < k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k)
    (hS_indep : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 2 b d)
    (C : Fin c → Fin (2 * k)) (hC : Cycles.IsSimpleCycle H c C) (hC_inL : ∀ i, C i ∈ L) :
    T.IsContained H := by
  obtain ⟨i₀, y, hyL, hy_notC, hexit⟩ :=
    exists_exit_from_proper_cycle H L hL_card hS_indep hL_deg C hC hC_inL hck
  have hy_free : y ∉ cycleCoreSet (by have := hC.1; omega) C i₀ b d := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
      exact hy_notC (hj ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
    · obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h2
      exact hy_notC (hl ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
  rcases hexit with hiy | ⟨s, hsS, his, hsy⟩
  · exact embed_spider_two_from_cycle_edge hb2 hd2 hmk hbc H L hL_deg T hT D C hC hC_inL i₀ y hyL hy_free hiy
  · exact embed_spider_from_cycle_bridge (Or.inl rfl) hb2 hd2 hmk hbc H L hL_deg T hT D C hC hC_inL i₀ s y hsS hyL hy_free his hsy

/-- Lema de desplazamiento libre en un ciclo: si `b + d ≤ c`, entonces `C ((i₀ + b) % c)` está
    fuera de `cycleCoreSet C i₀ b d`. -/
lemma shift_b_not_mem_cycleCoreSet {V : Type*} [DecidableEq V] {c : ℕ} (hc : 0 < c)
    {C : Fin c → V} (hC_inj : Function.Injective C)
    (i₀ : Fin c) {b d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (hbd : b + d ≤ c) :
    C ⟨(i₀.1 + b) % c, Nat.mod_lt _ hc⟩ ∉ cycleCoreSet hc C i₀ b d := by
  intro hmem
  rcases Finset.mem_union.mp hmem with h1 | h2
  · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h1
    have hjlt : j < b := Finset.mem_range.mp hj
    have hv := congrArg Fin.val (hC_inj heq); dsimp at hv
    by_cases ha1 : i₀.1 + j < c <;> by_cases ha2 : i₀.1 + b < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp h2
    have hllt : l < d := Finset.mem_range.mp hl
    have hl_mod : l % c = l := Nat.mod_eq_of_lt (by omega)
    have hv := congrArg Fin.val (hC_inj heq); dsimp at hv
    rw [hl_mod] at hv
    by_cases ha1 : i₀.1 + c - l < c <;> by_cases ha2 : i₀.1 + b < c
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- En `Fin c`, la traslación `i ↦ (i + b) % c` es inyectiva. -/
lemma fin_add_mod_injective {c : ℕ} (hc : 0 < c) (b : ℕ) :
    Function.Injective (fun i : Fin c => (⟨(i.1 + b) % c, Nat.mod_lt _ hc⟩ : Fin c)) := by
  intro x y heq
  have hv := congrArg Fin.val heq; dsimp at hv
  have hbm : (x.1 + b % c) % c = (y.1 + b % c) % c := by
    simpa only [Nat.add_mod_mod] using hv
  set r := b % c
  have hr : r < c := Nat.mod_lt b hc
  by_cases hx : x.1 + r < c <;> by_cases hy : y.1 + r < c
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hbm; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hbm; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy] at hbm; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hbm; exact Fin.ext (by omega)

/-- **Teorema S2 (`spider_two_of_hamiltonian_cycle`, para todo `k, b, d`):**
    Si `H[L]` tiene un ciclo hamiltoniano de longitud `k` y `H` evita `T(2, b, d)` (`m = b + d + 3 ≤ k`),
    entonces `e(L, S) ≤ k * (k / 2)`. -/
theorem spider_two_of_hamiltonian_cycle {k m b d : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 2 b d)
    (hfree : ¬ T.IsContained H)
    (C : Fin k → Fin (2 * k)) (hC : Cycles.IsSimpleCycle H k C) (hC_inL : ∀ i, C i ∈ L) :
    Bipartite.cutEdges H L Lᶜ ≤ k * (k / 2) := by
  have hk_pos : 0 < k := by have := hC.1; omega
  have hbd : b + d ≤ k := by have := D.hm; omega
  have himg_eq : Finset.univ.image C = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hC_inL i
    · rw [Finset.card_image_of_injective _ hC.2.1, Finset.card_fin, hL_card]
  rw [Bipartite.cutEdges_symm]
  unfold Bipartite.cutEdges
  have hScard : Lᶜ.card = k := by
    have := Finset.card_compl_add_card L; rw [Fintype.card_fin, hL_card] at this; omega
  have hbound : ∀ s ∈ Lᶜ, (H.neighborFinset s ∩ L).card ≤ k / 2 := by
    intro s hs
    let As : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => H.Adj s (C i))
    have hAs_eq : (H.neighborFinset s ∩ L).card = As.card := by
      have himg : As.image C = H.neighborFinset s ∩ L := by
        ext x; rw [← himg_eq]
        simp only [Finset.mem_image, As, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨h ▸ hi, ⟨i, h⟩⟩, fun ⟨hx, ⟨i, h⟩⟩ => ⟨i, h.symm ▸ hx, h⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hC.2.1]
    rw [hAs_eq]
    let shift : Fin k → Fin k := fun i => ⟨(i.1 + b) % k, Nat.mod_lt _ hk_pos⟩
    have hdisj : Disjoint As (As.image shift) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2
      have hsi : H.Adj (C i) s := ((Finset.mem_filter.mp hi).2).symm
      have hsj : H.Adj s (C (shift i)) := (Finset.mem_filter.mp hj1).2
      have hfree_y := shift_b_not_mem_cycleCoreSet hk_pos hC.2.1 i (by omega) (by omega) hbd
      exact hfree (embed_spider_from_cycle_bridge (Or.inl rfl) hb2 hd2 hmk (by omega)
        H L hL_deg T hT D C hC hC_inL i s (C (shift i)) hs (hC_inL _) hfree_y hsi hsj)
    have hle := Finset.card_le_univ (As ∪ As.image shift)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fin_add_mod_injective hk_pos b), Fintype.card_fin] at hle
    omega
  calc ∑ s ∈ Lᶜ, (H.neighborFinset s ∩ L).card
      ≤ ∑ _s ∈ Lᶜ, (k / 2) := Finset.sum_le_sum hbound
    _ = k * (k / 2) := by simp [hScard]

/-- **Teorema S3 (`spider_three_of_cycle`, para todo `k, b, d, c`):**
    Si `H[L]` tiene un ciclo `C` de longitud `b + d ≤ c ≤ k` y `H` evita `T(3, b, d)`
    (`m = b + d + 4 ≤ k`), entonces `e(L, S) ≤ k * max (c / 2) (k - c)`. -/
theorem spider_three_of_cycle {k m b d c : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (hbd : b + d ≤ c) (hck : c ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 3 b d)
    (hfree : ¬ T.IsContained H)
    (C : Fin c → Fin (2 * k)) (hC : Cycles.IsSimpleCycle H c C) (hC_inL : ∀ i, C i ∈ L) :
    Bipartite.cutEdges H L Lᶜ ≤ k * max (c / 2) (k - c) := by
  have hc_pos : 0 < c := by have := hC.1; omega
  let imgC : Finset (Fin (2 * k)) := Finset.univ.image C
  have himg_card : imgC.card = c := by rw [Finset.card_image_of_injective _ hC.2.1, Finset.card_fin]
  have himg_sub : imgC ⊆ L := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hC_inL i
  rw [Bipartite.cutEdges_symm]
  unfold Bipartite.cutEdges
  have hScard : Lᶜ.card = k := by
    have := Finset.card_compl_add_card L; rw [Fintype.card_fin, hL_card] at this; omega
  have hbound : ∀ s ∈ Lᶜ, (H.neighborFinset s ∩ L).card ≤ max (c / 2) (k - c) := by
    intro s hs
    by_cases hmeet : ∃ i : Fin c, H.Adj s (C i)
    · -- `s` toca `C`: entonces no puede tener ningún vecino en `L \ imgC`, y `A_s` es disjunto de `A_s + b`.
      obtain ⟨i₀, hi₀⟩ := hmeet
      have hsub_C : H.neighborFinset s ∩ L ⊆ imgC := by
        intro y hy
        by_contra hy_notC
        have hy_adj : H.Adj s y := (mem_neighborFinset H s y).mp (Finset.mem_inter.mp hy).1
        have hy_inL : y ∈ L := (Finset.mem_inter.mp hy).2
        have hy_free : y ∉ cycleCoreSet hc_pos C i₀ b d := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
            exact hy_notC (hj ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
          · obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h2
            exact hy_notC (hl ▸ Finset.mem_image_of_mem C (Finset.mem_univ _))
        exact hfree (embed_spider_from_cycle_bridge (Or.inr rfl) hb2 hd2 hmk (by omega)
          H L hL_deg T hT D C hC hC_inL i₀ s y hs hy_inL hy_free hi₀.symm hy_adj)
      let As : Finset (Fin c) := Finset.univ.filter (fun i : Fin c => H.Adj s (C i))
      have hAs_eq : (H.neighborFinset s ∩ L).card = As.card := by
        have himg : As.image C = H.neighborFinset s ∩ L := by
          ext x
          simp only [Finset.mem_image, As, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, mem_neighborFinset]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨hi, hC_inL i⟩
          · intro hx
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub_C (Finset.mem_inter.mpr ⟨(mem_neighborFinset H s x).mpr hx.1, hx.2⟩))
            exact ⟨i, hi.symm ▸ hx.1, hi⟩
        rw [← himg, Finset.card_image_of_injective _ hC.2.1]
      rw [hAs_eq]
      let shift : Fin c → Fin c := fun i => ⟨(i.1 + b) % c, Nat.mod_lt _ hc_pos⟩
      have hdisj : Disjoint As (As.image shift) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2
        have hsi : H.Adj (C i) s := ((Finset.mem_filter.mp hi).2).symm
        have hsj : H.Adj s (C (shift i)) := (Finset.mem_filter.mp hj1).2
        have hfree_y := shift_b_not_mem_cycleCoreSet hc_pos hC.2.1 i (by omega) (by omega) hbd
        exact hfree (embed_spider_from_cycle_bridge (Or.inr rfl) hb2 hd2 hmk (by omega)
          H L hL_deg T hT D C hC hC_inL i s (C (shift i)) hs (hC_inL _) hfree_y hsi hsj)
      have hle := Finset.card_le_univ (As ∪ As.image shift)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fin_add_mod_injective hc_pos b), Fintype.card_fin] at hle
      exact le_trans (by omega : As.card ≤ c / 2) (le_max_left _ _)
    · -- `s` no toca `C`: todos sus vecinos en `L` están en `L \ imgC` (de tamaño `k - c`).
      push Not at hmeet
      have hsub : H.neighborFinset s ∩ L ⊆ L \ imgC := by
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, ?_⟩
        intro hyC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC
        exact hmeet i ((mem_neighborFinset H s _).mp (Finset.mem_inter.mp hy).1)
      have hle := Finset.card_le_card hsub
      have hdiff := Finset.card_sdiff_add_card_eq_card himg_sub
      exact le_trans (by omega : (H.neighborFinset s ∩ L).card ≤ k - c) (le_max_right _ _)
  calc ∑ s ∈ Lᶜ, (H.neighborFinset s ∩ L).card
      ≤ ∑ _s ∈ Lᶜ, max (c / 2) (k - c) := Finset.sum_le_sum hbound
    _ = k * max (c / 2) (k - c) := by simp [hScard]

/-! ### Parte 4: Nuevos teoremas infinitos de arañas para todo `n` -/

/-- **Teorema maestro de araña `T(2, b, d)` sobre un host normalizado:**
    Si `H[L]` tiene más de `(b + d - 2) * (k - 1) / 2` aristas, `b + d - 1 ≤ (k + 3) / 2` y `k < e(H[L])`,
    entonces `H` contiene `T(2, b, d)` (combinando Erdős–Gallai + división por cuerda + `spider_two_of_proper_cycle`). -/
lemma spider_two_of_dense_L {k m b d : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (hbd_half : b + d - 1 ≤ (k + 3) / 2)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k)
    (hS_indep : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 2 b d)
    (heL_eg : (b + d - 2) * (k - 1) < 2 * (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard)
    (heL_gt_k : k < (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard) :
    T.IsContained H := by
  have hk_ge4 : 4 ≤ k := by have := D.hm; omega
  have hr2 : 2 ≤ b + d - 2 := by omega
  have hcardL : Fintype.card (L : Set (Fin (2 * k))) = k := by simp [hL_card]
  have hex_cyc : ∃ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * k)))),
      b + d - 2 < c ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * k)))) c C := by
    by_contra hno
    push Not at hno
    have hle := Cycles.erdos_gallai_cycles hr2 k (L : Set (Fin (2 * k)))
      (H.induce (L : Set (Fin (2 * k)))) hcardL hno
    omega
  obtain ⟨c, C, hc_gt, hC⟩ := hex_cyc
  have hc_le_k : c ≤ k := by
    have := Fintype.card_le_of_injective C hC.2.1
    rw [Fintype.card_fin, hcardL] at this; exact this
  by_cases hck : c < k
  · exact spider_two_of_proper_cycle hb2 hd2 hmk (by omega) hck H L hL_card hS_indep hL_deg T hT D
      (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
      (fun i => (C i).2)
  · have hceq : c = k := by omega
    subst hceq
    obtain ⟨c', C', hc'_ge, hc'_lt, hC'⟩ :=
      Cycles.proper_cycle_of_hamiltonian_edges hk_ge4 hcardL hC heL_gt_k
    exact spider_two_of_proper_cycle hb2 hd2 hmk (by omega) hc'_lt H L hL_card hS_indep hL_deg T hT D
      (Subtype.val ∘ C') (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC')
      (fun i => (C' i).2)

/-- **Teorema infinito (`erdos_580_spider_two_sublinear`):**
    Para **todo `n`** y toda araña `T(2, b, d)` (`2 ≤ b, 2 ≤ d`) de orden `m = b + d + 3` con
    `2 * m ≤ n / 2 + 7`, `G` contiene `T`. -/
theorem erdos_580_spider_two_sublinear {n m b d : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (hsub : 2 * m ≤ n / 2 + 7)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 2 b d) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  have hm_eq : m = b + d + 3 := by have := D.hm; omega
  have hlow := Bipartite.normalized_eL_lower (by omega) hm_le_k H L hL_card hS_indep hL_deg T hT hnotH
  have hk_pos : 0 < n / 2 := by omega
  have hmul1 : (b + d - 2) * (n / 2 - 1) < (n / 2 - m + 2) * (n / 2) := by
    have h1 : b + d - 2 ≤ n / 2 - m + 2 := by omega
    calc (b + d - 2) * (n / 2 - 1) ≤ (n / 2 - m + 2) * (n / 2 - 1) := Nat.mul_le_mul_right _ h1
      _ < (n / 2 - m + 2) * (n / 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have heL_gt_k : n / 2 < (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
    have : 2 * (n / 2) ≤ (n / 2 - m + 2) * (n / 2) := Nat.mul_le_mul_right (n / 2) (by omega)
    omega
  exact hnotH (spider_two_of_dense_L hb2 hd2 hm_le_k (by omega) H L hL_card hS_indep hL_deg T hT D
    (by omega) heL_gt_k)

/-- **Teorema infinito (`erdos_580_spider_three_sublinear`):**
    Para **todo `n`** y toda araña `T(3, b, d)` (`2 ≤ b, 2 ≤ d`) de orden `m = b + d + 4` con
    `2 * m ≤ n / 2 + 9`, `G` contiene `T`. -/
theorem erdos_580_spider_three_sublinear {n m b d : ℕ}
    (hb2 : 2 ≤ b) (hd2 : 2 ≤ d)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (hsub : 2 * m ≤ n / 2 + 9)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 3 b d) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  have hm_eq : m = b + d + 4 := by have := D.hm; omega
  have hlow := Bipartite.normalized_eL_lower (by omega) hm_le_k H L hL_card hS_indep hL_deg T hT hnotH
  -- Probamos que `H[L]` tiene un ciclo de longitud `c ≥ b + d = m - 4` por Erdős–Gallai (`r = m - 5`).
  have hr2 : 2 ≤ b + d - 1 := by omega
  have heL_eg : (b + d - 1) * (n / 2 - 1) < 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
    have h1 : b + d - 1 ≤ 2 * (n / 2 - m + 2) := by omega
    calc (b + d - 1) * (n / 2 - 1) ≤ (2 * (n / 2 - m + 2)) * (n / 2 - 1) := Nat.mul_le_mul_right _ h1
      _ < (2 * (n / 2 - m + 2)) * (n / 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 2 * ((n / 2 - m + 2) * (n / 2)) := by ring
      _ ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
  have hcardL : Fintype.card (L : Set (Fin (2 * (n / 2)))) = n / 2 := by
    simp only [Finset.mem_coe, Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, hL_card]
  have hex_cyc : ∃ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
      b + d - 1 < c ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C := by
    by_contra hno
    push Not at hno
    have hle := Cycles.erdos_gallai_cycles hr2 (n / 2) (L : Set (Fin (2 * (n / 2))))
      (H.induce (L : Set (Fin (2 * (n / 2))))) hcardL hno
    omega
  obtain ⟨c, C, hc_gt, hC⟩ := hex_cyc
  have hc_le_k : c ≤ n / 2 := by
    have := Fintype.card_le_of_injective C hC.2.1
    rw [Fintype.card_fin, hcardL] at this; exact this
  have hcut := spider_three_of_cycle hb2 hd2 hm_le_k (by omega) hc_le_k H L hL_card hL_deg T hT D hnotH
    (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
    (fun i => (C i).2)
  have hhand := Bipartite.normalized_handshake H L hL_card hL_deg
  -- Por Erdős–Sós en el núcleo `K` de `T(3, b, d)` (`|K| = m - 3`), `2 * e(H[L]) ≤ (m - 5) * (n / 2)`.
  obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  have h3leaves : 3 ≤ Kᶜ.card := by
    let leaf₁ := D.p₁ ⟨3, by omega⟩
    let leaf₂ := D.p₂ ⟨b, by omega⟩
    let leaf₃ := D.p₃ ⟨d, by omega⟩
    have h12 : leaf₁ ≠ leaf₂ := fun h => D.hdisj₁₂ ⟨3, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have h13 : leaf₁ ≠ leaf₃ := fun h => D.hdisj₁₃ ⟨3, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have h23 : leaf₂ ≠ leaf₃ := fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hsub : ({leaf₁, leaf₂, leaf₃} : Finset (Fin m)) ⊆ Kᶜ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_compl.mpr (fun hxK => ?_)
      have hdeg2 : 2 ≤ T.degree x := (Finset.mem_filter.mp hxK).2
      have hdeg1 : T.degree x = 1 := by
        rcases hx with rfl | rfl | rfl
        · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
            ⟨D.p₁ ⟨2, by omega⟩, (D.hp₁.2 ⟨2, by omega⟩).symm, D.leaf₁_unique_adj hT⟩
        · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
            ⟨D.p₂ ⟨b - 1, by omega⟩, (by convert (D.hp₂.2 ⟨b - 1, by omega⟩).symm using 2 <;> (ext; dsimp; try omega)),
             D.leaf₂_unique_adj hT⟩
        · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
            ⟨D.p₃ ⟨d - 1, by omega⟩, (by convert (D.hp₃.2 ⟨d - 1, by omega⟩).symm using 2 <;> (ext; dsimp; try omega)),
             D.leaf₃_unique_adj hT⟩
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hcard
    exact hcard
  have hK_le : K.card ≤ m - 3 := by
    have := Finset.card_compl_add_card K; rw [Fintype.card_fin] at this; omega
  have hK2 : 2 ≤ K.card := by
    have h1 : D.p₁ ⟨1, by omega⟩ ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : D.p₁ ⟨0, by omega⟩ ≠ D.p₁ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
      have hsub : ({D.p₁ ⟨0, by omega⟩, D.p₁ ⟨2, by omega⟩} : Finset (Fin m)) ⊆ T.neighborFinset (D.p₁ ⟨1, by omega⟩) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨0, by omega⟩).symm
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨1, by omega⟩)
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
    have h2 : D.p₁ ⟨2, by omega⟩ ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : D.p₁ ⟨1, by omega⟩ ≠ D.p₁ ⟨3, by omega⟩ := fun h => by
        have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
      have hsub : ({D.p₁ ⟨1, by omega⟩, D.p₁ ⟨3, by omega⟩} : Finset (Fin m)) ⊆ T.neighborFinset (D.p₁ ⟨2, by omega⟩) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨1, by omega⟩).symm
        · exact (mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨2, by omega⟩)
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
    have hne12 : D.p₁ ⟨1, by omega⟩ ≠ D.p₁ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
    have hsub : ({D.p₁ ⟨1, by omega⟩, D.p₁ ⟨2, by omega⟩} : Finset (Fin m)) ⊆ K := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hne12] at this
  have hup := Bipartite.normalized_eL_upper_core hm_le_k H L hL_card hL_deg T hnotH
    K hK2 (hK_tree (Finset.card_pos.mp (by omega))) parent hpar_in hleaves
  have hup' : 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard ≤ (m - 5) * (n / 2) :=
    hup.trans (Nat.mul_le_mul_right (n / 2) (by omega))
  -- Contradicción: `(n/2)^2 ≤ (m - 5) * (n/2) + (n/2) * max (c / 2) (n/2 - c) < (n/2)^2`!
  have hmax_lt : max (c / 2) (n / 2 - c) < n / 2 - (m - 5) := by
    rw [max_lt_iff]; omega
  have hsum_lt : (m - 5) + max (c / 2) (n / 2 - c) < n / 2 := by omega
  have hmul_lt : ((m - 5) + max (c / 2) (n / 2 - c)) * (n / 2) < (n / 2) * (n / 2) :=
    Nat.mul_lt_mul_of_pos_right hsum_lt (by omega)
  have hmul_eq : ((m - 5) + max (c / 2) (n / 2 - c)) * (n / 2) =
      (m - 5) * (n / 2) + (n / 2) * max (c / 2) (n / 2 - c) := by ring
  omega

/-! ### Parte 5: Clasificación de árboles con 3 hojas y `erdos_580_le_21` (100 % kernel) -/

/-- Todo árbol con `4 ≤ m` y exactamente `3` hojas es una araña de 3 ramas `T(a, b, d)` con
    `1 ≤ a ≤ b ≤ d` y `a + b + d + 1 = m`. -/
lemma tree_three_leaves_is_spider {m : ℕ} (hm4 : 4 ≤ m)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (h3 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = 3) :
    ∃ (a b d : ℕ), 1 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ Nonempty (SpiderDecomp T a b d) := by
  have hnt : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hdeg_pos : ∀ v : Fin m, 1 ≤ T.degree v := fun v => by
    obtain ⟨u, hvu⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset T v u).mpr hvu⟩
  set L₁ : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)
  have hL₁_deg : ∀ v ∈ L₁, T.degree v = 1 := fun v hv => by
    have := (Finset.mem_filter.mp hv).2; have := hdeg_pos v; omega
  have hLc_deg : ∀ v ∈ L₁ᶜ, 2 ≤ T.degree v := fun v hv => by
    by_contra hlt; push Not at hlt
    exact Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
  -- `∑ v ∈ L₁ᶜ, (T.degree v - 2) = 1`, luego existe un único centro `c` de grado `3` y el resto de `L₁ᶜ` tiene grado `2`.
  have hsum_excess : ∑ v ∈ L₁ᶜ, (T.degree v - 2) = 1 := by
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hedges : T.edgeFinset.card + 1 = m := by
      have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
    have hsplit : ∑ v : Fin m, T.degree v =
        (∑ v ∈ L₁, T.degree v) + (∑ v ∈ L₁ᶜ, T.degree v) := (Finset.sum_add_sum_compl L₁ _).symm
    have hL₁_sum : ∑ v ∈ L₁, T.degree v = 3 := by
      rw [Finset.sum_congr rfl hL₁_deg]; simp [h3]
    have hLc_card : L₁ᶜ.card = m - 3 := by
      have := Finset.card_compl_add_card L₁; rw [Fintype.card_fin, h3] at this; omega
    have hadd : (∑ v ∈ L₁ᶜ, (T.degree v - 2)) + 2 * L₁ᶜ.card = ∑ v ∈ L₁ᶜ, T.degree v := by
      have h2 : 2 * L₁ᶜ.card = ∑ _v ∈ L₁ᶜ, 2 := by simp [mul_comm]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v hv => by have := hLc_deg v hv; omega)
    omega
  have hex_c : ∃ c ∈ L₁ᶜ, 1 ≤ T.degree c - 2 := by
    by_contra hall; push Not at hall
    have h0 : ∑ v ∈ L₁ᶜ, (T.degree v - 2) = 0 :=
      Finset.sum_eq_zero (fun v hv => by have := hall v hv; omega)
    omega
  obtain ⟨c, hc_in, hc_ge3⟩ := hex_c
  have hc_deg3 : T.degree c = 3 := by
    have hle : T.degree c - 2 ≤ ∑ v ∈ L₁ᶜ, (T.degree v - 2) :=
      Finset.single_le_sum (f := fun v => T.degree v - 2) (fun _ _ => Nat.zero_le _) hc_in
    omega
  have hother_deg2 : ∀ v ∈ L₁ᶜ, v ≠ c → T.degree v = 2 := by
    intro v hv hvc
    have hsplit := Finset.add_sum_erase L₁ᶜ (fun x => T.degree x - 2) hc_in
    have h0 : ∑ x ∈ L₁ᶜ.erase c, (T.degree x - 2) = 0 := by omega
    have hv_zero : T.degree v - 2 = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) v (Finset.mem_erase.mpr ⟨hvc, hv⟩)
    have := hLc_deg v hv; omega
  -- Tomamos las 3 hojas `x₁, x₂, x₃` y los 3 caminos únicos `w₁, w₂, w₃` desde `c`.
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hL₁_eq⟩ := Finset.card_eq_three.mp h3
  have hx₁_deg : T.degree x₁ = 1 := hL₁_deg x₁ (by rw [hL₁_eq]; simp)
  have hx₂_deg : T.degree x₂ = 1 := hL₁_deg x₂ (by rw [hL₁_eq]; simp)
  have hx₃_deg : T.degree x₃ = 1 := hL₁_deg x₃ (by rw [hL₁_eq]; simp)
  obtain ⟨w₁0⟩ := hT.connected c x₁
  obtain ⟨w₂0⟩ := hT.connected c x₂
  obtain ⟨w₃0⟩ := hT.connected c x₃
  let w₁ : T.Walk c x₁ := w₁0.bypass
  let w₂ : T.Walk c x₂ := w₂0.bypass
  let w₃ : T.Walk c x₃ := w₃0.bypass
  have hw₁_path : w₁.IsPath := w₁0.bypass_isPath
  have hw₂_path : w₂.IsPath := w₂0.bypass_isPath
  have hw₃_path : w₃.IsPath := w₃0.bypass_isPath
  have hw₁_pos : 1 ≤ w₁.length := by
    by_contra h0
    have heq : c = x₁ := w₁.eq_of_length_eq_zero (by omega)
    rw [heq] at hc_deg3; omega
  have hw₂_pos : 1 ≤ w₂.length := by
    by_contra h0
    have heq : c = x₂ := w₂.eq_of_length_eq_zero (by omega)
    rw [heq] at hc_deg3; omega
  have hw₃_pos : 1 ≤ w₃.length := by
    by_contra h0
    have heq : c = x₃ := w₃.eq_of_length_eq_zero (by omega)
    rw [heq] at hc_deg3; omega
  -- Helper: dos caminos `wA : c → xA` y `wB : c → xB` hacia hojas distintas no comparten ningún vértice ≠ `c`.
  have hdisj_walks : ∀ {xA xB : Fin m} (hxA : T.degree xA = 1) (hxB : T.degree xB = 1)
      (hAB : xA ≠ xB) (wA : T.Walk c xA) (wB : T.Walk c xB),
      wA.IsPath → wB.IsPath →
      ∀ (i : Fin (wA.length + 1)) (j : Fin (wB.length + 1)),
        0 < i.1 → 0 < j.1 → wA.getVert i.1 ≠ wB.getVert j.1 := by
    intro xA xB hxA hxB hAB wA wB hwA hwB i j hi hj heq
    -- Tomamos el índice máximo `t` con `wA.getVert t = wB.getVert t` (existe pues `wA.takeUntil` = `wB.takeUntil`!).
    set u := wA.getVert i.1 with hu_def
    have hu_inA : u ∈ wA.support := Walk.getVert_mem_support wA i.1
    have hu_inB : u ∈ wB.support := heq ▸ Walk.getVert_mem_support wB j.1
    -- Por unicidad de caminos en un árbol, `wA.takeUntil u = wB.takeUntil u`, luego `i.1 = j.1` y los prefijos coinciden!
    have hprefix : ∀ t : ℕ, t ≤ i.1 → wA.getVert t = wB.getVert t := by
      have := hT.isAcyclic.subsingleton_path c u
      have hpeq : (⟨wA.takeUntil u hu_inA, hwA.takeUntil hu_inA⟩ : T.Path c u) =
          ⟨wB.takeUntil u hu_inB, hwB.takeUntil hu_inB⟩ := Subsingleton.elim _ _
      have hweq : wA.takeUntil u hu_inA = wB.takeUntil u hu_inB := congrArg Subtype.val hpeq
      have hlenA : (wA.takeUntil u hu_inA).length = i.1 := by
        have h1 : wA.getVert (wA.takeUntil u hu_inA).length = wA.getVert i.1 :=
          (Walk.getVert_length_takeUntil hu_inA).trans hu_def
        have h2 : (wA.takeUntil u hu_inA).length ≤ wA.length := wA.length_takeUntil_le_length hu_inA
        rw [Walk.getVert_eq_support_getElem wA h2, Walk.getVert_eq_support_getElem wA (by omega)] at h1
        exact (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h1
      have hlenB : (wB.takeUntil u hu_inB).length = j.1 := by
        have h1 : wB.getVert (wB.takeUntil u hu_inB).length = wB.getVert j.1 :=
          (Walk.getVert_length_takeUntil hu_inB).trans (hu_def.trans heq)
        have h2 : (wB.takeUntil u hu_inB).length ≤ wB.length := wB.length_takeUntil_le_length hu_inB
        rw [Walk.getVert_eq_support_getElem wB h2, Walk.getVert_eq_support_getElem wB (by omega)] at h1
        exact (List.Nodup.getElem_inj_iff hwB.support_nodup).mp h1
      have hij : i.1 = j.1 := by rw [← hlenA, ← hlenB, hweq]
      intro t ht
      have htA : t ≤ (wA.takeUntil u hu_inA).length := by omega
      have htB : t ≤ (wB.takeUntil u hu_inB).length := by omega
      rw [← Walk.getVert_takeUntil hu_inA htA, ← Walk.getVert_takeUntil hu_inB htB, hweq]
    -- Buscamos el máximo índice `t₀` común a `wA` y `wB`: en `v = wA.getVert t₀` (`t₀ ≥ 1`, `v ≠ c`),
    -- `wA` y `wB` se separan (o una termina), dando grado `≥ 3` a `v ≠ c` (o contradicción con `deg(xA) = 1`)!
    let common : Finset ℕ := (Finset.range (min wA.length wB.length + 1)).filter
      (fun t => wA.getVert t = wB.getVert t)
    have hi_common : i.1 ∈ common := by
      have h1 := hprefix i.1 le_rfl
      have hij : i.1 ≤ wB.length := by
        have := hT.isAcyclic.subsingleton_path c u
        have hpeq : (⟨wA.takeUntil u hu_inA, hwA.takeUntil hu_inA⟩ : T.Path c u) =
            ⟨wB.takeUntil u hu_inB, hwB.takeUntil hu_inB⟩ := Subsingleton.elim _ _
        have hlenA : (wA.takeUntil u hu_inA).length = i.1 := by
          have h : wA.getVert (wA.takeUntil u hu_inA).length = wA.getVert i.1 :=
            (Walk.getVert_length_takeUntil hu_inA).trans hu_def
          rw [Walk.getVert_eq_support_getElem wA (wA.length_takeUntil_le_length hu_inA),
            Walk.getVert_eq_support_getElem wA (by omega)] at h
          exact (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h
        have hlenB : (wB.takeUntil u hu_inB).length ≤ wB.length := wB.length_takeUntil_le_length hu_inB
        have : (wA.takeUntil u hu_inA).length = (wB.takeUntil u hu_inB).length :=
          congrArg (fun z => z.1.length) hpeq
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image common id ⟨i.1, hi_common⟩
    have ht₀_ge1 : 1 ≤ t₀ := by have := ht₀_max i.1 hi_common; dsimp at this; omega
    have ht₀_leA : t₀ ≤ wA.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1; omega
    have ht₀_leB : t₀ ≤ wB.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1; omega
    have ht₀_eq : wA.getVert t₀ = wB.getVert t₀ := (Finset.mem_filter.mp ht₀_mem).2
    let v : Fin m := wA.getVert t₀
    have hv_ne_c : v ≠ c := by
      intro h
      have h' : wA.getVert t₀ = wA.getVert 0 := h.trans (Walk.getVert_zero wA).symm
      rw [Walk.getVert_eq_support_getElem wA ht₀_leA, Walk.getVert_eq_support_getElem wA (by omega)] at h'
      have := (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h'; omega
    -- `t₀` no puede ser `wA.length` ni `wB.length` (si no, `xA` o `xB` tendría grado `≥ 2` o `xA = xB`).
    have ht₀_ltA : t₀ < wA.length := by
      by_contra hge
      have hA_eq : t₀ = wA.length := by omega
      have hvxA : v = xA := by dsimp [v]; rw [hA_eq, Walk.getVert_length]
      by_cases hB_eq : t₀ = wB.length
      · exact hAB (by rw [← hvxA]; dsimp [v]; rw [ht₀_eq, hB_eq, Walk.getVert_length])
      · -- `xA = wB.getVert t₀` con `0 < t₀ < wB.length` tiene 2 vecinos en `wB`, contradicción con `deg(xA) = 1`!
        have hn1 : T.Adj xA (wB.getVert (t₀ - 1)) := by
          have h := (wB.adj_getVert_succ (by omega : t₀ - 1 < wB.length)).symm
          have h1 : t₀ - 1 + 1 = t₀ := by omega
          rw [h1, ← ht₀_eq] at h; exact hvxA ▸ h
        have hn2 : T.Adj xA (wB.getVert (t₀ + 1)) := by
          have h := wB.adj_getVert_succ (by omega : t₀ < wB.length)
          rw [← ht₀_eq] at h; exact hvxA ▸ h
        have hne12 : wB.getVert (t₀ - 1) ≠ wB.getVert (t₀ + 1) := by
          intro h
          rw [Walk.getVert_eq_support_getElem wB (by omega), Walk.getVert_eq_support_getElem wB (by omega)] at h
          have := (List.Nodup.getElem_inj_iff hwB.support_nodup).mp h; omega
        have hsub : ({wB.getVert (t₀ - 1), wB.getVert (t₀ + 1)} : Finset (Fin m)) ⊆ T.neighborFinset xA := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (mem_neighborFinset T _ _).mpr hn1
          · exact (mem_neighborFinset T _ _).mpr hn2
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree, hxA] at this; omega
    have ht₀_ltB : t₀ < wB.length := by
      by_contra hge
      have hB_eq : t₀ = wB.length := by omega
      have hvxB : v = xB := by dsimp [v]; rw [ht₀_eq, hB_eq, Walk.getVert_length]
      have hn1 : T.Adj xB (wA.getVert (t₀ - 1)) := by
        have h := (wA.adj_getVert_succ (by omega : t₀ - 1 < wA.length)).symm
        have h1 : t₀ - 1 + 1 = t₀ := by omega
        rw [h1] at h; exact hvxB ▸ h
      have hn2 : T.Adj xB (wA.getVert (t₀ + 1)) := by
        have h := wA.adj_getVert_succ ht₀_ltA; exact hvxB ▸ h
      have hne12 : wA.getVert (t₀ - 1) ≠ wA.getVert (t₀ + 1) := by
        intro h
        rw [Walk.getVert_eq_support_getElem wA (by omega), Walk.getVert_eq_support_getElem wA (by omega)] at h
        have := (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h; omega
      have hsub : ({wA.getVert (t₀ - 1), wA.getVert (t₀ + 1)} : Finset (Fin m)) ⊆ T.neighborFinset xB := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr hn1
        · exact (mem_neighborFinset T _ _).mpr hn2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree, hxB] at this; omega
    -- Ahora `0 < t₀ < min wA.length wB.length`: `v` tiene 3 vecinos distintos `wA (t₀-1)`, `wA (t₀+1)`, `wB (t₀+1)`!
    let n0 := wA.getVert (t₀ - 1)
    let nA := wA.getVert (t₀ + 1)
    let nB := wB.getVert (t₀ + 1)
    have hn0_eq : wA.getVert (t₀ - 1) = wB.getVert (t₀ - 1) := by
      have huA : v ∈ wA.support := Walk.getVert_mem_support wA t₀
      have huB : v ∈ wB.support := by dsimp only [v]; rw [ht₀_eq]; exact Walk.getVert_mem_support wB t₀
      have := hT.isAcyclic.subsingleton_path c v
      have hpeq : (⟨wA.takeUntil v huA, hwA.takeUntil huA⟩ : T.Path c v) =
          ⟨wB.takeUntil v huB, hwB.takeUntil huB⟩ := Subsingleton.elim _ _
      have hweq : wA.takeUntil v huA = wB.takeUntil v huB := congrArg Subtype.val hpeq
      have hlenA : (wA.takeUntil v huA).length = t₀ := by
        have h : wA.getVert (wA.takeUntil v huA).length = wA.getVert t₀ := Walk.getVert_length_takeUntil huA
        rw [Walk.getVert_eq_support_getElem wA (wA.length_takeUntil_le_length huA),
          Walk.getVert_eq_support_getElem wA ht₀_leA] at h
        exact (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h
      have hlenB : (wB.takeUntil v huB).length = t₀ := by rw [← hlenA, hweq]
      rw [← Walk.getVert_takeUntil huA (by omega), ← Walk.getVert_takeUntil huB (by omega), hweq]
    have hne0A : n0 ≠ nA := by
      intro h; dsimp only [n0, nA] at h
      rw [Walk.getVert_eq_support_getElem wA (by omega), Walk.getVert_eq_support_getElem wA (by omega)] at h
      have := (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h; omega
    have hne0B : n0 ≠ nB := by
      intro h; dsimp [n0, nB] at h; rw [hn0_eq] at h
      rw [Walk.getVert_eq_support_getElem wB (by omega), Walk.getVert_eq_support_getElem wB (by omega)] at h
      have := (List.Nodup.getElem_inj_iff hwB.support_nodup).mp h; omega
    have hneAB : nA ≠ nB := fun h => by
      have hmem : t₀ + 1 ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
      have := ht₀_max (t₀ + 1) hmem; simp at this
    have hadj0 : T.Adj v n0 := by
      have h := (wA.adj_getVert_succ (by omega : t₀ - 1 < wA.length)).symm
      have h1 : t₀ - 1 + 1 = t₀ := by omega
      rwa [h1] at h
    have hadjA : T.Adj v nA := wA.adj_getVert_succ ht₀_ltA
    have hadjB : T.Adj v nB := by dsimp only [v, nB]; rw [ht₀_eq]; exact wB.adj_getVert_succ ht₀_ltB
    have hsub : ({n0, nA, nB} : Finset (Fin m)) ⊆ T.neighborFinset v := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (mem_neighborFinset T _ _).mpr hadj0
      · exact (mem_neighborFinset T _ _).mpr hadjA
      · exact (mem_neighborFinset T _ _).mpr hadjB
    have hdeg3 : 3 ≤ T.degree v := by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne0A, hne0B]), Finset.card_pair hneAB,
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      exact hcard
    have hv_inLc : v ∈ L₁ᶜ := Finset.mem_compl.mpr (fun h => by have := hL₁_deg v h; omega)
    have := hother_deg2 v hv_inLc hv_ne_c
    omega
  -- Probamos que `w₁ ∪ w₂ ∪ w₃` cubre `Fin m`, luego `w₁.length + w₂.length + w₃.length + 1 = m`!
  let U : Finset (Fin m) := w₁.support.toFinset ∪ w₂.support.toFinset ∪ w₃.support.toFinset
  have hcover : ∀ z : Fin m, z ∈ U := by
    intro z
    by_contra hz_not
    obtain ⟨u0⟩ := hT.connected c z
    let u : T.Walk c z := u0.bypass
    let idxSet : Finset ℕ := (Finset.range (u.length + 1)).filter (fun t => u.getVert t ∈ U)
    have h0_mem : 0 ∈ idxSet := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [w₁]))⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Finset.exists_max_image idxSet id ⟨0, h0_mem⟩
    have ht₀_le : t₀ ≤ u.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1; omega
    have ht₀_in : u.getVert t₀ ∈ U := (Finset.mem_filter.mp ht₀_mem).2
    have ht₀_lt : t₀ < u.length := by
      by_contra hge
      have heq : t₀ = u.length := by omega
      rw [heq, Walk.getVert_length] at ht₀_in
      exact hz_not ht₀_in
    let v := u.getVert t₀
    let z' := u.getVert (t₀ + 1)
    have hvz' : T.Adj v z' := u.adj_getVert_succ ht₀_lt
    have hz'_not : z' ∉ U := fun hmem => by
      have := ht₀_max (t₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
      simp at this
    by_cases hvc : v = c
    · -- `c` ya tiene 3 vecinos distintos `w₁.getVert 1`, `w₂.getVert 1`, `w₃.getVert 1` en `U`, y `z' ∉ U` daría grado `≥ 4`!
      let a1 := w₁.getVert 1
      let a2 := w₂.getVert 1
      let a3 := w₃.getVert 1
      have ha1U : a1 ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (Walk.getVert_mem_support w₁ 1)))
      have ha2U : a2 ∈ U := Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.getVert_mem_support w₂ 1)))
      have ha3U : a3 ∈ U := Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.getVert_mem_support w₃ 1))
      have hne12 : a1 ≠ a2 := hdisj_walks hx₁_deg hx₂_deg hx12 w₁ w₂ hw₁_path hw₂_path ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hne13 : a1 ≠ a3 := hdisj_walks hx₁_deg hx₃_deg hx13 w₁ w₃ hw₁_path hw₃_path ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hne23 : a2 ≠ a3 := hdisj_walks hx₂_deg hx₃_deg hx23 w₂ w₃ hw₂_path hw₃_path ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hsub : ({z', a1, a2, a3} : Finset (Fin m)) ⊆ T.neighborFinset c := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact (mem_neighborFinset T _ _).mpr (hvc ▸ hvz')
        · exact (mem_neighborFinset T _ _).mpr (by simpa [a1] using w₁.adj_getVert_succ (by omega : 0 < w₁.length))
        · exact (mem_neighborFinset T _ _).mpr (by simpa [a2] using w₂.adj_getVert_succ (by omega : 0 < w₂.length))
        · exact (mem_neighborFinset T _ _).mpr (by simpa [a3] using w₃.adj_getVert_succ (by omega : 0 < w₃.length))
      have hcard := Finset.card_le_card hsub
      have hcard4 : ({z', a1, a2, a3} : Finset (Fin m)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [show z' ≠ a1 from fun h => hz'_not (h ▸ ha1U),
              show z' ≠ a2 from fun h => hz'_not (h ▸ ha2U),
              show z' ≠ a3 from fun h => hz'_not (h ▸ ha3U)]),
          Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      rw [hcard4, SimpleGraph.card_neighborFinset_eq_degree, hc_deg3] at hcard
      omega
    · -- `v ≠ c` está en alguna rama `w_α`: si es la hoja `x_α`, `deg ≥ 2`; si es interior, `deg ≥ 3`!
      have hbranch_contra : ∀ {xA : Fin m} (hxA : T.degree xA = 1) (wA : T.Walk c xA)
          (hwA : wA.IsPath) (hwA_pos : 1 ≤ wA.length)
          (hsubU : ∀ t : ℕ, wA.getVert t ∈ U), v ∈ wA.support → False := by
        intro xA hxA wA hwA hwA_pos hsubU hv_in
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hv_in
        have hj_le : j ≤ wA.length := by have := Walk.length_support wA; omega
        have hv_eq : wA.getVert j = v := by rw [Walk.getVert_eq_support_getElem wA hj_le]; exact hj_eq
        have hj_pos : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, Walk.getVert_zero] at hv_eq; exact hvc hv_eq.symm
        by_cases hje : j = wA.length
        · have hvx : v = xA := by rw [← hv_eq, hje, Walk.getVert_length]
          let prev := wA.getVert (wA.length - 1)
          have hprev_adj : T.Adj xA prev := by
            have h := (wA.adj_getVert_succ (by omega : wA.length - 1 < wA.length)).symm
            have h1 : wA.length - 1 + 1 = wA.length := by omega
            rw [h1, Walk.getVert_length] at h; exact h
          have hne : z' ≠ prev := fun h => hz'_not (h ▸ hsubU (wA.length - 1))
          have hsub : ({z', prev} : Finset (Fin m)) ⊆ T.neighborFinset xA := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact (mem_neighborFinset T _ _).mpr (hvx ▸ hvz')
            · exact (mem_neighborFinset T _ _).mpr hprev_adj
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hxA] at this; omega
        · let n1 := wA.getVert (j - 1)
          let n2 := wA.getVert (j + 1)
          have hn1_adj : T.Adj v n1 := by
            have h := (wA.adj_getVert_succ (by omega : j - 1 < wA.length)).symm
            have h1 : j - 1 + 1 = j := by omega
            rw [h1, hv_eq] at h; exact h
          have hn2_adj : T.Adj v n2 := by rw [← hv_eq]; exact wA.adj_getVert_succ (by omega)
          have hne1 : z' ≠ n1 := fun h => hz'_not (h ▸ hsubU (j - 1))
          have hne2 : z' ≠ n2 := fun h => hz'_not (h ▸ hsubU (j + 1))
          have hne12 : n1 ≠ n2 := by
            intro h; dsimp only [n1, n2] at h
            rw [Walk.getVert_eq_support_getElem wA (by omega), Walk.getVert_eq_support_getElem wA (by omega)] at h
            have := (List.Nodup.getElem_inj_iff hwA.support_nodup).mp h; omega
          have hsub : ({z', n1, n2} : Finset (Fin m)) ⊆ T.neighborFinset v := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact (mem_neighborFinset T _ _).mpr hvz'
            · exact (mem_neighborFinset T _ _).mpr hn1_adj
            · exact (mem_neighborFinset T _ _).mpr hn2_adj
          have hdeg3 : 3 ≤ T.degree v := by
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12,
              SimpleGraph.card_neighborFinset_eq_degree] at hcard
            exact hcard
          have hv_inLc : v ∈ L₁ᶜ := Finset.mem_compl.mpr (fun h => by have := hL₁_deg v h; omega)
          have := hother_deg2 v hv_inLc hvc
          omega
      rcases Finset.mem_union.mp ht₀_in with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hbranch_contra hx₁_deg w₁ hw₁_path hw₁_pos
            (fun t => Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (Walk.getVert_mem_support w₁ t))))
            (List.mem_toFinset.mp h1)
        · exact hbranch_contra hx₂_deg w₂ hw₂_path hw₂_pos
            (fun t => Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.getVert_mem_support w₂ t))))
            (List.mem_toFinset.mp h2)
      · exact hbranch_contra hx₃_deg w₃ hw₃_path hw₃_pos
          (fun t => Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.getVert_mem_support w₃ t)))
          (List.mem_toFinset.mp h3)
  -- Contamos `U.card = m` para deducir `w₁.length + w₂.length + w₃.length + 1 = m`.
  have hsum_len : w₁.length + w₂.length + w₃.length + 1 = m := by
    let B₁ : Finset (Fin m) := w₁.support.toFinset
    let B₂ : Finset (Fin m) := w₂.support.toFinset.erase c
    let B₃ : Finset (Fin m) := w₃.support.toFinset.erase c
    have hU_eq : B₁ ∪ (B₂ ∪ B₃) = Finset.univ := by
      ext z; simp only [Finset.mem_univ, iff_true]
      have hz := hcover z
      rcases Finset.mem_union.mp hz with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.mem_union_left _ h1
        · by_cases hzc : z = c
          · exact Finset.mem_union_left _ (by simp [B₁, hzc])
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzc, h2⟩))
      · by_cases hzc : z = c
        · exact Finset.mem_union_left _ (by simp [B₁, hzc])
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzc, h3⟩))
    have hd12 : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have hzc : z ≠ c := (Finset.mem_erase.mp h2).1
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h1)
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h2).2)
      have hi_le : i ≤ w₁.length := by have := Walk.length_support w₁; omega
      have hj_le : j ≤ w₂.length := by have := Walk.length_support w₂; omega
      have hi_pos : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        have h := Walk.getVert_eq_support_getElem w₁ hi_le
        rw [hie, this, Walk.getVert_zero] at h; exact hzc h.symm
      have hj_pos : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        have h := Walk.getVert_eq_support_getElem w₂ hj_le
        rw [hje, this, Walk.getVert_zero] at h; exact hzc h.symm
      exact hdisj_walks hx₁_deg hx₂_deg hx12 w₁ w₂ hw₁_path hw₂_path ⟨i, by omega⟩ ⟨j, by omega⟩ hi_pos hj_pos
        (by rw [Walk.getVert_eq_support_getElem w₁ hi_le, Walk.getVert_eq_support_getElem w₂ hj_le, hie, hje])
    have hd13 : Disjoint B₁ B₃ := by
      rw [Finset.disjoint_left]; intro z h1 h3
      have hzc : z ≠ c := (Finset.mem_erase.mp h3).1
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h1)
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h3).2)
      have hi_le : i ≤ w₁.length := by have := Walk.length_support w₁; omega
      have hj_le : j ≤ w₃.length := by have := Walk.length_support w₃; omega
      have hi_pos : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        have h := Walk.getVert_eq_support_getElem w₁ hi_le
        rw [hie, this, Walk.getVert_zero] at h; exact hzc h.symm
      have hj_pos : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        have h := Walk.getVert_eq_support_getElem w₃ hj_le
        rw [hje, this, Walk.getVert_zero] at h; exact hzc h.symm
      exact hdisj_walks hx₁_deg hx₃_deg hx13 w₁ w₃ hw₁_path hw₃_path ⟨i, by omega⟩ ⟨j, by omega⟩ hi_pos hj_pos
        (by rw [Walk.getVert_eq_support_getElem w₁ hi_le, Walk.getVert_eq_support_getElem w₃ hj_le, hie, hje])
    have hd23 : Disjoint B₂ B₃ := by
      rw [Finset.disjoint_left]; intro z h2 h3
      have hzc : z ≠ c := (Finset.mem_erase.mp h2).1
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h2).2)
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_erase.mp h3).2)
      have hi_le : i ≤ w₂.length := by have := Walk.length_support w₂; omega
      have hj_le : j ≤ w₃.length := by have := Walk.length_support w₃; omega
      have hi_pos : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        have h := Walk.getVert_eq_support_getElem w₂ hi_le
        rw [hie, this, Walk.getVert_zero] at h; exact hzc h.symm
      have hj_pos : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        have h := Walk.getVert_eq_support_getElem w₃ hj_le
        rw [hje, this, Walk.getVert_zero] at h; exact hzc h.symm
      exact hdisj_walks hx₂_deg hx₃_deg hx23 w₂ w₃ hw₂_path hw₃_path ⟨i, by omega⟩ ⟨j, by omega⟩ hi_pos hj_pos
        (by rw [Walk.getVert_eq_support_getElem w₂ hi_le, Walk.getVert_eq_support_getElem w₃ hj_le, hie, hje])
    have hc1 : B₁.card = w₁.length + 1 := by
      rw [List.toFinset_card_of_nodup hw₁_path.support_nodup, Walk.length_support]
    have hc2 : B₂.card = w₂.length := by
      rw [Finset.card_erase_of_mem (by simp), List.toFinset_card_of_nodup hw₂_path.support_nodup, Walk.length_support]; omega
    have hc3 : B₃.card = w₃.length := by
      rw [Finset.card_erase_of_mem (by simp), List.toFinset_card_of_nodup hw₃_path.support_nodup, Walk.length_support]; omega
    have htot := congrArg Finset.card hU_eq
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23, hc1, hc2, hc3, Finset.card_univ, Fintype.card_fin] at htot
    omega
  -- Helper para empaquetar las 3 ramas en cualquier orden.
  have mk_walk_path : ∀ {xA : Fin m} (wA : T.Walk c xA), wA.IsPath →
      Paths.IsSimplePath T wA.length (fun i => wA.getVert i.1) := by
    intro xA wA hwA
    refine ⟨fun i j hij => ?_, fun i => wA.adj_getVert_succ i.2⟩
    dsimp at hij
    rw [Walk.getVert_eq_support_getElem wA (by omega), Walk.getVert_eq_support_getElem wA (by omega)] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hwA.support_nodup).mp hij)
  have mk_spider : ∀ {xA xB xC : Fin m}
      (hxA : T.degree xA = 1) (hxB : T.degree xB = 1) (hxC : T.degree xC = 1)
      (hAB : xA ≠ xB) (hAC : xA ≠ xC) (hBC : xB ≠ xC)
      (wA : T.Walk c xA) (wB : T.Walk c xB) (wC : T.Walk c xC),
      wA.IsPath → wB.IsPath → wC.IsPath →
      1 ≤ wA.length → 1 ≤ wB.length → 1 ≤ wC.length →
      wA.length + wB.length + wC.length + 1 = m →
      SpiderDecomp T wA.length wB.length wC.length := fun hxA hxB hxC hAB hAC hBC wA wB wC hwA hwB hwC h1 h2 h3 hsum =>
    ⟨h1, h2, h3, hsum, fun i => wA.getVert i.1, fun i => wB.getVert i.1, fun i => wC.getVert i.1,
     mk_walk_path wA hwA, mk_walk_path wB hwB, mk_walk_path wC hwC,
     by simp, by simp,
     hdisj_walks hxA hxB hAB wA wB hwA hwB,
     hdisj_walks hxA hxC hAC wA wC hwA hwC,
     hdisj_walks hxB hxC hBC wB wC hwB hwC⟩
  -- Ordenamos `(w₁.length, w₂.length, w₃.length)` en `a ≤ b ≤ d`.
  by_cases h12 : w₁.length ≤ w₂.length
  · by_cases h23 : w₂.length ≤ w₃.length
    · exact ⟨_, _, _, hw₁_pos, h12, h23, ⟨mk_spider hx₁_deg hx₂_deg hx₃_deg hx12 hx13 hx23 w₁ w₂ w₃ hw₁_path hw₂_path hw₃_path hw₁_pos hw₂_pos hw₃_pos hsum_len⟩⟩
    · by_cases h13 : w₁.length ≤ w₃.length
      · exact ⟨_, _, _, hw₁_pos, h13, by omega, ⟨mk_spider hx₁_deg hx₃_deg hx₂_deg hx13 hx12 hx23.symm w₁ w₃ w₂ hw₁_path hw₃_path hw₂_path hw₁_pos hw₃_pos hw₂_pos (by omega)⟩⟩
      · exact ⟨_, _, _, hw₃_pos, by omega, h12, ⟨mk_spider hx₃_deg hx₁_deg hx₂_deg hx13.symm hx23.symm hx12 w₃ w₁ w₂ hw₃_path hw₁_path hw₂_path hw₃_pos hw₁_pos hw₂_pos (by omega)⟩⟩
  · by_cases h13 : w₁.length ≤ w₃.length
    · exact ⟨_, _, _, hw₂_pos, by omega, h13, ⟨mk_spider hx₂_deg hx₁_deg hx₃_deg hx12.symm hx23 hx13 w₂ w₁ w₃ hw₂_path hw₁_path hw₃_path hw₂_pos hw₁_pos hw₃_pos (by omega)⟩⟩
    · by_cases h23 : w₂.length ≤ w₃.length
      · exact ⟨_, _, _, hw₂_pos, h23, by omega, ⟨mk_spider hx₂_deg hx₃_deg hx₁_deg hx23 hx12.symm hx13.symm w₂ w₃ w₁ hw₂_path hw₃_path hw₁_path hw₂_pos hw₃_pos hw₁_pos (by omega)⟩⟩
      · exact ⟨_, _, _, hw₃_pos, by omega, by omega, ⟨mk_spider hx₃_deg hx₂_deg hx₁_deg hx23.symm hx13.symm hx12.symm w₃ w₂ w₁ hw₃_path hw₂_path hw₁_path hw₃_pos hw₂_pos hw₁_pos (by omega)⟩⟩

/-- Toda araña `T(1, b, d)` es un árbol "camino + 1 estrella" (`p₂` invertido seguido de `p₃`, con
    la única hoja `p₁ 1` colgada del centro). -/
lemma spider_one_is_path_plus_star {m b d : ℕ}
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : SpiderDecomp T 1 b d) :
    ∃ (p : Fin (b + d + 1) → Fin m) (idx : Fin (b + d + 1)),
      Paths.IsSimplePath T (b + d) p ∧
      ∀ w : Fin m, w ∉ Finset.univ.image p → ∀ z : Fin m, T.Adj w z → z = p idx := by
  let p : Fin (b + d + 1) → Fin m := fun i =>
    if h : i.1 ≤ b then D.p₂ ⟨b - i.1, by omega⟩ else D.p₃ ⟨i.1 - b, by omega⟩
  have hp : Paths.IsSimplePath T (b + d) p := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      by_cases hx : x.1 ≤ b <;> by_cases hy : y.1 ≤ b
      · simp only [p, dif_pos hx, dif_pos hy] at hxy
        have := congrArg Fin.val (D.hp₂.1 hxy); dsimp at this; exact Fin.ext (by omega)
      · simp only [p, dif_pos hx, dif_neg hy] at hxy
        by_cases hxb : x.1 = b
        · have : (⟨b - x.1, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, D.hroot₂₃] at hxy
          have := congrArg Fin.val (D.hp₃.1 hxy); dsimp at this; omega
        · exact absurd hxy (D.hdisj₂₃ ⟨b - x.1, by omega⟩ ⟨y.1 - b, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      · simp only [p, dif_neg hx, dif_pos hy] at hxy
        by_cases hyb : y.1 = b
        · have : (⟨b - y.1, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, D.hroot₂₃] at hxy
          have := congrArg Fin.val (D.hp₃.1 hxy); dsimp at this; omega
        · exact absurd hxy.symm (D.hdisj₂₃ ⟨b - y.1, by omega⟩ ⟨x.1 - b, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      · simp only [p, dif_neg hx, dif_neg hy] at hxy
        have := congrArg Fin.val (D.hp₃.1 hxy); dsimp at this; exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.1 < b
      · have h1 : (i.castSucc : Fin (b + d + 1)).1 ≤ b := by simp; omega
        have h2 : (i.succ : Fin (b + d + 1)).1 ≤ b := by simp; omega
        simp only [p, dif_pos h1, dif_pos h2]
        have hstep := (D.hp₂.2 ⟨b - 1 - i.1, by omega⟩).symm
        convert hstep using 2
        · ext; simp; omega
        · ext; simp; omega
      · by_cases hieq : i.1 = b
        · have h1 : (i.castSucc : Fin (b + d + 1)).1 ≤ b := by simp; omega
          have h2 : ¬ (i.succ : Fin (b + d + 1)).1 ≤ b := by simp; omega
          simp only [p, dif_pos h1, dif_neg h2]
          have h0 : (⟨b - (i.castSucc : Fin (b + d + 1)).1, by omega⟩ : Fin (b + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [hieq])
          rw [h0, D.hroot₂₃]
          have hstep := D.hp₃.2 ⟨0, by omega⟩
          convert hstep using 2
          · ext; simp
          · ext; simp [hieq]
        · have h1 : ¬ (i.castSucc : Fin (b + d + 1)).1 ≤ b := by simp; omega
          have h2 : ¬ (i.succ : Fin (b + d + 1)).1 ≤ b := by simp; omega
          simp only [p, dif_neg h1, dif_neg h2]
          have hstep := D.hp₃.2 ⟨i.1 - b, by omega⟩
          convert hstep using 2
          · ext; simp
          · ext; simp; omega
  refine ⟨p, ⟨b, by omega⟩, hp, ?_⟩
  have hp_b : p ⟨b, by omega⟩ = D.p₁ ⟨0, by omega⟩ := by
    simp only [p, le_refl, ↓reduceDIte, Nat.sub_self, D.hroot₁₂]
  intro w hw z hadj
  -- El único vértice fuera de `im(p)` es `D.p₁ 1`!
  have hw_eq : w = D.p₁ ⟨1, by omega⟩ := by
    rcases D.cover w with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
    · by_cases hi0 : i.1 = 0
      · exfalso; apply hw
        refine Finset.mem_image.mpr ⟨⟨b, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [hp_b]; congr 1; exact Fin.ext hi0.symm
      · congr 1; exact Fin.ext (by dsimp; omega)
    · exfalso; apply hw
      refine Finset.mem_image.mpr ⟨⟨b - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [p, show b - j.1 ≤ b by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · exfalso; apply hw
      refine Finset.mem_image.mpr ⟨⟨b + l.1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [p, show ¬ (b + l.1 ≤ b) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  rw [hw_eq] at hadj
  rw [hp_b]
  exact D.leaf₁_unique_adj hT z hadj

private lemma b_not_ne {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all

private lemma b_step_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma b_alt3 {a b c d : Bool} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) : d = !a := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- **Teorema principal (`erdos_580_le_21`, 100 % kernel):**
    **Erdős Problem #580 es verdadera incondicionalmente para todo `n ≤ 21` y todo árbol `T`**,
    verificado únicamente por el kernel de Lean (cero SAT, cero `native_decide`, cero enumeración
    de árboles). -/
theorem erdos_580_le_21 :
    ∀ (n : ℕ), n ≤ 21 →
    ∀ (G : SimpleGraph (Fin n)),
      ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
      ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
      ∀ (T : SimpleGraph (Fin m)),
        T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hm10 : m ≤ 10 := by
    have h1 : 2 * m ≤ n := by
      have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  by_cases hm9 : m ≤ 9
  · -- `m ≤ 9`: o tiene `≤ 2` hojas (camino) o tiene `≤ 6` vértices internos (`erdos_580_at_most_six_internal`)!
    by_cases hm2 : m ≤ 2
    · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT
        ((Finset.card_le_univ _).trans (by simp; omega))
    · set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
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
      · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT (by change K.card ≤ 6; omega)
  · -- `m = 10` (`n ∈ {20, 21}`, luego `k = n / 2 = 10`).
    have hm_eq10 : m = 10 := by omega
    have hk_eq10 : n / 2 = 10 := by
      have h1 : 2 * m ≤ n := by
        have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
        exact_mod_cast this
      omega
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
    · by_cases hr4 : 4 ≤ m - K.card
      · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT (by change K.card ≤ 6; omega)
      · -- Exactamente 3 hojas (`K.card = 7`): `T` es una araña `T(a, b, d)` con `a + b + d = 9`!
        have hr3 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = 3 := by omega
        obtain ⟨a, b, d, ha1, hab, hbd, ⟨D⟩⟩ := tree_three_leaves_is_spider (by omega) T hT hr3
        have hsum9 : a + b + d = 9 := by have := D.hm; omega
        by_cases ha_eq1 : a = 1
        · subst ha_eq1
          obtain ⟨p, idx, hp, hstar⟩ := spider_one_is_path_plus_star T hT D
          exact Paths.erdos_580_path_plus_star G hG hm T hT p hp idx hstar
        · by_cases ha_eq3 : a = 3
          · -- `a = b = d = 3`: las 3 hojas están a distancia 3 del centro, luego TODAS tienen el mismo color!
            have hb3 : b = 3 := by omega
            have hd3 : d = 3 := by omega
            subst ha_eq3; subst hb3; subst hd3
            obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
            -- En `T(3,3,3)`, a lo largo de cada rama de longitud 3 el color alterna 3 veces (`side (p 3) ≠ side (p 0)`).
            have halt3 : ∀ (q : Fin 4 → Fin m), Paths.IsSimplePath T 3 q →
                side0 (q ⟨3, by omega⟩) = !(side0 (q ⟨0, by omega⟩)) := fun q hq =>
              b_alt3 (hbip0 _ _ (hq.2 ⟨0, by omega⟩)) (hbip0 _ _ (hq.2 ⟨1, by omega⟩))
                (hbip0 _ _ (hq.2 ⟨2, by omega⟩))
            -- Elegimos `side` de modo que `side (D.p₁ 0) = true`, luego las 3 hojas tienen `side = false`!
            let side : Fin m → Bool := if side0 (D.p₁ ⟨0, by omega⟩) = true then side0 else fun x => !(side0 x)
            have hbip : ∀ u v, T.Adj u v → side u ≠ side v := by
              intro u v huv; dsimp only [side]
              split_ifs
              · exact hbip0 u v huv
              · exact b_not_ne (hbip0 u v huv)
            have hroot_true : side (D.p₁ ⟨0, by omega⟩) = true := by
              dsimp only [side]; split_ifs with h
              · exact h
              · dsimp only
                cases hx : side0 (D.p₁ ⟨0, by omega⟩)
                · rfl
                · exact absurd hx h
            have hleaves_false : side (D.p₁ ⟨3, by omega⟩) = false ∧
                side (D.p₂ ⟨3, by omega⟩) = false ∧ side (D.p₃ ⟨3, by omega⟩) = false := by
              have h1 := halt3 D.p₁ D.hp₁
              have h2 := halt3 D.p₂ D.hp₂
              have h3 := halt3 D.p₃ D.hp₃
              rw [← D.hroot₁₂] at h2; rw [← D.hroot₁₃] at h3
              dsimp only [side]
              split_ifs with h
              · rw [h1, h2, h3, h]; exact ⟨rfl, rfl, rfl⟩
              · dsimp only
                have h0f : side0 (D.p₁ ⟨0, by omega⟩) = false := by
                  cases hx : side0 (D.p₁ ⟨0, by omega⟩)
                  · rfl
                  · exact absurd hx h
                rw [h1, h2, h3, h0f]; exact ⟨rfl, rfl, rfl⟩
            let R_B : Finset (Fin m) := {D.p₁ ⟨3, by omega⟩, D.p₂ ⟨3, by omega⟩, D.p₃ ⟨3, by omega⟩}
            have h12 : D.p₁ ⟨3, by omega⟩ ≠ D.p₂ ⟨3, by omega⟩ :=
              D.hdisj₁₂ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            have h13 : D.p₁ ⟨3, by omega⟩ ≠ D.p₃ ⟨3, by omega⟩ :=
              D.hdisj₁₃ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            have h23 : D.p₂ ⟨3, by omega⟩ ≠ D.p₃ ⟨3, by omega⟩ :=
              D.hdisj₂₃ ⟨3, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            have hRB_card : R_B.card = 3 := by
              change ({D.p₁ ⟨3, by omega⟩, D.p₂ ⟨3, by omega⟩, D.p₃ ⟨3, by omega⟩} : Finset (Fin m)).card = 3
              rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩),
                Finset.card_pair h23]
            have hRB_side : ∀ w ∈ R_B, side w = false := by
              intro w hw; simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact hleaves_false.1
              · exact hleaves_false.2.1
              · exact hleaves_false.2.2
            have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := by
              intro w hw; simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
                  ⟨D.p₁ ⟨2, by omega⟩, (D.hp₁.2 ⟨2, by omega⟩).symm, D.leaf₁_unique_adj hT⟩
              · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
                  ⟨D.p₂ ⟨2, by omega⟩, (D.hp₂.2 ⟨2, by omega⟩).symm, D.leaf₂_unique_adj hT⟩
              · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
                  ⟨D.p₃ ⟨2, by omega⟩, (D.hp₃.2 ⟨2, by omega⟩).symm, D.leaf₃_unique_adj hT⟩
            -- `p ≥ 2` (`p₁ 0` y `p₁ 2` son `true`), `q' ≥ 2` (`p₁ 1` y `p₂ 1` son `false` y fuera de `R_B`)!
            have hside1 : side (D.p₁ ⟨1, by omega⟩) = false := by
              have h := b_step_not (hbip _ _ (D.hp₁.2 ⟨0, by omega⟩))
              dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h
              rw [hroot_true] at h; exact h
            have hside2 : side (D.p₁ ⟨2, by omega⟩) = true := by
              have h := b_step_not (hbip _ _ (D.hp₁.2 ⟨1, by omega⟩))
              dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h
              rw [hside1] at h; exact h
            have hside21 : side (D.p₂ ⟨1, by omega⟩) = false := by
              have h := b_step_not (hbip _ _ (D.hp₂.2 ⟨0, by omega⟩))
              dsimp only [Fin.castSucc_mk, Fin.succ_mk] at h
              rw [← D.hroot₁₂, hroot_true] at h; exact h
            have hp2 : 2 ≤ (Finset.univ.filter (fun u => side u = true)).card := by
              have hne : D.p₁ ⟨0, by omega⟩ ≠ D.p₁ ⟨2, by omega⟩ := fun h => by
                have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
              have hsub : ({D.p₁ ⟨0, by omega⟩, D.p₁ ⟨2, by omega⟩} : Finset (Fin m)) ⊆
                  Finset.univ.filter (fun u => side u = true) := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_true⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside2⟩
              have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
            have hq'2 : 2 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
              have hne : D.p₁ ⟨1, by omega⟩ ≠ D.p₂ ⟨1, by omega⟩ :=
                D.hdisj₁₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have hnotR1 : D.p₁ ⟨1, by omega⟩ ∉ R_B := by
                simp only [R_B, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega,
                       D.hdisj₁₂ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega),
                       D.hdisj₁₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
              have hnotR2 : D.p₂ ⟨1, by omega⟩ ∉ R_B := by
                simp only [R_B, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => D.hdisj₁₂ ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
                       fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega,
                       D.hdisj₂₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
              have hsub : ({D.p₁ ⟨1, by omega⟩, D.p₂ ⟨1, by omega⟩} : Finset (Fin m)) ⊆
                  (Finset.univ.filter (fun u => side u = false)) \ R_B := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside1⟩, hnotR1⟩
                · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside21⟩, hnotR2⟩
              have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
            obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
            have hK_card : K.card = 7 := by omega
            refine Infinite.erdos_580_bipartite_leaf_bound G hG hm T hT K (by omega)
              (hK_tree (Finset.card_pos.mp (by change 0 < K.card; omega))) parent hpar_in hleaves side hbip R_B hRB_side hRB_leaf
              (by omega) (by omega) ?_
            have hprod : 1 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
                (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) :=
              Nat.mul_pos (by omega) (by omega)
            have h50 : (K.card - 2) * (n / 2) = 50 := by rw [hK_card, hk_eq10]
            have h50b : (n / 2) * (n / 2 - m + R_B.card + 2) = 50 := by rw [hRB_card, hk_eq10, hm_eq10]
            omega
          · -- Último caso: `a = 2`, `b + d = 7` (`(b, d) ∈ {(2, 5), (3, 4)}`).
            -- Pelado bipartito da `2 * e(H[L]) ≥ 46 > 45 = 5 * 9`, y Erdős–Gallai + cuerda + `spider_two_of_proper_cycle` cierran!
            have ha_eq2 : a = 2 := by omega
            subst ha_eq2
            have hb2 : 2 ≤ b := by omega
            have hd2 : 2 ≤ d := by omega
            obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
            obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
            apply hH0_to_G
            by_contra hnot0
            have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
              hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
            -- Elegimos `side` de modo que el lado `false` tenga las 2 hojas de igual paridad (pues `b + d = 7` es impar,
            -- exactamente una de `{b, d}` es par igual que `a = 2`!).
            obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
            have hparity : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
                ∀ i : Fin (r + 1), side0 (q i) = if Even i.1 then side0 (q ⟨0, by omega⟩) else !(side0 (q ⟨0, by omega⟩)) := by
              intro r q hq i
              obtain ⟨t, ht⟩ := i
              induction t with
              | zero => simp
              | succ t ih =>
                have hstep := hbip0 _ _ (hq.2 ⟨t, by omega⟩)
                have hprev := ih (by omega)
                dsimp at hprev hstep ⊢
                by_cases he : Even t
                · have ho : ¬ Even (t + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
                  simp only [he, ho, ↓reduceIte] at hprev ⊢
                  rw [hprev] at hstep; exact b_step_not hstep
                · have he' : Even (t + 1) := by rw [Nat.even_add_one]; exact he
                  simp only [he, he', ↓reduceIte] at hprev ⊢
                  rw [hprev] at hstep; have h := b_step_not hstep; simpa using h
            -- Elegimos `side` con `side (D.p₁ 0) = false`, de modo que los vértices a distancia par del centro son `false`!
            let side : Fin m → Bool := if side0 (D.p₁ ⟨0, by omega⟩) = false then side0 else fun x => !(side0 x)
            have hbip : ∀ u v, T.Adj u v → side u ≠ side v := by
              intro u v huv; dsimp only [side]; split_ifs
              · exact hbip0 u v huv
              · exact b_not_ne (hbip0 u v huv)
            have hside_even : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
                q ⟨0, by omega⟩ = D.p₁ ⟨0, by omega⟩ →
                ∀ i : Fin (r + 1), side (q i) = if Even i.1 then false else true := by
              intro r q hq hq0 i
              have hp := hparity r q hq i
              rw [hq0] at hp
              dsimp only [side]
              by_cases h0 : side0 (D.p₁ ⟨0, by omega⟩) = false <;> by_cases he : Even i.1
              · simp only [if_pos h0, if_pos he]; rw [hp, if_pos he, h0]
              · simp only [if_pos h0, if_neg he]; rw [hp, if_neg he, h0]; rfl
              · simp only [if_neg h0, if_pos he]
                have h0t : side0 (D.p₁ ⟨0, by omega⟩) = true := by
                  cases hx : side0 (D.p₁ ⟨0, by omega⟩)
                  · exact absurd hx h0
                  · rfl
                rw [hp, if_pos he, h0t]; rfl
              · simp only [if_neg h0, if_neg he]
                have h0t : side0 (D.p₁ ⟨0, by omega⟩) = true := by
                  cases hx : side0 (D.p₁ ⟨0, by omega⟩)
                  · exact absurd hx h0
                  · rfl
                rw [hp, if_neg he, h0t]; rfl
            -- Como `b + d = 7` y `2 ≤ b ≤ d`, o bien `(b, d) = (2, 5)` o bien `(b, d) = (3, 4)`:
            -- en ambos casos `p₁ 2` y la hoja par (`p₂ 2` o `p₃ 4`) tienen `side = false`, y `p = 5`, `q' = 3`!
            let leafEven : Fin m := if b = 2 then D.p₂ ⟨b, by omega⟩ else D.p₃ ⟨d, by omega⟩
            let R_B : Finset (Fin m) := {D.p₁ ⟨2, by omega⟩, leafEven}
            have hcases : (b = 2 ∧ d = 5) ∨ (b = 3 ∧ d = 4) := by omega
            have hRB_card : R_B.card = 2 := by
              apply Finset.card_pair
              rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
              · simp only [leafEven, if_pos hb2']
                exact D.hdisj₁₂ ⟨2, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              · simp only [leafEven, if_neg (show ¬ (b = 2) by omega)]
                exact D.hdisj₁₃ ⟨2, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            have hRB_side : ∀ w ∈ R_B, side w = false := by
              intro w hw; simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · rw [hside_even 2 D.p₁ D.hp₁ rfl]; simp [show Even 2 from ⟨1, rfl⟩]
              · rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · simp only [leafEven, if_pos hb2']
                  rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]
                  simp [show Even b from hb2' ▸ ⟨1, rfl⟩]
                · simp only [leafEven, if_neg (show ¬ (b = 2) by omega)]
                  rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]
                  simp [show Even d from hd4 ▸ ⟨2, rfl⟩]
            have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := by
              intro w hw; simp only [R_B, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
                  ⟨D.p₁ ⟨1, by omega⟩, (D.hp₁.2 ⟨1, by omega⟩).symm, D.leaf₁_unique_adj hT⟩
              · rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · exact (fun x (hx : x = D.p₂ ⟨b, by omega⟩) => show T.degree x = 1 by
                    subst hx
                    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
                      ⟨D.p₂ ⟨b - 1, by omega⟩, (by convert (D.hp₂.2 ⟨b - 1, by omega⟩).symm using 2 <;> (ext; dsimp; try omega)),
                       D.leaf₂_unique_adj hT⟩) leafEven (if_pos hb2')
                · exact (fun x (hx : x = D.p₃ ⟨d, by omega⟩) => show T.degree x = 1 by
                    subst hx
                    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
                      ⟨D.p₃ ⟨d - 1, by omega⟩, (by convert (D.hp₃.2 ⟨d - 1, by omega⟩).symm using 2 <;> (ext; dsimp; try omega)),
                       D.leaf₃_unique_adj hT⟩) leafEven (if_neg (show ¬ (b = 2) by omega))
            -- Contamos `p ≥ 4` y `q' ≥ 3` (de hecho `p = 5, q' = 3`, luego `(p - 1) * (q' - 1) ≥ 6`)!
            have hp_ge4 : 4 ≤ (Finset.univ.filter (fun u => side u = true)).card := by
              have hd_ge4 : 4 ≤ d := by omega
              let v1 := D.p₁ ⟨1, by omega⟩
              let v2 := D.p₂ ⟨1, by omega⟩
              let v3 := D.p₃ ⟨1, by omega⟩
              let v4 := D.p₃ ⟨3, by omega⟩
              have h12 : v1 ≠ v2 := D.hdisj₁₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have h13 : v1 ≠ v3 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have h14 : v1 ≠ v4 := D.hdisj₁₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have h23 : v2 ≠ v3 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have h24 : v2 ≠ v4 := D.hdisj₂₃ ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have h34 : v3 ≠ v4 := fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
              have hsub : ({v1, v2, v3, v4} : Finset (Fin m)) ⊆ Finset.univ.filter (fun u => side u = true) := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
                rcases ht with rfl | rfl | rfl | rfl
                · rw [hside_even 2 D.p₁ D.hp₁ rfl]; simp
                · rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]; simp
                · rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp
                · rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show ¬ Even 3 by decide]
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
                Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34] at hcard
              exact hcard
            have hq'_ge3 : 3 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
              let u1 := D.p₁ ⟨0, by omega⟩
              let u2 := D.p₃ ⟨2, by omega⟩
              let u3 := if b = 2 then D.p₃ ⟨4, by omega⟩ else D.p₂ ⟨2, by omega⟩
              have hu12 : u1 ≠ u2 := fun h => by
                dsimp only [u1, u2] at h; rw [D.hroot₁₃] at h
                have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
              have hu13 : u1 ≠ u3 := by
                rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · simp only [u1, u3, if_pos hb2']
                  intro h; rw [D.hroot₁₃] at h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
                · simp only [u1, u3, if_neg (show ¬ (b = 2) by omega)]
                  intro h; rw [D.hroot₁₂] at h; have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
              have hu23 : u2 ≠ u3 := by
                rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · simp only [u2, u3, if_pos hb2']
                  intro h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
                · simp only [u2, u3, if_neg (show ¬ (b = 2) by omega)]
                  exact fun h => D.hdisj₂₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
              have hnotR1 : u1 ∉ R_B := by
                simp only [R_B, Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega, ?_⟩
                rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · simp only [u1, leafEven, if_pos hb2']; intro h; rw [D.hroot₁₂] at h
                  have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
                · simp only [u1, leafEven, if_neg (show ¬ (b = 2) by omega)]; intro h; rw [D.hroot₁₃] at h
                  have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
              have hnotR2 : u2 ∉ R_B := by
                simp only [R_B, Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun h => D.hdisj₁₃ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm, ?_⟩
                rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · simp only [u2, leafEven, if_pos hb2']
                  exact fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
                · simp only [u2, leafEven, if_neg (show ¬ (b = 2) by omega)]
                  intro h; have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
              have hnotR3 : u3 ∉ R_B := by
                simp only [R_B, Finset.mem_insert, Finset.mem_singleton, not_or]
                rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                · simp only [u3, leafEven, if_pos hb2']
                  exact ⟨fun h => D.hdisj₁₃ ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
                         fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm⟩
                · simp only [u3, leafEven, if_neg (show ¬ (b = 2) by omega)]
                  exact ⟨fun h => D.hdisj₁₂ ⟨2, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
                         D.hdisj₂₃ ⟨2, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
              have hsub : ({u1, u2, u3} : Finset (Fin m)) ⊆ (Finset.univ.filter (fun u => side u = false)) \ R_B := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnotR1⟩
                  rw [hside_even 2 D.p₁ D.hp₁ rfl]; simp
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnotR2⟩
                  rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 2 from ⟨1, rfl⟩]
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnotR3⟩
                  rcases hcases with ⟨hb2', hd5⟩ | ⟨hb3, hd4⟩
                  · simp only [u3, if_pos hb2']; rw [hside_even d D.p₃ D.hp₃ D.hroot₁₃.symm]; simp [show Even 4 from ⟨2, rfl⟩]
                  · simp only [u3, if_neg (show ¬ (b = 2) by omega)]; rw [hside_even b D.p₂ D.hp₂ D.hroot₁₂.symm]; simp [show Even 2 from ⟨1, rfl⟩]
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23] at hcard
              exact hcard
            have hpeel := Bipartite.normalized_bipartite_peeling_lower hm_le_k H L hL_card hL_deg
              T hT hnotH side hbip R_B hRB_side hRB_leaf (by omega) (by omega)
            dsimp only at hpeel
            have hprod6 : 6 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
                (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) := by
              have := Nat.mul_le_mul (by omega : 3 ≤ (Finset.univ.filter (fun u => side u = true)).card - 1)
                (by omega : 2 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)
              omega
            have h40 : (n / 2) * (n / 2 - m + R_B.card + 2) = 40 := by rw [hRB_card, hk_eq10, hm_eq10]
            have h45 : (b + d - 2) * (n / 2 - 1) = 45 := by rw [hk_eq10]; omega
            have heL_ge46 : 46 ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
            exact hnotH (spider_two_of_dense_L hb2 hd2 hm_le_k (by omega) H L hL_card hS_indep hL_deg T hT D
              (by omega) (by omega))

/-- **Puente directo con `FormalConjectures/ErdosProblems/580.lean` (PR #7133):**
    Erdős #580 incondicional para todo `n ≤ 21` (100 % kernel, solo los 3 axiomas estándar). -/
theorem erdos_580_fc_le_21 :
    ∀ (n : ℕ), n ≤ 21 → ∀ (G : SimpleGraph (Fin n)),
      n ≤ 2 * (Finset.univ.filter (fun v => n ≤ 2 * G.degree v)).card →
      ∀ m : ℕ, 2 * m ≤ n → ∀ T : SimpleGraph (Fin m), T.IsTree → T.IsContained G := by
  intro n hn G hG m hm T hT
  have hmq : (m : ℚ) ≤ (n : ℚ) / 2 := by
    have : ((2 * m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm
    push_cast at this; linarith
  exact erdos_580_le_21 n hn G (Infinite.fc_hyp_to_numHighDegree G hG) m hmq T hT

end Erdos580.Spiders
