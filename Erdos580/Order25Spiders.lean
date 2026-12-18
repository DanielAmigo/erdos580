import Erdos580.Order25Trees
import Erdos580.Order23

/-!
# `k = 12` (`n ∈ {24, 25}`): All `m ≤ 11`, All 16 `f = 8` Caterpillars, and All 5 `f = 9` Spiders

Using `Order25Structure.lean`, `Order25Trees.lean`, `Spiders.lean`, and `InfiniteFamilies.lean`,
we prove (100% pure-kernel, 0 `sorry`, 0 `native_decide`):

1. **`embed_T_of_core_in_L`**: any embedding of the internal core `T[K]` into `H[L]` extends
   greedily to `T.IsContained H`.
2. **`erdos_580_k12_le_11`**: Erdős #580 for `n / 2 = 12` and ALL trees of order `m ≤ 11`.
3. **`erdos_580_m12_caterpillars`**: all 16 caterpillars with `m = 12, f = 8` (`T[K] = P_8`),
   closed directly by `path_8_of_12_32`.
4. **`erdos_580_m12_f9_spiders`**: all 5 spiders with `m = 12, f = 9`
   (`T(2,2,7)`, `T(2,3,6)`, `T(2,4,5)`, `T(3,3,5)`, `T(3,4,4)`), closed via `Spiders.lean`,
   `non_diagonal_cycle_of_even_edges`, chord-length analysis on `C_{10}/C_{11}`, and
   `twelve_vertex_no_C8_refined`.
-/

open SimpleGraph
open scoped Classical BigOperators

namespace Erdos580.Order25Spiders

open Erdos580.Kopylov
open Erdos580.KopylovGeneral
open Erdos580.Order25Structure
open Erdos580.Order25Trees

/-! ### Part 1: Core-to-Tree extension bridge -/

/-- If the internal core `T[K]` (where every vertex outside `K` is a leaf with parent in `K`)
    embeds into `H[L]` in a normalized host `(H, L)`, then `T` embeds into `H`. -/
lemma embed_T_of_core_in_L {k m : ℕ} (hmk : m ≤ k) (hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (K : Finset (Fin m))
    (parent : Fin m → Fin m) (hpar_in : ∀ w ∉ K, parent w ∈ K)
    (hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w)
    (hcore : (T.induce (K : Set (Fin m))).IsContained (H.induce (L : Set (Fin (2 * k))))) :
    T.IsContained H := by
  obtain ⟨f⟩ := hcore
  let φ : Fin m → Fin (2 * k) := fun x =>
    if hx : x ∈ K then (f ⟨x, hx⟩).1 else ⟨0, by omega⟩
  refine Diam5.extend_embedding_leaves T H K parent hpar_in hleaves φ ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [φ, dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (f.injective (Subtype.ext hxy))
  · intro x hx y hy hxy
    simp only [φ, dif_pos hx, dif_pos hy]
    exact f.toHom.map_adj (show (T.induce (K : Set (Fin m))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  · intro w hw
    have hpK : parent w ∈ K := hpar_in w hw
    have hφ_inL : φ (parent w) ∈ L := by simp only [φ, dif_pos hpK]; exact (f ⟨parent w, hpK⟩).2
    have hdeg := hL_deg (φ (parent w)) hφ_inL
    omega

/-- Only the three parents of the final leaves need high degree. -/
lemma embed_spider_of_parents_in_L {k m a b d : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (_hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (q₁ : Fin a → Fin (2 * k)) (q₂ : Fin b → Fin (2 * k)) (q₃ : Fin d → Fin (2 * k))
    (hq₁_in : q₁ ⟨a-1,by omega⟩ ∈ L) (hq₂_in : q₂ ⟨b-1,by omega⟩ ∈ L)
    (hq₃_in : q₃ ⟨d-1,by omega⟩ ∈ L)
    (hq₁_inj : Function.Injective q₁) (hq₂_inj : Function.Injective q₂) (hq₃_inj : Function.Injective q₃)
    (hroot₁₂ : q₁ ⟨0, by omega⟩ = q₂ ⟨0, by omega⟩)
    (hroot₁₃ : q₁ ⟨0, by omega⟩ = q₃ ⟨0, by omega⟩)
    (hdisj₁₂ : ∀ (i : Fin a) (j : Fin b), 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (hdisj₁₃ : ∀ (i : Fin a) (l : Fin d), 0 < i.1 → 0 < l.1 → q₁ i ≠ q₃ l)
    (hdisj₂₃ : ∀ (j : Fin b) (l : Fin d), 0 < j.1 → 0 < l.1 → q₂ j ≠ q₃ l)
    (hadj₁ : ∀ i : Fin (a - 1), H.Adj (q₁ ⟨i.1, by omega⟩) (q₁ ⟨i.1 + 1, by omega⟩))
    (hadj₂ : ∀ j : Fin (b - 1), H.Adj (q₂ ⟨j.1, by omega⟩) (q₂ ⟨j.1 + 1, by omega⟩))
    (hadj₃ : ∀ l : Fin (d - 1), H.Adj (q₃ ⟨l.1, by omega⟩) (q₃ ⟨l.1 + 1, by omega⟩)) :
    T.IsContained H := by
  have hm_ge7 : 7 ≤ m := by have := D.hm; omega
  let leaf₁ := D.p₁ ⟨a, by omega⟩
  let leaf₂ := D.p₂ ⟨b, by omega⟩
  let leaf₃ := D.p₃ ⟨d, by omega⟩
  let K : Finset (Fin m) := (Finset.univ.erase leaf₁).erase leaf₂ |>.erase leaf₃
  let parent : Fin m → Fin m := fun x =>
    if x = leaf₁ then D.p₁ ⟨a - 1, by omega⟩
    else if x = leaf₂ then D.p₂ ⟨b - 1, by omega⟩
    else D.p₃ ⟨d - 1, by omega⟩
  have hnotK_iff : ∀ w, w ∉ K ↔ w = leaf₁ ∨ w = leaf₂ ∨ w = leaf₃ := fun w => by
    simp only [K, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not]
    tauto
  have hpar_in : ∀ w ∉ K, parent w ∈ K := by
    intro w hw
    have hp1_inK : D.p₁ ⟨a - 1, by omega⟩ ∈ K := by
      simp only [K, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h => D.hdisj₁₃ ⟨a - 1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h,
              fun h => D.hdisj₁₂ ⟨a - 1, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h,
              fun h => by have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega⟩
    have hp2_inK : D.p₂ ⟨b - 1, by omega⟩ ∈ K := by
      simp only [K, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h => D.hdisj₂₃ ⟨b - 1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h,
              fun h => by have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega,
              fun h => D.hdisj₁₂ ⟨a, by omega⟩ ⟨b - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm⟩
    have hp3_inK : D.p₃ ⟨d - 1, by omega⟩ ∈ K := by
      simp only [K, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h => by have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega,
              fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm,
              fun h => D.hdisj₁₃ ⟨a, by omega⟩ ⟨d - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm⟩
    dsimp only [parent]; split_ifs with h1 h2
    · exact hp1_inK
    · exact hp2_inK
    · exact hp3_inK
  have hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w := by
    intro w hw z hwz
    rcases (hnotK_iff w).mp hw with rfl | rfl | rfl
    · simp only [parent, ↓reduceIte]; exact D.leaf₁_unique_adj hT z hwz
    · have h21 : leaf₂ ≠ leaf₁ := fun h => D.hdisj₁₂ ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
      simp only [parent, h21, ↓reduceIte]; exact D.leaf₂_unique_adj hT z hwz
    · have h31 : leaf₃ ≠ leaf₁ := fun h => D.hdisj₁₃ ⟨a, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
      have h32 : leaf₃ ≠ leaf₂ := fun h => D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega) h.symm
      simp only [parent, h31, h32, ↓reduceIte]; exact D.leaf₃_unique_adj hT z hwz
  -- Build φ on K!
  let φ : Fin m → Fin (2 * k) := fun x =>
    if h1 : ∃ i : Fin a, D.p₁ ⟨i.1, by omega⟩ = x then q₁ h1.choose
    else if h2 : ∃ j : Fin b, 0 < j.1 ∧ D.p₂ ⟨j.1, by omega⟩ = x then q₂ h2.choose
    else if h3 : ∃ l : Fin d, 0 < l.1 ∧ D.p₃ ⟨l.1, by omega⟩ = x then q₃ h3.choose
    else q₁ ⟨0, by omega⟩
  have hφ_p₁ : ∀ i : Fin a, φ (D.p₁ ⟨i.1, by omega⟩) = q₁ i := fun i => by
    have hex : ∃ i' : Fin a, D.p₁ ⟨i'.1, by omega⟩ = D.p₁ ⟨i.1, by omega⟩ := ⟨i, rfl⟩
    simp only [φ, dif_pos hex]
    congr 1; exact Fin.ext (by have := congrArg Fin.val (D.hp₁.1 hex.choose_spec); simpa using this)
  have hφ_p₂ : ∀ j : Fin b, 0 < j.1 → φ (D.p₂ ⟨j.1, by omega⟩) = q₂ j := fun j hj => by
    have hnot1 : ¬ ∃ i : Fin a, D.p₁ ⟨i.1, by omega⟩ = D.p₂ ⟨j.1, by omega⟩ := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have h0 : (⟨i.1, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
        rw [h0, D.hroot₁₂] at hi; have := congrArg Fin.val (D.hp₂.1 hi); dsimp at this; omega
      · exact D.hdisj₁₂ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hi
    have hex2 : ∃ j' : Fin b, 0 < j'.1 ∧ D.p₂ ⟨j'.1, by omega⟩ = D.p₂ ⟨j.1, by omega⟩ := ⟨j, hj, rfl⟩
    simp only [φ, dif_neg hnot1, dif_pos hex2]
    congr 1; exact Fin.ext (by have := congrArg Fin.val (D.hp₂.1 hex2.choose_spec.2); simpa using this)
  have hφ_p₃ : ∀ l : Fin d, 0 < l.1 → φ (D.p₃ ⟨l.1, by omega⟩) = q₃ l := fun l hl => by
    have hnot1 : ¬ ∃ i : Fin a, D.p₁ ⟨i.1, by omega⟩ = D.p₃ ⟨l.1, by omega⟩ := by
      rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have h0 : (⟨i.1, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
        rw [h0, D.hroot₁₃] at hi; have := congrArg Fin.val (D.hp₃.1 hi); dsimp at this; omega
      · exact D.hdisj₁₃ ⟨i.1, by omega⟩ ⟨l.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hi
    have hnot2 : ¬ ∃ j : Fin b, 0 < j.1 ∧ D.p₂ ⟨j.1, by omega⟩ = D.p₃ ⟨l.1, by omega⟩ := by
      rintro ⟨j, hj, h⟩; exact D.hdisj₂₃ ⟨j.1, by omega⟩ ⟨l.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) h
    have hex3 : ∃ l' : Fin d, 0 < l'.1 ∧ D.p₃ ⟨l'.1, by omega⟩ = D.p₃ ⟨l.1, by omega⟩ := ⟨l, hl, rfl⟩
    simp only [φ, dif_neg hnot1, dif_neg hnot2, dif_pos hex3]
    congr 1; exact Fin.ext (by have := congrArg Fin.val (D.hp₃.1 hex3.choose_spec.2); simpa using this)
  have hK_cover : ∀ x ∈ K, (∃ i : Fin a, D.p₁ ⟨i.1, by omega⟩ = x) ∨
      (∃ j : Fin b, 0 < j.1 ∧ D.p₂ ⟨j.1, by omega⟩ = x) ∨
      (∃ l : Fin d, 0 < l.1 ∧ D.p₃ ⟨l.1, by omega⟩ = x) := by
    intro x hx
    have hne1 : x ≠ leaf₁ := fun h => (hnotK_iff x).mpr (Or.inl h) hx
    have hne2 : x ≠ leaf₂ := fun h => (hnotK_iff x).mpr (Or.inr (Or.inl h)) hx
    have hne3 : x ≠ leaf₃ := fun h => (hnotK_iff x).mpr (Or.inr (Or.inr h)) hx
    rcases D.cover x with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
    · have hia : i.1 < a := by
        by_contra hge; exact hne1 (congrArg D.p₁ (Fin.ext (by dsimp; omega)))
      exact Or.inl ⟨⟨i.1, hia⟩, rfl⟩
    · have hjb : j.1 < b := by
        by_contra hge; exact hne2 (congrArg D.p₂ (Fin.ext (by dsimp; omega)))
      exact Or.inr (Or.inl ⟨⟨j.1, hjb⟩, hj, rfl⟩)
    · have hld : l.1 < d := by
        by_contra hge; exact hne3 (congrArg D.p₃ (Fin.ext (by dsimp; omega)))
      exact Or.inr (Or.inr ⟨⟨l.1, hld⟩, hl, rfl⟩)
  have hφ_inL : ∀ w, φ (parent w) ∈ L := by
    intro w
    dsimp only [parent]
    split_ifs
    · exact (hφ_p₁ ⟨a-1,by omega⟩).symm ▸ hq₁_in
    · rw [hφ_p₂ ⟨b-1,by omega⟩ (by dsimp; omega)]
      exact hq₂_in
    · rw [hφ_p₃ ⟨d-1,by omega⟩ (by dsimp; omega)]
      exact hq₃_in
  have hφ_inj : ∀ x ∈ K, ∀ y ∈ K, φ x = φ y → x = y := by
    intro x hx y hy hxy
    rcases hK_cover x hx with ⟨i1, rfl⟩ | ⟨j1, hj1, rfl⟩ | ⟨l1, hl1, rfl⟩ <;>
    rcases hK_cover y hy with ⟨i2, rfl⟩ | ⟨j2, hj2, rfl⟩ | ⟨l2, hl2, rfl⟩
    · rw [hφ_p₁, hφ_p₁] at hxy; rw [hq₁_inj hxy]
    · rw [hφ_p₁, hφ_p₂ j2 hj2] at hxy
      by_cases hi1 : i1.1 = 0
      · have h0 : i1 = ⟨0, by omega⟩ := Fin.ext hi1
        rw [h0, hroot₁₂] at hxy; have := congrArg Fin.val (hq₂_inj hxy); dsimp at this; omega
      · exact (hdisj₁₂ i1 j2 (by omega) hj2 hxy).elim
    · rw [hφ_p₁, hφ_p₃ l2 hl2] at hxy
      by_cases hi1 : i1.1 = 0
      · have h0 : i1 = ⟨0, by omega⟩ := Fin.ext hi1
        rw [h0, hroot₁₃] at hxy; have := congrArg Fin.val (hq₃_inj hxy); dsimp at this; omega
      · exact (hdisj₁₃ i1 l2 (by omega) hl2 hxy).elim
    · rw [hφ_p₂ j1 hj1, hφ_p₁] at hxy
      by_cases hi2 : i2.1 = 0
      · have h0 : i2 = ⟨0, by omega⟩ := Fin.ext hi2
        rw [h0, hroot₁₂] at hxy; have := congrArg Fin.val (hq₂_inj hxy); dsimp at this; omega
      · exact (hdisj₁₂ i2 j1 (by omega) hj1 hxy.symm).elim
    · rw [hφ_p₂ j1 hj1, hφ_p₂ j2 hj2] at hxy; rw [hq₂_inj hxy]
    · rw [hφ_p₂ j1 hj1, hφ_p₃ l2 hl2] at hxy; exact (hdisj₂₃ j1 l2 hj1 hl2 hxy).elim
    · rw [hφ_p₃ l1 hl1, hφ_p₁] at hxy
      by_cases hi2 : i2.1 = 0
      · have h0 : i2 = ⟨0, by omega⟩ := Fin.ext hi2
        rw [h0, hroot₁₃] at hxy; have := congrArg Fin.val (hq₃_inj hxy); dsimp at this; omega
      · exact (hdisj₁₃ i2 l1 (by omega) hl1 hxy.symm).elim
    · rw [hφ_p₃ l1 hl1, hφ_p₂ j2 hj2] at hxy; exact (hdisj₂₃ j2 l1 hj2 hl1 hxy.symm).elim
    · rw [hφ_p₃ l1 hl1, hφ_p₃ l2 hl2] at hxy; rw [hq₃_inj hxy]
  have hφ_adj : ∀ x ∈ K, ∀ y ∈ K, T.Adj x y → H.Adj (φ x) (φ y) := by
    intro x hx y hy hxy
    have hstep1 : ∀ (i1 i2 : Fin a), T.Adj (D.p₁ ⟨i1.1, by omega⟩) (D.p₁ ⟨i2.1, by omega⟩) → H.Adj (q₁ i1) (q₁ i2) := by
      intro i1 i2 hadj
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₁ ⟨i1.1, by omega⟩ ⟨i2.1, by omega⟩ hadj with h | h
      · dsimp at h
        have h2 : i2 = ⟨i1.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [h2]; exact hadj₁ ⟨i1.1, by omega⟩
      · dsimp at h
        have h1 : i1 = ⟨i2.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [h1]; exact (hadj₁ ⟨i2.1, by omega⟩).symm
    have hstep2 : ∀ (j1 j2 : Fin b), T.Adj (D.p₂ ⟨j1.1, by omega⟩) (D.p₂ ⟨j2.1, by omega⟩) → H.Adj (q₂ j1) (q₂ j2) := by
      intro j1 j2 hadj
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₂ ⟨j1.1, by omega⟩ ⟨j2.1, by omega⟩ hadj with h | h
      · dsimp at h
        have h2 : j2 = ⟨j1.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [h2]; exact hadj₂ ⟨j1.1, by omega⟩
      · dsimp at h
        have h1 : j1 = ⟨j2.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [h1]; exact (hadj₂ ⟨j2.1, by omega⟩).symm
    have hstep3 : ∀ (l1 l2 : Fin d), T.Adj (D.p₃ ⟨l1.1, by omega⟩) (D.p₃ ⟨l2.1, by omega⟩) → H.Adj (q₃ l1) (q₃ l2) := by
      intro l1 l2 hadj
      rcases Paths.tree_simplePath_adj_consecutive hT D.hp₃ ⟨l1.1, by omega⟩ ⟨l2.1, by omega⟩ hadj with h | h
      · dsimp at h
        have h2 : l2 = ⟨l1.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [h2]; exact hadj₃ ⟨l1.1, by omega⟩
      · dsimp at h
        have h1 : l1 = ⟨l2.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [h1]; exact (hadj₃ ⟨l2.1, by omega⟩).symm
    rcases hK_cover x hx with ⟨i1, rfl⟩ | ⟨j1, hj1, rfl⟩ | ⟨l1, hl1, rfl⟩ <;>
    rcases hK_cover y hy with ⟨i2, rfl⟩ | ⟨j2, hj2, rfl⟩ | ⟨l2, hl2, rfl⟩
    · rw [hφ_p₁, hφ_p₁]; exact hstep1 i1 i2 hxy
    · by_cases hi1 : i1.1 = 0
      · have h0 : (⟨i1.1, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hi1
        have h0' : i1 = ⟨0, by omega⟩ := Fin.ext hi1
        rw [hφ_p₁, hφ_p₂ j2 hj2, h0', hroot₁₂]
        rw [h0, D.hroot₁₂] at hxy
        exact hstep2 ⟨0, by omega⟩ j2 hxy
      · exact (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ ⟨i1.1, by omega⟩ ⟨j2.1, by omega⟩ (by dsimp; omega) hj2 hxy).elim
    · by_cases hi1 : i1.1 = 0
      · have h0 : (⟨i1.1, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hi1
        have h0' : i1 = ⟨0, by omega⟩ := Fin.ext hi1
        rw [hφ_p₁, hφ_p₃ l2 hl2, h0', hroot₁₃]
        rw [h0, D.hroot₁₃] at hxy
        exact hstep3 ⟨0, by omega⟩ l2 hxy
      · exact (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ ⟨i1.1, by omega⟩ ⟨l2.1, by omega⟩ (by dsimp; omega) hl2 hxy).elim
    · by_cases hi2 : i2.1 = 0
      · have h0 : (⟨i2.1, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hi2
        have h0' : i2 = ⟨0, by omega⟩ := Fin.ext hi2
        rw [hφ_p₂ j1 hj1, hφ_p₁, h0', hroot₁₂]
        rw [h0, D.hroot₁₂] at hxy
        exact hstep2 j1 ⟨0, by omega⟩ hxy
      · exact (D.no_cross_edge hT D.hp₁ D.hp₂ D.hroot₁₂ D.hdisj₁₂ ⟨i2.1, by omega⟩ ⟨j1.1, by omega⟩ (by dsimp; omega) hj1 hxy.symm).elim
    · rw [hφ_p₂ j1 hj1, hφ_p₂ j2 hj2]; exact hstep2 j1 j2 hxy
    · exact (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ ⟨j1.1, by omega⟩ ⟨l2.1, by omega⟩ hj1 hl2 hxy).elim
    · by_cases hi2 : i2.1 = 0
      · have h0 : (⟨i2.1, by omega⟩ : Fin (a + 1)) = ⟨0, by omega⟩ := Fin.ext hi2
        have h0' : i2 = ⟨0, by omega⟩ := Fin.ext hi2
        rw [hφ_p₃ l1 hl1, hφ_p₁, h0', hroot₁₃]
        rw [h0, D.hroot₁₃] at hxy
        exact hstep3 l1 ⟨0, by omega⟩ hxy
      · exact (D.no_cross_edge hT D.hp₁ D.hp₃ D.hroot₁₃ D.hdisj₁₃ ⟨i2.1, by omega⟩ ⟨l1.1, by omega⟩ (by dsimp; omega) hl1 hxy.symm).elim
    · exact (D.no_cross_edge hT D.hp₂ D.hp₃ D.hroot₂₃ D.hdisj₂₃ ⟨j2.1, by omega⟩ ⟨l1.1, by omega⟩ hj2 hl1 hxy.symm).elim
    · rw [hφ_p₃ l1 hl1, hφ_p₃ l2 hl2]; exact hstep3 l1 l2 hxy
  exact Diam5.extend_embedding_leaves T H K parent hpar_in hleaves φ hφ_inj hφ_adj
    (fun w _ => by have := hL_deg (φ (parent w)) (hφ_inL w); omega)

/-- Helper: in any spider `T(a, b, d)` with `2 ≤ a, 2 ≤ b, 2 ≤ d`, the internal core `K`
    (vertices of degree `≥ 2`) is precisely `V(T) \ {p₁ a, p₂ b, p₃ d}`, and any embedding of
    the 3-branch spider `S(a - 1, b - 1, d - 1)` into `H[L]` extends to `T.IsContained H`! -/
lemma embed_spider_of_internal_in_L {k m a b d : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (_hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (q₁ : Fin a → Fin (2 * k)) (q₂ : Fin b → Fin (2 * k)) (q₃ : Fin d → Fin (2 * k))
    (hq₁_in : ∀ i, q₁ i ∈ L) (hq₂_in : ∀ j, q₂ j ∈ L) (hq₃_in : ∀ l, q₃ l ∈ L)
    (hq₁_inj : Function.Injective q₁) (hq₂_inj : Function.Injective q₂) (hq₃_inj : Function.Injective q₃)
    (hroot₁₂ : q₁ ⟨0, by omega⟩ = q₂ ⟨0, by omega⟩)
    (hroot₁₃ : q₁ ⟨0, by omega⟩ = q₃ ⟨0, by omega⟩)
    (hdisj₁₂ : ∀ (i : Fin a) (j : Fin b), 0 < i.1 → 0 < j.1 → q₁ i ≠ q₂ j)
    (hdisj₁₃ : ∀ (i : Fin a) (l : Fin d), 0 < i.1 → 0 < l.1 → q₁ i ≠ q₃ l)
    (hdisj₂₃ : ∀ (j : Fin b) (l : Fin d), 0 < j.1 → 0 < l.1 → q₂ j ≠ q₃ l)
    (hadj₁ : ∀ i : Fin (a - 1), H.Adj (q₁ ⟨i.1, by omega⟩) (q₁ ⟨i.1 + 1, by omega⟩))
    (hadj₂ : ∀ j : Fin (b - 1), H.Adj (q₂ ⟨j.1, by omega⟩) (q₂ ⟨j.1 + 1, by omega⟩))
    (hadj₃ : ∀ l : Fin (d - 1), H.Adj (q₃ ⟨l.1, by omega⟩) (q₃ ⟨l.1 + 1, by omega⟩)) :
    T.IsContained H := by
  exact embed_spider_of_parents_in_L ha2 hb2 hd2 hmk _hk1 H L hL_deg T hT D q₁ q₂ q₃
    (hq₁_in _) (hq₂_in _) (hq₃_in _) hq₁_inj hq₂_inj hq₃_inj hroot₁₂ hroot₁₃
    hdisj₁₂ hdisj₁₃ hdisj₂₃ hadj₁ hadj₂ hadj₃

/-! ### Part 2: Embedding all 5 `m = 12, f = 9` spiders into `twelve_vertex_no_C8_refined` -/

/-- Universal embedding of any 9-vertex spider `S(a - 1, b - 1, d - 1)` (`a + b + d = 11`,
    `2 ≤ a ≤ b ≤ d ≤ 7`) into `K_5 ∪_w K_7` inside `H[L]`! -/
lemma embed_m12_spider_of_K5_K7 {k m a b d : ℕ}
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hsum11 : a + b + d = 11) (hmk : m ≤ k) (hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (w : (L : Set (Fin (2 * k)))) (K5 K7 : Finset (L : Set (Fin (2 * k))))
    (hw5 : w ∈ K5) (hw7 : w ∈ K7) (hinter : K5 ∩ K7 = {w})
    (hK5c : K5.card = 5) (hK7c : K7.card = 7)
    (hK5 : ∀ x ∈ K5, ∀ y ∈ K5, x ≠ y → (H.induce (L : Set (Fin (2 * k)))).Adj x y)
    (hK7 : ∀ x ∈ K7, ∀ y ∈ K7, x ≠ y → (H.induce (L : Set (Fin (2 * k)))).Adj x y) :
    T.IsContained H := by
  -- Enumerate K5 \ {w} as k5 : Fin 4 → L, and K7 \ {w} as k7 : Fin 6 → L!
  let K5' := K5.erase w
  let K7' := K7.erase w
  have h5'c : K5'.card = 4 := by rw [Finset.card_erase_of_mem hw5, hK5c]
  have h7'c : K7'.card = 6 := by rw [Finset.card_erase_of_mem hw7, hK7c]
  let e5 : Fin 4 ≃ K5' := (Fintype.equivFinOfCardEq (by simp [h5'c])).symm
  let e7 : Fin 6 ≃ K7' := (Fintype.equivFinOfCardEq (by simp [h7'c])).symm
  have h5_ne_w : ∀ i : Fin 4, (e5 i).1.1 ≠ w.1 := fun i h => (Finset.mem_erase.mp (e5 i).2).1 (Subtype.ext h)
  have h7_ne_w : ∀ i : Fin 6, (e7 i).1.1 ≠ w.1 := fun i h => (Finset.mem_erase.mp (e7 i).2).1 (Subtype.ext h)
  have h5_ne_7 : ∀ (i : Fin 4) (j : Fin 6), (e5 i).1.1 ≠ (e7 j).1.1 := fun i j h => by
    have heq : (e5 i).1 = (e7 j).1 := Subtype.ext h
    have hmem : (e5 i).1 ∈ K5 ∩ K7 := Finset.mem_inter.mpr
      ⟨Finset.mem_of_mem_erase (e5 i).2, heq ▸ Finset.mem_of_mem_erase (e7 j).2⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp (e5 i).2).1 hmem
  have h5_adj : ∀ (i j : Fin 4), i ≠ j → H.Adj (e5 i).1.1 (e5 j).1.1 := fun i j hij =>
    hK5 _ (Finset.mem_of_mem_erase (e5 i).2) _ (Finset.mem_of_mem_erase (e5 j).2) (fun h => hij (e5.injective (Subtype.ext h)))
  have h7_adj : ∀ (i j : Fin 6), i ≠ j → H.Adj (e7 i).1.1 (e7 j).1.1 := fun i j hij =>
    hK7 _ (Finset.mem_of_mem_erase (e7 i).2) _ (Finset.mem_of_mem_erase (e7 j).2) (fun h => hij (e7.injective (Subtype.ext h)))
  have hw_adj5 : ∀ i : Fin 4, H.Adj w.1 (e5 i).1.1 := fun i =>
    hK5 w hw5 _ (Finset.mem_of_mem_erase (e5 i).2) (fun h => (Finset.mem_erase.mp (e5 i).2).1 h.symm)
  have hw_adj7 : ∀ j : Fin 6, H.Adj w.1 (e7 j).1.1 := fun j =>
    hK7 w hw7 _ (Finset.mem_of_mem_erase (e7 j).2) (fun h => (Finset.mem_erase.mp (e7 j).2).1 h.symm)
  by_cases hd5 : d ≤ 5
  · -- d - 1 ≤ 4: center at w, d-leg into K5' (size d - 1 ≤ 4), a-leg + b-leg into K7' (size (a - 1) + (b - 1) ≤ 5 ≤ 6)!
    let q₁ : Fin a → Fin (2 * k) := fun i =>
      if h0 : i.1 = 0 then w.1 else (e7 ⟨i.1 - 1, by omega⟩).1.1
    let q₂ : Fin b → Fin (2 * k) := fun j =>
      if h0 : j.1 = 0 then w.1 else (e7 ⟨a - 1 + (j.1 - 1), by omega⟩).1.1
    let q₃ : Fin d → Fin (2 * k) := fun l =>
      if h0 : l.1 = 0 then w.1 else (e5 ⟨l.1 - 1, by omega⟩).1.1
    refine embed_spider_of_internal_in_L ha2 (by omega) (by omega) hmk hk1 H L hL_deg T hT D q₁ q₂ q₃
      (fun i => by dsimp [q₁]; split_ifs <;> [exact w.2; exact (e7 _).1.2])
      (fun j => by dsimp [q₂]; split_ifs <;> [exact w.2; exact (e7 _).1.2])
      (fun l => by dsimp [q₃]; split_ifs <;> [exact w.2; exact (e5 _).1.2])
      ?_ ?_ ?_ (by simp [q₁, q₂]) (by simp [q₁, q₃]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y h; dsimp [q₁] at h; split_ifs at h with hx hy hy'
      · exact Fin.ext (by omega)
      · exact (h7_ne_w _ h.symm).elim
      · exact (h7_ne_w _ h).elim
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext (by omega)
    · intro x y h; dsimp [q₂] at h; split_ifs at h with hx hy hy'
      · exact Fin.ext (by omega)
      · exact (h7_ne_w _ h.symm).elim
      · exact (h7_ne_w _ h).elim
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext (by omega)
    · intro x y h; dsimp [q₃] at h; split_ifs at h with hx hy hy'
      · exact Fin.ext (by omega)
      · exact (h5_ne_w _ h.symm).elim
      · exact (h5_ne_w _ h).elim
      · have := congrArg Fin.val (e5.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext (by omega)
    · intro i j hi hj h; dsimp [q₁, q₂] at h
      rw [if_neg (show ¬ (i.1 = 0) by omega), if_neg (show ¬ (j.1 = 0) by omega)] at h
      have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
    · intro i l hi hl h; dsimp [q₁, q₃] at h
      rw [if_neg (show ¬ (i.1 = 0) by omega), if_neg (show ¬ (l.1 = 0) by omega)] at h
      exact h5_ne_7 _ _ h.symm
    · intro j l hj hl h; dsimp [q₂, q₃] at h
      rw [if_neg (show ¬ (j.1 = 0) by omega), if_neg (show ¬ (l.1 = 0) by omega)] at h
      exact h5_ne_7 _ _ h.symm
    · intro i; dsimp [q₁]; by_cases hi0 : i.1 = 0
      · rw [if_pos hi0]; exact hw_adj7 _
      · rw [if_neg hi0]
        exact h7_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j; dsimp [q₂]; by_cases hj0 : j.1 = 0
      · rw [if_pos hj0]; exact hw_adj7 _
      · rw [if_neg hj0]
        exact h7_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · intro l; dsimp [q₃]; by_cases hl0 : l.1 = 0
      · rw [if_pos hl0]; exact hw_adj5 _
      · rw [if_neg hl0]
        exact h5_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
  · -- d ∈ {6, 7}: put q₃[d - 5] at w! Last 4 vertices of q₃ go into K5', rest (4 vertices) into K7'!
    have hd67 : d = 6 ∨ d = 7 := by omega
    let cut := d - 5
    -- cut ∈ {1, 2}. Vertices in K7':
    --   q₁[0] = e7[0], q₁[1..a-1] = e7[1..a-1], q₂[1..b-1] = e7[a..a+b-2], q₃[1..cut-1] = e7[a+b-1..a+b+cut-3]
    --   (total: 1 + (a-1) + (b-1) + (cut-1) = a + b + d - 7 = 4 ≤ 6!)
    --   q₃[cut] = w, q₃[cut+1..d-1] = e5[0..3] (size 4!)
    let q₁ : Fin a → Fin (2 * k) := fun i => (e7 ⟨i.1, by omega⟩).1.1
    let q₂ : Fin b → Fin (2 * k) := fun j =>
      if h0 : j.1 = 0 then (e7 ⟨0, by omega⟩).1.1 else (e7 ⟨a - 1 + j.1, by omega⟩).1.1
    let q₃ : Fin d → Fin (2 * k) := fun l =>
      if h0 : l.1 = 0 then (e7 ⟨0, by omega⟩).1.1
      else if hlt : l.1 < cut then (e7 ⟨a + b - 2 + l.1, by omega⟩).1.1
      else if heq : l.1 = cut then w.1
      else (e5 ⟨l.1 - cut - 1, by omega⟩).1.1
    refine embed_spider_of_internal_in_L ha2 (by omega) (by omega) hmk hk1 H L hL_deg T hT D q₁ q₂ q₃
      (fun i => (e7 _).1.2)
      (fun j => by dsimp [q₂]; split_ifs <;> exact (e7 _).1.2)
      (fun l => by dsimp [q₃]; split_ifs <;> first | exact (e7 _).1.2 | exact w.2 | exact (e5 _).1.2)
      ?_ ?_ ?_ (by simp [q₁, q₂]) (by simp [q₁, q₃]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y h; have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext this
    · intro x y h; dsimp [q₂] at h; split_ifs at h with hx hy hy'
      · exact Fin.ext (by omega)
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext (by omega)
    · intro x y h; dsimp [q₃] at h
      split_ifs at h with hx0 hy0 hyl hye hxl hy0' hyl' hye' hxe hy0'' hyl'' hye''
      all_goals try exact Fin.ext (by omega)
      all_goals try exact (h7_ne_w _ h).elim
      all_goals try exact (h7_ne_w _ h.symm).elim
      all_goals try exact (h5_ne_w _ h).elim
      all_goals try exact (h5_ne_w _ h.symm).elim
      all_goals try exact (h5_ne_7 _ _ h).elim
      all_goals try exact (h5_ne_7 _ _ h.symm).elim
      all_goals first
        | (have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext (by omega))
        | (have := congrArg Fin.val (e5.injective (Subtype.ext (Subtype.ext h))); dsimp at this; exact Fin.ext (by omega))
    · intro i j hi hj h; dsimp [q₁, q₂] at h
      rw [if_neg (show ¬ (j.1 = 0) by omega)] at h
      have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
    · intro i l hi hl h; dsimp [q₁, q₃] at h
      rw [if_neg (show ¬ (l.1 = 0) by omega)] at h
      split_ifs at h with hlt heq
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      · exact h7_ne_w _ h
      · exact h5_ne_7 _ _ h.symm
    · intro j l hj hl h; dsimp [q₂, q₃] at h
      rw [if_neg (show ¬ (j.1 = 0) by omega), if_neg (show ¬ (l.1 = 0) by omega)] at h
      split_ifs at h with hlt heq
      · have := congrArg Fin.val (e7.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      · exact h7_ne_w _ h
      · exact h5_ne_7 _ _ h.symm
    · intro i; exact h7_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j; dsimp [q₂]; by_cases hj0 : j.1 = 0
      · rw [if_pos hj0]
        exact h7_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      · rw [if_neg hj0]
        exact h7_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · intro l; dsimp [q₃]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      all_goals try omega
      all_goals first
        | exact h7_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        | exact (hw_adj7 _).symm
        | exact hw_adj5 _
        | exact h5_adj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)

/-- Embedding of all 5 `m = 12, f = 9` spiders (`S(1,1,6), S(1,2,5), S(1,3,4), S(2,2,4), S(2,3,3)`)
    into Case 1 of `twelve_vertex_no_C8_refined` (`P_6 ∪_v C_7` with `17 ≤ e(insert v B)`). -/
lemma embed_m12_spider_of_P6_C7 {k m a b d : ℕ}
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hsum11 : a + b + d = 11) (hmk : m ≤ k) (hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (v : (L : Set (Fin (2 * k)))) (A B : Finset (L : Set (Fin (2 * k))))
    (P : Fin 6 → (L : Set (Fin (2 * k)))) (C7 : Fin 7 → (L : Set (Fin (2 * k))))
    (_hvA : v ∉ A) (hvB : v ∉ B) (hdisj : Disjoint A B) (hB6 : B.card = 6)
    (hP_inj : Function.Injective P) (hP0 : P ⟨0, by omega⟩ = v)
    (hP_in : ∀ i : Fin 6, P i ∈ insert v A)
    (hP_adj : ∀ i : Fin 5, (H.induce (L : Set (Fin (2 * k)))).Adj (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩))
    (hC7 : Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * k)))) 7 C7)
    (hC7_0 : C7 ⟨0, by omega⟩ = v)
    (hC7_in : ∀ i : Fin 7, C7 i ∈ insert v B)
    (heB17 : 17 ≤ ((H.induce (L : Set (Fin (2 * k)))).induce (insert v B : Set _)).edgeSet.ncard) :
    T.IsContained H := by
  have hP_ne_C7 : ∀ (i : Fin 6) (j : Fin 7), 0 < i.1 → 0 < j.1 → (P i).1 ≠ (C7 j).1 := fun i j hi hj h => by
    have hPi : P i ∈ A := by
      rcases Finset.mem_insert.mp (hP_in i) with hEq | hA
      · have := congrArg Fin.val (hP_inj (hEq.trans hP0.symm)); dsimp at this; omega
      · exact hA
    have hCj : C7 j ∈ B := by
      rcases Finset.mem_insert.mp (hC7_in j) with hEq | hB
      · have := congrArg Fin.val (hC7.2.1 (hEq.trans hC7_0.symm)); dsimp at this; omega
      · exact hB
    exact Finset.disjoint_left.mp hdisj hPi (Subtype.ext h ▸ hCj)
  have hC7_step : ∀ (r : ℕ) (hr : r < 7), H.Adj (C7 ⟨r, hr⟩).1 (C7 ⟨(r + 1) % 7, Nat.mod_lt _ (by omega)⟩).1 :=
    fun r hr => hC7.2.2 ⟨r, hr⟩
  by_cases hd5 : d ≤ 5
  · -- d ≤ 5 (`S(1,3,4), S(2,2,4), S(2,3,3)`): ZERO chords needed!
    -- Center at v = P 0 = C7 0; d-leg along P[0..d-1] (len d-1 ≤ 4); b-leg along C7[0..b-1] (len b-1 ≤ 3);
    -- a-leg along C7[0, 6, 5, ...] (len a-1 ≤ 2). Since (b-1) + (a-1) ≤ 5 < 6, all distinct!
    let q₁ : Fin a → Fin (2 * k) := fun i => (C7 ⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩).1
    let q₂ : Fin b → Fin (2 * k) := fun j => (C7 ⟨j.1, by omega⟩).1
    let q₃ : Fin d → Fin (2 * k) := fun l => (P ⟨l.1, by omega⟩).1
    refine embed_spider_of_internal_in_L ha2 (by omega) (by omega) hmk hk1 H L hL_deg T hT D q₁ q₂ q₃
      (fun i => (C7 _).2) (fun j => (C7 _).2) (fun l => (P _).2)
      ?_ ?_ ?_ (by simp [q₁, q₂]) (by dsimp [q₁, q₃]; exact congrArg Subtype.val (hC7_0.trans hP0.symm)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y h; have := congrArg Fin.val (hC7.2.1 (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega)
    · intro x y h; have := congrArg Fin.val (hC7.2.1 (Subtype.ext h)); dsimp at this; exact Fin.ext this
    · intro x y h; have := congrArg Fin.val (hP_inj (Subtype.ext h)); dsimp at this; exact Fin.ext this
    · intro i j hi hj h; have := congrArg Fin.val (hC7.2.1 (Subtype.ext h)); dsimp at this; omega
    · intro i l hi hl h; exact hP_ne_C7 ⟨l.1, by omega⟩ ⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩ hl (by dsimp; omega) h.symm
    · intro j l hj hl h; exact hP_ne_C7 ⟨l.1, by omega⟩ ⟨j.1, by omega⟩ hl hj h.symm
    · intro i
      have hstep := (hC7_step (7 - (i.1 + 1)) (by omega)).symm
      dsimp [q₁]
      rw [show (⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨(7 - (i.1 + 1) + 1) % 7, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; omega),
          show (⟨(7 - (i.1 + 1)) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨7 - (i.1 + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hstep
    · intro j
      have hstep := hC7_step j.1 (by omega)
      dsimp [q₂]
      rw [show (⟨j.1 + 1, by omega⟩ : Fin 7) = ⟨(j.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by dsimp; omega)]
      exact hstep
    · intro l; exact hP_adj ⟨l.1, by omega⟩
  · -- d ∈ {6, 7}: `S(1, 2, 5)` (`a=2, b=3, d=6`) or `S(1, 1, 6)` (`a=2, b=2, d=7`)!
    -- Both need ONLY ONE chord from a 5-element set of unordered pairs on C7 (≤ 4 non-edges)!
    have hnonedges_le4 : ∀ (pairs : Finset (Fin 7 × Fin 7)),
        (∀ p ∈ pairs, p.1.1 < p.2.1 ∧ ¬ H.Adj (C7 p.1).1 (C7 p.2).1) → pairs.card ≤ 4 := by
      intro pairs hpairs
      let G7 := (H.induce (L : Set (Fin (2 * k)))).induce (insert v B : Set _)
      have hcard7 : Fintype.card (insert v (B : Set (L : Set (Fin (2 * k)))) : Set (L : Set (Fin (2 * k)))) = 7 := by
        have heq : Fintype.card (insert v (B : Set (L : Set (Fin (2 * k)))) : Set (L : Set (Fin (2 * k)))) =
            Fintype.card ((insert v B : Finset (L : Set (Fin (2 * k)))) : Set (L : Set (Fin (2 * k)))) :=
          Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq]; simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_insert_of_notMem hvB, hB6]
      -- Pull back G7 along C7 : Fin 7 ≃ insert v B
      let f7 : Fin 7 → (insert v B : Set _) := fun i =>
        ⟨C7 i, Set.mem_insert_iff.mpr ((Finset.mem_insert.mp (hC7_in i)).imp_right Finset.mem_coe.mpr)⟩
      have hf7_bij : Function.Bijective f7 :=
        (Fintype.bijective_iff_injective_and_card f7).mpr ⟨fun a b hab => hC7.2.1 (congrArg Subtype.val hab), by simp [hcard7]⟩
      let e7 : Fin 7 ≃ (insert v B : Set _) := Equiv.ofBijective f7 hf7_bij
      -- Count ordered adjacent pairs in Fin 7 × Fin 7: equals inducedDoubleEdges G7 univ = 2 * e(G7) ≥ 34!
      let adjOrd : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => H.Adj (C7 p.1).1 (C7 p.2).1)
      let nonAdjOrd : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ H.Adj (C7 p.1).1 (C7 p.2).1)
      have hadj_card : adjOrd.card = 2 * G7.edgeSet.ncard := by
        rw [← inducedDoubleEdges_univ G7]
        unfold inducedDoubleEdges
        simp only [Finset.inter_univ]
        rw [← Equiv.sum_comp e7]
        have hsum_eq : adjOrd.card = ∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => H.Adj (C7 i).1 (C7 j).1)).card := by
          rw [show adjOrd = (Finset.univ : Finset (Fin 7)).biUnion (fun i =>
              (Finset.univ.filter (fun j : Fin 7 => H.Adj (C7 i).1 (C7 j).1)).image (fun j => (i, j))) by
            ext ⟨i, j⟩; simp [adjOrd]]
          rw [Finset.card_biUnion (fun i1 _ i2 _ h12 => by
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
            exact h12 (Prod.mk.inj h).1.symm)]
          refine Finset.sum_congr rfl (fun i _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
        rw [hsum_eq]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.card_bij (fun j _ => e7 j) ?_ ?_ ?_
        · intro j hj; rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hj).2
        · intro j1 _ j2 _ h; exact e7.injective h
        · intro y hy; refine ⟨e7.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e7.apply_symm_apply y⟩
          have hadj := (mem_neighborFinset G7 (e7 i) y).mp hy
          rwa [← e7.apply_symm_apply y] at hadj
      -- Disjoint union of adjOrd, nonAdjOrd, and diagonal ⊆ Fin 7 × Fin 7 (size 49)!
      let diag : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun p => p.1 = p.2)
      have hdiag_card : diag.card = 7 := by
        rw [show diag = Finset.univ.image (fun i : Fin 7 => (i, i)) by ext ⟨a, b⟩; simp [diag]]
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
      have hdisj1 : Disjoint adjOrd nonAdjOrd := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
      have hdisj2 : Disjoint (adjOrd ∪ nonAdjOrd) diag := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hpeq : p.1 = p.2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hna
        · exact ((Finset.mem_filter.mp ha).2.ne (congrArg (fun i => (C7 i).1) hpeq))
        · exact (Finset.mem_filter.mp hna).2.1 hpeq
      have hle49 := Finset.card_le_univ ((adjOrd ∪ nonAdjOrd) ∪ diag)
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          hadj_card, hdiag_card, Fintype.card_prod, Fintype.card_fin] at hle49
      -- Embed pairs and pairs.image Prod.swap disjointly into nonAdjOrd!
      let pairsSwap := pairs.image Prod.swap
      have hdisj_ps : Disjoint pairs pairsSwap := by
        rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
        have := (hpairs _ h1).1; have := (hpairs _ hq).1; dsimp at *; omega
      have hsub_na : pairs ∪ pairsSwap ⊆ nonAdjOrd := by
        intro p hp; rcases Finset.mem_union.mp hp with h1 | h2
        · have ⟨hlt, hna⟩ := hpairs p h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => by rw [heq] at hlt; omega, hna⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
          have ⟨hlt, hna⟩ := hpairs q hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => by dsimp at heq; rw [heq] at hlt; omega, fun h => hna h.symm⟩
      have h2p := Finset.card_le_card hsub_na
      rw [Finset.card_union_of_disjoint hdisj_ps, Finset.card_image_of_injective _ Prod.swap_injective] at h2p
      change 17 ≤ G7.edgeSet.ncard at heB17
      omega
    -- Split into `d = 7` (`a=2, b=2, d=7`) vs `d = 6` (`a=2, b=3, d=6`)!
    have hd67 : (a = 2 ∧ b = 2 ∧ d = 7) ∨ (a = 2 ∧ b = 3 ∧ d = 6) := by omega
    rcases hd67 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · -- S(1, 1, 6): at least one of the 5 pairs (2,4),(2,5),(2,6),(1,5),(3,5) is an edge!
      let S5 : Finset (Fin 7 × Fin 7) :=
        {((2 : Fin 7), (4 : Fin 7)), ((2 : Fin 7), (5 : Fin 7)), ((2 : Fin 7), (6 : Fin 7)),
         ((1 : Fin 7), (5 : Fin 7)), ((3 : Fin 7), (5 : Fin 7))}
      have hS5_card : S5.card = 5 := by decide
      have hex_e : ∃ p ∈ S5, H.Adj (C7 p.1).1 (C7 p.2).1 := by
        by_contra hno; push Not at hno
        have hle := hnonedges_le4 S5 (fun p hp => ⟨by
          simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide, hno p hp⟩)
        omega
      obtain ⟨p, hpS, hadj_p⟩ := hex_e
      -- Unified helper for S(1,1,6): center c0, 1-leg c_leg, 1-leg cz, 6-leg c0 - c1 - C7[0] - P[1..4]!
      have of_S116 : ∀ (c0 c1 c_leg cz : Fin 7),
          c0.1 ≠ 0 → c1.1 ≠ 0 → c_leg.1 ≠ 0 → cz.1 ≠ 0 →
          c0 ≠ c1 → c0 ≠ c_leg → c0 ≠ cz → c1 ≠ c_leg → c1 ≠ cz → c_leg ≠ cz →
          H.Adj (C7 c0).1 (C7 c_leg).1 → H.Adj (C7 c0).1 (C7 cz).1 →
          H.Adj (C7 c0).1 (C7 c1).1 → H.Adj (C7 c1).1 (C7 ⟨0, by omega⟩).1 →
          T.IsContained H := by
        intro c0 c1 c_leg cz hc0 hc1 hcl hcz h01 h0l h0z h1l h1z hlz h_leg h_z h_01 h_10
        let q₁ : Fin 2 → Fin (2 * k) := fun i => if i.1 = 0 then (C7 c0).1 else (C7 c_leg).1
        let q₂ : Fin 2 → Fin (2 * k) := fun j => if j.1 = 0 then (C7 c0).1 else (C7 cz).1
        let q₃ : Fin 7 → Fin (2 * k) := fun l =>
          if l.1 = 0 then (C7 c0).1
          else if l.1 = 1 then (C7 c1).1
          else if l.1 = 2 then (P ⟨0, by omega⟩).1
          else (P ⟨l.1 - 2, by omega⟩).1
        have hC_ne_P : ∀ (x : Fin 7) (y : Fin 6), x.1 ≠ 0 → (C7 x).1 ≠ (P y).1 := fun x y hx h => by
          by_cases hy0 : y.1 = 0
          · have : y = ⟨0, by omega⟩ := Fin.ext hy0
            rw [this, hP0, ← hC7_0] at h
            have := congrArg Fin.val (hC7.2.1 (Subtype.ext h)); dsimp at this; omega
          · exact hP_ne_C7 y x (by omega) (by omega) h.symm
        refine embed_spider_of_internal_in_L (by omega) (by omega) (by omega) hmk hk1 H L hL_deg T hT D q₁ q₂ q₃
          (fun i => by dsimp [q₁]; split_ifs <;> exact (C7 _).2)
          (fun j => by dsimp [q₂]; split_ifs <;> exact (C7 _).2)
          (fun l => by dsimp [q₃]; split_ifs <;> first | exact (C7 _).2 | exact (P _).2)
          ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · intro x y h; dsimp [q₁] at h; split_ifs at h with hx hy hy'
          · exact Fin.ext (by omega)
          · exact (h0l (hC7.2.1 (Subtype.ext h))).elim
          · exact (h0l (hC7.2.1 (Subtype.ext h.symm))).elim
          · exact Fin.ext (by omega)
        · intro x y h; dsimp [q₂] at h; split_ifs at h with hx hy hy'
          · exact Fin.ext (by omega)
          · exact (h0z (hC7.2.1 (Subtype.ext h))).elim
          · exact (h0z (hC7.2.1 (Subtype.ext h.symm))).elim
          · exact Fin.ext (by omega)
        · intro x y h; dsimp [q₃] at h
          split_ifs at h with hx0 hy0 hy1 hy2 hx1 hy0' hy1' hy2' hx2 hy0'' hy1'' hy2''
          all_goals try exact Fin.ext (by omega)
          all_goals try exact (h01 (hC7.2.1 (Subtype.ext h))).elim
          all_goals try exact (h01 (hC7.2.1 (Subtype.ext h.symm))).elim
          all_goals try exact (hC_ne_P c0 _ hc0 h).elim
          all_goals try exact (hC_ne_P c0 _ hc0 h.symm).elim
          all_goals try exact (hC_ne_P c1 _ hc1 h).elim
          all_goals try exact (hC_ne_P c1 _ hc1 h.symm).elim
          all_goals (have := congrArg Fin.val (hP_inj (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega))
        · intro i j hi hj h; dsimp [q₁, q₂] at h
          simp only [show ¬ (i.1 = 0) by omega, show ¬ (j.1 = 0) by omega, ↓reduceIte] at h
          exact hlz (hC7.2.1 (Subtype.ext h))
        · intro i l hi hl h; dsimp [q₁, q₃] at h
          simp only [show ¬ (i.1 = 0) by omega, show ¬ (l.1 = 0) by omega, ↓reduceIte] at h
          split_ifs at h with h1 h2
          · exact h1l (hC7.2.1 (Subtype.ext h.symm))
          · exact hC_ne_P c_leg _ hcl h
          · exact hC_ne_P c_leg _ hcl h
        · intro j l hj hl h; dsimp [q₂, q₃] at h
          simp only [show ¬ (j.1 = 0) by omega, show ¬ (l.1 = 0) by omega, ↓reduceIte] at h
          split_ifs at h with h1 h2
          · exact h1z (hC7.2.1 (Subtype.ext h.symm))
          · exact hC_ne_P cz _ hcz h
          · exact hC_ne_P cz _ hcz h
        · intro i; have hi0 : i.1 = 0 := by omega
          dsimp [q₁]; rw [if_pos hi0]; exact h_leg
        · intro j; have hj0 : j.1 = 0 := by omega
          dsimp [q₂]; rw [if_pos hj0]; exact h_z
        · intro l; dsimp [q₃]
          have hl6 : l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 ∨ l.1 = 3 ∨ l.1 = 4 ∨ l.1 = 5 := by omega
          rcases hl6 with h | h | h | h | h | h <;> simp only [h, ↓reduceIte, show ¬ (1 = 0) by decide,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, show ¬ (3 = 0) by decide,
            show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide, show ¬ (4 = 0) by decide,
            show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide, show ¬ (5 = 0) by decide,
            show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide,
            show ¬ (6 = 1) by decide, show ¬ (6 = 2) by decide]
          · exact h_01
          · rw [show (P 0).1 = (C7 ⟨0, by omega⟩).1 from congrArg Subtype.val (hP0.trans hC7_0.symm)]; exact h_10
          · exact hP_adj ⟨0, by omega⟩
          · exact hP_adj ⟨1, by omega⟩
          · exact hP_adj ⟨2, by omega⟩
          · exact hP_adj ⟨3, by omega⟩
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · exact of_S116 (2 : Fin 7) (1 : Fin 7) (3 : Fin 7) (4 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hC7_step 2 (by omega)) hadj_p (hC7_step 1 (by omega)).symm (hC7_step 0 (by omega)).symm
      · exact of_S116 (2 : Fin 7) (1 : Fin 7) (3 : Fin 7) (5 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hC7_step 2 (by omega)) hadj_p (hC7_step 1 (by omega)).symm (hC7_step 0 (by omega)).symm
      · exact of_S116 (2 : Fin 7) (1 : Fin 7) (3 : Fin 7) (6 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hC7_step 2 (by omega)) hadj_p (hC7_step 1 (by omega)).symm (hC7_step 0 (by omega)).symm
      · exact of_S116 (5 : Fin 7) (6 : Fin 7) (4 : Fin 7) (1 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hC7_step 4 (by omega)).symm hadj_p.symm (hC7_step 5 (by omega)) (hC7_step 6 (by omega))
      · exact of_S116 (5 : Fin 7) (6 : Fin 7) (4 : Fin 7) (3 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hC7_step 4 (by omega)).symm hadj_p.symm (hC7_step 5 (by omega)) (hC7_step 6 (by omega))
    · -- S(1, 2, 5): at least one of the 5 pairs (1,4),(1,5),(1,6),(2,6),(3,6) is an edge!
      let S5 : Finset (Fin 7 × Fin 7) :=
        {((1 : Fin 7), (4 : Fin 7)), ((1 : Fin 7), (5 : Fin 7)), ((1 : Fin 7), (6 : Fin 7)),
         ((2 : Fin 7), (6 : Fin 7)), ((3 : Fin 7), (6 : Fin 7))}
      have hS5_card : S5.card = 5 := by decide
      have hex_e : ∃ p ∈ S5, H.Adj (C7 p.1).1 (C7 p.2).1 := by
        by_contra hno; push Not at hno
        have hle := hnonedges_le4 S5 (fun p hp => ⟨by
          simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide, hno p hp⟩)
        omega
      obtain ⟨p, hpS, hadj_p⟩ := hex_e
      -- Unified helper for S(1,2,5): center c0, 1-leg cz, 2-leg c0 - c1 - c2, 5-leg c0 - C7[0] - P[1..4]!
      have of_S125 : ∀ (c0 c1 c2 cz : Fin 7),
          c0.1 ≠ 0 → c1.1 ≠ 0 → c2.1 ≠ 0 → cz.1 ≠ 0 →
          c0 ≠ c1 → c0 ≠ c2 → c0 ≠ cz → c1 ≠ c2 → c1 ≠ cz → c2 ≠ cz →
          H.Adj (C7 c0).1 (C7 cz).1 → H.Adj (C7 c0).1 (C7 c1).1 →
          H.Adj (C7 c1).1 (C7 c2).1 → H.Adj (C7 c0).1 (C7 ⟨0, by omega⟩).1 →
          T.IsContained H := by
        intro c0 c1 c2 cz hc0 hc1 hc2 hcz h01 h02 h0z h12 h1z h2z h_z h_01 h_12 h_00
        let q₁ : Fin 2 → Fin (2 * k) := fun i => if i.1 = 0 then (C7 c0).1 else (C7 cz).1
        let q₂ : Fin 3 → Fin (2 * k) := fun j =>
          if j.1 = 0 then (C7 c0).1 else if j.1 = 1 then (C7 c1).1 else (C7 c2).1
        let q₃ : Fin 6 → Fin (2 * k) := fun l =>
          if l.1 = 0 then (C7 c0).1 else (P ⟨l.1 - 1, by omega⟩).1
        have hC_ne_P : ∀ (x : Fin 7) (y : Fin 6), x.1 ≠ 0 → (C7 x).1 ≠ (P y).1 := fun x y hx h => by
          by_cases hy0 : y.1 = 0
          · have : y = ⟨0, by omega⟩ := Fin.ext hy0
            rw [this, hP0, ← hC7_0] at h
            have := congrArg Fin.val (hC7.2.1 (Subtype.ext h)); dsimp at this; omega
          · exact hP_ne_C7 y x (by omega) (by omega) h.symm
        refine embed_spider_of_internal_in_L (by omega) (by omega) (by omega) hmk hk1 H L hL_deg T hT D q₁ q₂ q₃
          (fun i => by dsimp [q₁]; split_ifs <;> exact (C7 _).2)
          (fun j => by dsimp [q₂]; split_ifs <;> exact (C7 _).2)
          (fun l => by dsimp [q₃]; split_ifs <;> first | exact (C7 _).2 | exact (P _).2)
          ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · intro x y h; dsimp [q₁] at h; split_ifs at h with hx hy hy'
          · exact Fin.ext (by omega)
          · exact (h0z (hC7.2.1 (Subtype.ext h))).elim
          · exact (h0z (hC7.2.1 (Subtype.ext h.symm))).elim
          · exact Fin.ext (by omega)
        · intro x y h; dsimp [q₂] at h
          split_ifs at h with hx0 hy0 hy1 hx1 hy0' hy1'
          all_goals try exact Fin.ext (by omega)
          all_goals try exact (h01 (hC7.2.1 (Subtype.ext h))).elim
          all_goals try exact (h01 (hC7.2.1 (Subtype.ext h.symm))).elim
          all_goals try exact (h02 (hC7.2.1 (Subtype.ext h))).elim
          all_goals try exact (h02 (hC7.2.1 (Subtype.ext h.symm))).elim
          all_goals try exact (h12 (hC7.2.1 (Subtype.ext h))).elim
          all_goals try exact (h12 (hC7.2.1 (Subtype.ext h.symm))).elim
        · intro x y h; dsimp [q₃] at h; split_ifs at h with hx hy hy'
          · exact Fin.ext (by omega)
          · exact (hC_ne_P c0 _ hc0 h).elim
          · exact (hC_ne_P c0 _ hc0 h.symm).elim
          · have := congrArg Fin.val (hP_inj (Subtype.ext h)); dsimp at this; exact Fin.ext (by omega)
        · intro i j hi hj h; dsimp [q₁, q₂] at h
          simp only [show ¬ (i.1 = 0) by omega, show ¬ (j.1 = 0) by omega, ↓reduceIte] at h
          split_ifs at h with hj1
          · exact h1z (hC7.2.1 (Subtype.ext h.symm))
          · exact h2z (hC7.2.1 (Subtype.ext h.symm))
        · intro i l hi hl h; dsimp [q₁, q₃] at h
          simp only [show ¬ (i.1 = 0) by omega, show ¬ (l.1 = 0) by omega, ↓reduceIte] at h
          exact hC_ne_P cz _ hcz h
        · intro j l hj hl h; dsimp [q₂, q₃] at h
          simp only [show ¬ (j.1 = 0) by omega, show ¬ (l.1 = 0) by omega, ↓reduceIte] at h
          split_ifs at h with hj1
          · exact hC_ne_P c1 _ hc1 h
          · exact hC_ne_P c2 _ hc2 h
        · intro i; have hi0 : i.1 = 0 := by omega
          dsimp [q₁]; rw [if_pos hi0]; exact h_z
        · intro j; dsimp [q₂]
          by_cases hj0 : j.1 = 0
          · rw [if_pos hj0, if_pos (show j.1 + 1 = 1 by omega)]; exact h_01
          · have hj1 : j.1 = 1 := by omega
            rw [if_neg hj0, if_pos hj1, if_neg (show ¬ (j.1 + 1 = 1) by omega)]; exact h_12
        · intro l; dsimp [q₃]
          by_cases hl0 : l.1 = 0
          · rw [if_pos hl0]
            rw [show (⟨l.1, by omega⟩ : Fin 6) = ⟨0, by omega⟩ from Fin.ext hl0, hP0, ← hC7_0]
            exact h_00
          · rw [if_neg hl0]
            have hstep := hP_adj ⟨l.1 - 1, by omega⟩
            have harg : (P ⟨l.1, by omega⟩).1 = (P ⟨l.1 - 1 + 1, by omega⟩).1 :=
              congrArg (fun i => (P i).1) (Fin.ext (by dsimp; omega))
            rw [harg]; exact hstep
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · exact of_S125 (1 : Fin 7) (2 : Fin 7) (3 : Fin 7) (4 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hadj_p (hC7_step 1 (by omega)) (hC7_step 2 (by omega)) (hC7_step 0 (by omega)).symm
      · exact of_S125 (1 : Fin 7) (2 : Fin 7) (3 : Fin 7) (5 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hadj_p (hC7_step 1 (by omega)) (hC7_step 2 (by omega)) (hC7_step 0 (by omega)).symm
      · exact of_S125 (1 : Fin 7) (2 : Fin 7) (3 : Fin 7) (6 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hadj_p (hC7_step 1 (by omega)) (hC7_step 2 (by omega)) (hC7_step 0 (by omega)).symm
      · exact of_S125 (6 : Fin 7) (5 : Fin 7) (4 : Fin 7) (2 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hadj_p.symm (hC7_step 5 (by omega)).symm (hC7_step 4 (by omega)).symm (hC7_step 6 (by omega))
      · exact of_S125 (6 : Fin 7) (5 : Fin 7) (4 : Fin 7) (3 : Fin 7)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hadj_p.symm (hC7_step 5 (by omega)).symm (hC7_step 4 (by omega)).symm (hC7_step 6 (by omega))

/-! ### Part 3: Cycle chords, all 5 `m = 12, f = 9` spiders, `f = 8` caterpillars, and `m ≤ 11` -/

/-- A `c`-vertex graph (`c ≥ 6`) with a Hamiltonian cycle `C` and more than `2 * c` edges has a
    chord `G.Adj (C i) (C j)` of cycle-distance `3 ≤ (j - i) % c ≤ c / 2`. -/
lemma chord_ge3_of_dense_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : ℕ} (hc6 : 6 ≤ c) (hcard : Fintype.card V = c)
    (C : Fin c → V) (hC : Cycles.IsSimpleCycle G c C)
    (he : 2 * c < G.edgeSet.ncard) :
    ∃ (i j : Fin c), G.Adj (C i) (C j) ∧ 3 ≤ (j.1 + c - i.1) % c ∧ (j.1 + c - i.1) % c ≤ c / 2 := by
  have hC_bij : Function.Bijective C :=
    (Fintype.bijective_iff_injective_and_card C).mpr ⟨hC.2.1, by rw [Fintype.card_fin, hcard]⟩
  let eC : Fin c ≃ V := Equiv.ofBijective C hC_bij
  let shortEdges : Finset (Sym2 V) :=
    (Finset.univ.image (fun i : Fin c => s(C i, C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩))) ∪
    (Finset.univ.image (fun i : Fin c => s(C i, C ⟨(i.1 + 2) % c, Nat.mod_lt _ (by omega)⟩)))
  have hshort_card : shortEdges.card ≤ 2 * c := by
    calc shortEdges.card
        ≤ (Finset.univ.image (fun i : Fin c => s(C i, C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩))).card +
          (Finset.univ.image (fun i : Fin c => s(C i, C ⟨(i.1 + 2) % c, Nat.mod_lt _ (by omega)⟩))).card :=
            Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * c := by simp; omega
  have he_eq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  have he_fin : 2 * c < G.edgeFinset.card := by omega
  have hnot_sub : ¬ G.edgeFinset ⊆ shortEdges := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨e, heG, he_not⟩ := Finset.not_subset.mp hnot_sub
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    let i := eC.symm u
    let j := eC.symm v
    have hCi : C i = u := eC.apply_symm_apply u
    have hCj : C j = v := eC.apply_symm_apply v
    rw [← hCi, ← hCj] at huv he_not
    set d₁ := (j.1 + c - i.1) % c
    set d₂ := (i.1 + c - j.1) % c
    have hij_ne : i ≠ j := fun h => huv.ne (congrArg C h)
    have hd1_pos : 0 < d₁ := by
      change 0 < (j.1 + c - i.1) % c
      by_cases h : i.1 < j.1
      · rw [show j.1 + c - i.1 = (j.1 - i.1) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : j.1 < i.1 := by have := Fin.val_ne_of_ne hij_ne; omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_sum : d₁ + d₂ = c := by
      change (j.1 + c - i.1) % c + (i.1 + c - j.1) % c = c
      by_cases h : i.1 < j.1
      · rw [show j.1 + c - i.1 = (j.1 - i.1) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : j.1 < i.1 := by have := Fin.val_ne_of_ne hij_ne; omega
        rw [Nat.mod_eq_of_lt (by omega), show i.1 + c - j.1 = (i.1 - j.1) + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hd1_lt : d₁ < c := Nat.mod_lt _ (by omega)
    have hd2_pos : 0 < d₂ := by omega
    have hnot_d : ∀ (a b : Fin c) (t : ℕ), a ≠ b → (t = 1 ∨ t = 2) → (b.1 + c - a.1) % c = t →
        s(C a, C b) ∈ shortEdges := fun a b t hne ht hdt => by
      have hb_eq : b = ⟨(a.1 + t) % c, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        by_cases h : a.1 < b.1
        · rw [show b.1 + c - a.1 = (b.1 - a.1) + c by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hdt
          rw [show a.1 + t = b.1 by omega, Nat.mod_eq_of_lt b.2]
        · have hlt : b.1 < a.1 := by have := Fin.val_ne_of_ne hne; omega
          rw [Nat.mod_eq_of_lt (by omega)] at hdt
          rw [show a.1 + t = b.1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      rw [hb_eq]
      rcases ht with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hd1_ge3 : 3 ≤ d₁ := by
      by_contra hlt; exact he_not (hnot_d i j d₁ hij_ne (by omega) rfl)
    have hd2_ge3 : 3 ≤ d₂ := by
      by_contra hlt
      have hmem := hnot_d j i d₂ hij_ne.symm (by omega) rfl
      rw [Sym2.eq_swap] at hmem; exact he_not hmem
    by_cases hle : d₁ ≤ c / 2
    · exact ⟨i, j, huv, hd1_ge3, hle⟩
    · exact ⟨j, i, huv.symm, hd2_ge3, by omega⟩

/-- On a 12-vertex Hamiltonian cycle `C` with `> 30` edges, there is a non-diagonal chord of
    cycle-distance `3 ≤ δ ≤ 5`. -/
lemma chord_3_to_5_of_C12 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 12)
    (C : Fin 12 → V) (hC : Cycles.IsSimpleCycle G 12 C)
    (he : 30 < G.edgeSet.ncard) :
    ∃ (i j : Fin 12), G.Adj (C i) (C j) ∧ 3 ≤ (j.1 + 12 - i.1) % 12 ∧ (j.1 + 12 - i.1) % 12 ≤ 5 := by
  have hC_bij : Function.Bijective C :=
    (Fintype.bijective_iff_injective_and_card C).mpr ⟨hC.2.1, by rw [Fintype.card_fin, hcard]⟩
  let eC : Fin 12 ≃ V := Equiv.ofBijective C hC_bij
  let shortEdges : Finset (Sym2 V) :=
    ((Finset.univ.image (fun i : Fin 12 => s(C i, C ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩))) ∪
     (Finset.univ.image (fun i : Fin 12 => s(C i, C ⟨(i.1 + 2) % 12, Nat.mod_lt _ (by omega)⟩)))) ∪
    (Finset.univ.image (fun i : Fin 6 => s(C ⟨i.1, by omega⟩, C ⟨i.1 + 6, by omega⟩)))
  have hshort_card : shortEdges.card ≤ 30 := by
    calc shortEdges.card
        ≤ ((Finset.univ.image (fun i : Fin 12 => s(C i, C ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩))) ∪
           (Finset.univ.image (fun i : Fin 12 => s(C i, C ⟨(i.1 + 2) % 12, Nat.mod_lt _ (by omega)⟩)))).card +
          (Finset.univ.image (fun i : Fin 6 => s(C ⟨i.1, by omega⟩, C ⟨i.1 + 6, by omega⟩))).card :=
            Finset.card_union_le _ _
      _ ≤ (Finset.univ.image (fun i : Fin 12 => s(C i, C ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩))).card +
          (Finset.univ.image (fun i : Fin 12 => s(C i, C ⟨(i.1 + 2) % 12, Nat.mod_lt _ (by omega)⟩))).card +
          (Finset.univ.image (fun i : Fin 6 => s(C ⟨i.1, by omega⟩, C ⟨i.1 + 6, by omega⟩))).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 12 + 12 + 6 := by
            have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 12)))
              (f := fun i : Fin 12 => s(C i, C ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩))
            have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 12)))
              (f := fun i : Fin 12 => s(C i, C ⟨(i.1 + 2) % 12, Nat.mod_lt _ (by omega)⟩))
            have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 6)))
              (f := fun i : Fin 6 => s(C ⟨i.1, by omega⟩, C ⟨i.1 + 6, by omega⟩))
            simp only [Finset.card_univ, Fintype.card_fin] at h1 h2 h3; omega
      _ = 30 := by omega
  have he_eq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  have he_fin : 30 < G.edgeFinset.card := by omega
  have hnot_sub : ¬ G.edgeFinset ⊆ shortEdges := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨e, heG, he_not⟩ := Finset.not_subset.mp hnot_sub
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    let i := eC.symm u
    let j := eC.symm v
    have hCi : C i = u := eC.apply_symm_apply u
    have hCj : C j = v := eC.apply_symm_apply v
    rw [← hCi, ← hCj] at huv he_not
    set d₁ := (j.1 + 12 - i.1) % 12
    set d₂ := (i.1 + 12 - j.1) % 12
    have hij_ne : i ≠ j := fun h => huv.ne (congrArg C h)
    have hd1_pos : 0 < d₁ := by
      change 0 < (j.1 + 12 - i.1) % 12
      by_cases h : i.1 < j.1
      · rw [show j.1 + 12 - i.1 = (j.1 - i.1) + 12 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : j.1 < i.1 := by have := Fin.val_ne_of_ne hij_ne; omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_sum : d₁ + d₂ = 12 := by
      change (j.1 + 12 - i.1) % 12 + (i.1 + 12 - j.1) % 12 = 12
      by_cases h : i.1 < j.1
      · rw [show j.1 + 12 - i.1 = (j.1 - i.1) + 12 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : j.1 < i.1 := by have := Fin.val_ne_of_ne hij_ne; omega
        rw [Nat.mod_eq_of_lt (by omega), show i.1 + 12 - j.1 = (i.1 - j.1) + 12 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hd1_lt : d₁ < 12 := Nat.mod_lt _ (by omega)
    have hd2_pos : 0 < d₂ := by omega
    have hnot_d : ∀ (a b : Fin 12) (t : ℕ), a ≠ b → (t = 1 ∨ t = 2) → (b.1 + 12 - a.1) % 12 = t →
        s(C a, C b) ∈ shortEdges := fun a b t hne ht hdt => by
      have hb_eq : b = ⟨(a.1 + t) % 12, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        by_cases h : a.1 < b.1
        · rw [show b.1 + 12 - a.1 = (b.1 - a.1) + 12 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hdt
          rw [show a.1 + t = b.1 by omega, Nat.mod_eq_of_lt b.2]
        · have hlt : b.1 < a.1 := by have := Fin.val_ne_of_ne hne; omega
          rw [Nat.mod_eq_of_lt (by omega)] at hdt
          rw [show a.1 + t = b.1 + 12 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      rw [hb_eq]
      rcases ht with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    have hd1_ge3 : 3 ≤ d₁ := by
      by_contra hlt; exact he_not (hnot_d i j d₁ hij_ne (by omega) rfl)
    have hd2_ge3 : 3 ≤ d₂ := by
      by_contra hlt
      have hmem := hnot_d j i d₂ hij_ne.symm (by omega) rfl
      rw [Sym2.eq_swap] at hmem; exact he_not hmem
    have hd1_ne6 : d₁ ≠ 6 := by
      intro hd6
      have hmem : s(C i, C j) ∈ shortEdges := by
        by_cases hi6 : i.1 < 6
        · have hj_eq : j = ⟨i.1 + 6, by omega⟩ := by
            apply Fin.ext; dsimp
            change (j.1 + 12 - i.1) % 12 = 6 at hd6
            by_cases h : i.1 < j.1
            · rw [show j.1 + 12 - i.1 = (j.1 - i.1) + 12 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hd6; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hd6; omega
          rw [hj_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem
            (fun a : Fin 6 => s(C ⟨a.1, by omega⟩, C ⟨a.1 + 6, by omega⟩)) (Finset.mem_univ ⟨i.1, hi6⟩))
        · have hj6 : j.1 < 6 := by
            change (j.1 + 12 - i.1) % 12 = 6 at hd6
            by_cases h : i.1 < j.1
            · rw [show j.1 + 12 - i.1 = (j.1 - i.1) + 12 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hd6; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hd6; omega
          have hi_eq : i = ⟨j.1 + 6, by omega⟩ := by
            apply Fin.ext; dsimp
            change (j.1 + 12 - i.1) % 12 = 6 at hd6
            rw [Nat.mod_eq_of_lt (by omega)] at hd6; omega
          rw [Sym2.eq_swap, hi_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem
            (fun a : Fin 6 => s(C ⟨a.1, by omega⟩, C ⟨a.1 + 6, by omega⟩)) (Finset.mem_univ ⟨j.1, hj6⟩))
      exact he_not hmem
    by_cases hle : d₁ ≤ 5
    · exact ⟨i, j, huv, hd1_ge3, hle⟩
    · exact ⟨j, i, huv.symm, hd2_ge3, by omega⟩

/-- A chord `G.Adj (C i) (C j)` of cycle-distance `δ = (j - i) % c` (`2 ≤ δ ≤ c - 2`) on a
    `c`-cycle `C` produces a simple cycle of length `c - δ + 1`. -/
lemma cycle_of_chord_arc {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (C : Fin c → V) (hC : Cycles.IsSimpleCycle G c C)
    (i j : Fin c) (hadj : G.Adj (C i) (C j))
    (hδ2 : 2 ≤ (j.1 + c - i.1) % c) (hδhi : (j.1 + c - i.1) % c ≤ c - 2) :
    ∃ C' : Fin (c - (j.1 + c - i.1) % c + 1) → V,
      Cycles.IsSimpleCycle G (c - (j.1 + c - i.1) % c + 1) C' := by
  set δ := (j.1 + c - i.1) % c
  have hc_pos : 0 < c := by have := hC.1; omega
  have hj_mod : (i.1 + δ) % c = j.1 := by
    by_cases h : i.1 ≤ j.1
    · have hδ : δ = j.1 - i.1 := by
        change (j.1 + c - i.1) % c = j.1 - i.1
        rw [show j.1 + c - i.1 = (j.1 - i.1) + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [hδ, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
    · have hδ : δ = j.1 + c - i.1 := by
        change (j.1 + c - i.1) % c = j.1 + c - i.1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hδ, show i.1 + (j.1 + c - i.1) = j.1 + c by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2]
  set c' := c - δ + 1
  let C' : Fin c' → V := fun t => C ⟨(j.1 + t.1) % c, Nat.mod_lt _ hc_pos⟩
  refine ⟨C', by omega, ?_, ?_⟩
  · intro a b hab
    have heq := congrArg Fin.val (hC.2.1 hab); dsimp at heq
    have h1 : (j.1 + a.1) % c = (j.1 + b.1) % c := heq
    by_cases ha : j.1 + a.1 < c <;> by_cases hb : j.1 + b.1 < c
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h1
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact Fin.ext (by omega)
  · intro t
    dsimp only [C']
    by_cases hlast : t.1 + 1 < c'
    · have hstep := hC.2.2 ⟨(j.1 + t.1) % c, Nat.mod_lt _ hc_pos⟩
      have hidx : ((j.1 + t.1) % c + 1) % c = (j.1 + (t.1 + 1) % c') % c := by
        rw [Nat.mod_eq_of_lt hlast, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      convert hstep using 2; exact Fin.ext hidx.symm
    · have ht_eq : t.1 = c - δ := by omega
      have hmod0 : (t.1 + 1) % c' = 0 := by
        rw [show t.1 + 1 = c' by omega, Nat.mod_self]
      have hlast_eq : (j.1 + t.1) % c = i.1 := by
        rw [ht_eq, ← hj_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.1 + δ + (c - δ) = i.1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hfin1 : (⟨(j.1 + t.1) % c, Nat.mod_lt _ hc_pos⟩ : Fin c) = i := Fin.ext hlast_eq
      have hfin2 : (⟨(j.1 + (t.1 + 1) % c') % c, Nat.mod_lt _ hc_pos⟩ : Fin c) = j := by
        apply Fin.ext; dsimp; rw [hmod0, Nat.add_zero, Nat.mod_eq_of_lt j.2]
      rw [hfin1, hfin2]
      exact hadj

/-- On a `c`-cycle (`c ∈ {10, 11}`) in `H[L]` with a chord of distance `δ ∈ {4, 5}` (for `c = 10`)
    or `δ = 5` (for `c = 11`), both `T(3, 3, 5)` and `T(3, 4, 4)` embed into `H`. -/
lemma embed_m12_spider3_of_cycle_chord {k m b d c : ℕ}
    (hb3 : 3 ≤ b) (hbd : b ≤ d) (hsum8 : b + d = 8) (hmk : m ≤ k) (hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T 3 b d)
    (_hc_range : c = 10 ∨ c = 11)
    (C : Fin c → (L : Set (Fin (2 * k)))) (hC : Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * k)))) c C)
    (i j : Fin c) (hadj : (H.induce (L : Set (Fin (2 * k)))).Adj (C i) (C j))
    (hδ : (c = 10 ∧ ((j.1 + c - i.1) % c = 4 ∨ (j.1 + c - i.1) % c = 5)) ∨
          (c = 11 ∧ (j.1 + c - i.1) % c = 5)) :
    T.IsContained H := by
  have hc_pos : 0 < c := by omega
  set δ := (j.1 + c - i.1) % c
  let shift : ℕ → Fin c := fun t => ⟨(i.1 + t) % c, Nat.mod_lt _ hc_pos⟩
  have hshift_inj : ∀ t₁ t₂ : ℕ, t₁ < c → t₂ < c → shift t₁ = shift t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ h
    have hv := congrArg Fin.val h; dsimp [shift] at hv
    by_cases h1 : i.1 + t₁ < c <;> by_cases h2 : i.1 + t₂ < c
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hshift_step : ∀ t : ℕ, (H.induce (L : Set (Fin (2 * k)))).Adj (C (shift t)) (C (shift (t + 1))) := fun t => by
    have hstep := hC.2.2 (shift t)
    have hidx : ((i.1 + t) % c + 1) % c = (i.1 + (t + 1)) % c := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    convert hstep using 2; exact Fin.ext hidx.symm
  have hshift_0 : shift 0 = i := Fin.ext (by dsimp [shift]; exact Nat.mod_eq_of_lt i.2)
  have hshift_δ : shift δ = j := by
    apply Fin.ext; dsimp [shift]
    by_cases h : i.1 ≤ j.1
    · have hδv : δ = j.1 - i.1 := by
        change (j.1 + c - i.1) % c = j.1 - i.1
        rw [show j.1 + c - i.1 = (j.1 - i.1) + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hδv, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
    · have hδv : δ = j.1 + c - i.1 := by
        change (j.1 + c - i.1) % c = j.1 + c - i.1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hδv, show i.1 + (j.1 + c - i.1) = j.1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hchord : (H.induce (L : Set (Fin (2 * k)))).Adj (C (shift 0)) (C (shift δ)) := by
    rw [hshift_0, hshift_δ]; exact hadj
  have hshift_c : shift c = shift 0 := Fin.ext (by dsimp [shift]; rw [Nat.add_mod_right])
  have of_offsets : ∀ (f1 : Fin 3 → ℕ) (f2 : Fin b → ℕ) (f3 : Fin d → ℕ),
      (∀ t, f1 t < c) → (∀ t, f2 t < c) → (∀ t, f3 t < c) →
      f1 ⟨0, by omega⟩ = 0 → f2 ⟨0, by omega⟩ = 0 → f3 ⟨0, by omega⟩ = 0 →
      Function.Injective f1 → Function.Injective f2 → Function.Injective f3 →
      (∀ t₁ t₂, 0 < t₁.1 → 0 < t₂.1 → f1 t₁ ≠ f2 t₂) →
      (∀ t₁ t₂, 0 < t₁.1 → 0 < t₂.1 → f1 t₁ ≠ f3 t₂) →
      (∀ t₁ t₂, 0 < t₁.1 → 0 < t₂.1 → f2 t₁ ≠ f3 t₂) →
      (∀ t : Fin 2, (H.induce (L : Set (Fin (2 * k)))).Adj (C (shift (f1 ⟨t.1, by omega⟩))) (C (shift (f1 ⟨t.1 + 1, by omega⟩)))) →
      (∀ t : Fin (b - 1), (H.induce (L : Set (Fin (2 * k)))).Adj (C (shift (f2 ⟨t.1, by omega⟩))) (C (shift (f2 ⟨t.1 + 1, by omega⟩)))) →
      (∀ t : Fin (d - 1), (H.induce (L : Set (Fin (2 * k)))).Adj (C (shift (f3 ⟨t.1, by omega⟩))) (C (shift (f3 ⟨t.1 + 1, by omega⟩)))) →
      T.IsContained H := by
    intro f1 f2 f3 hf1b hf2b hf3b hf10 hf20 hf30 hf1i hf2i hf3i hd12 hd13 hd23 ha1 ha2 ha3
    exact embed_spider_of_internal_in_L (by omega) (by omega) (by omega) hmk hk1 H L hL_deg T hT D
      (fun t => (C (shift (f1 t))).1) (fun t => (C (shift (f2 t))).1) (fun t => (C (shift (f3 t))).1)
      (fun t => (C (shift (f1 t))).2) (fun t => (C (shift (f2 t))).2) (fun t => (C (shift (f3 t))).2)
      (fun x y h => hf1i (hshift_inj _ _ (hf1b x) (hf1b y) (hC.2.1 (Subtype.ext h))))
      (fun x y h => hf2i (hshift_inj _ _ (hf2b x) (hf2b y) (hC.2.1 (Subtype.ext h))))
      (fun x y h => hf3i (hshift_inj _ _ (hf3b x) (hf3b y) (hC.2.1 (Subtype.ext h))))
      (by rw [hf10, hf20]) (by rw [hf10, hf30])
      (fun x y hx hy h => hd12 x y hx hy (hshift_inj _ _ (hf1b x) (hf2b y) (hC.2.1 (Subtype.ext h))))
      (fun x y hx hy h => hd13 x y hx hy (hshift_inj _ _ (hf1b x) (hf3b y) (hC.2.1 (Subtype.ext h))))
      (fun x y hx hy h => hd23 x y hx hy (hshift_inj _ _ (hf2b x) (hf3b y) (hC.2.1 (Subtype.ext h))))
      ha1 ha2 ha3
  have hb_cases : (b = 3 ∧ d = 5) ∨ (b = 4 ∧ d = 4) := by omega
  rcases hb_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hδ_ge4 : 4 ≤ δ := by rcases hδ with ⟨_, h | h⟩ | ⟨_, h⟩ <;> omega
    have hδ_le5 : δ ≤ 5 := by rcases hδ with ⟨_, h | h⟩ | ⟨_, h⟩ <;> omega
    refine of_offsets
      (fun t => t.1)
      (fun t => if t.1 = 0 then 0 else if t.1 = 1 then δ else δ - 1)
      (fun t => if t.1 = 0 then 0 else c - t.1)
      (fun t => by omega)
      (fun t => by split_ifs <;> omega)
      (fun t => by split_ifs <;> omega)
      rfl rfl rfl
      (fun x y h => Fin.ext h)
      (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
      (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
      (fun x y hx hy h => by split_ifs at h <;> omega)
      (fun x y hx hy h => by split_ifs at h <;> omega)
      (fun x y hx hy h => by split_ifs at h <;> omega)
      (fun t => hshift_step t.1)
      (fun t => by
        by_cases ht0 : t.1 = 0
        · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]; exact hchord
        · have ht1 : t.1 = 1 := by omega
          simp only [ht1, one_ne_zero, ↓reduceIte, show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 = 1) by omega]
          have h := (hshift_step (δ - 1)).symm
          rwa [show δ - 1 + 1 = δ by omega] at h)
      (fun t => by
        by_cases ht0 : t.1 = 0
        · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]
          have h := (hshift_step (c - 1)).symm
          rwa [show c - 1 + 1 = c by omega, hshift_c] at h
        · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
          have h := (hshift_step (c - (t.1 + 1))).symm
          rwa [show c - (t.1 + 1) + 1 = c - t.1 by omega] at h)
  · rcases hδ with ⟨hc10, hδ4 | hδ5⟩ | ⟨hc11, hδ5⟩
    · refine of_offsets
        (fun t => t.1)
        (fun t => if t.1 = 0 then 0 else t.1 + 3)
        (fun t => if t.1 = 0 then 0 else c - t.1)
        (fun t => by omega)
        (fun t => by split_ifs <;> omega)
        (fun t => by split_ifs <;> omega)
        rfl rfl rfl
        (fun x y h => Fin.ext h)
        (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
        (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun t => hshift_step t.1)
        (fun t => by
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]; simpa [hδ4] using hchord
          · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
            have h := hshift_step (t.1 + 3)
            rwa [show t.1 + 3 + 1 = t.1 + 1 + 3 by omega] at h)
        (fun t => by
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]
            have h := (hshift_step (c - 1)).symm
            rwa [show c - 1 + 1 = c by omega, hshift_c] at h
          · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
            have h := (hshift_step (c - (t.1 + 1))).symm
            rwa [show c - (t.1 + 1) + 1 = c - t.1 by omega] at h)
    · refine of_offsets
        (fun t => t.1)
        (fun t => if t.1 = 0 then 0 else 6 - t.1)
        (fun t => if t.1 = 0 then 0 else c - t.1)
        (fun t => by omega)
        (fun t => by split_ifs <;> omega)
        (fun t => by split_ifs <;> omega)
        rfl rfl rfl
        (fun x y h => Fin.ext h)
        (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
        (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun t => hshift_step t.1)
        (fun t => by
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]; simpa [hδ5] using hchord
          · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
            have h := (hshift_step (6 - (t.1 + 1))).symm
            rwa [show 6 - (t.1 + 1) + 1 = 6 - t.1 by omega] at h)
        (fun t => by
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]
            have h := (hshift_step (c - 1)).symm
            rwa [show c - 1 + 1 = c by omega, hshift_c] at h
          · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
            have h := (hshift_step (c - (t.1 + 1))).symm
            rwa [show c - (t.1 + 1) + 1 = c - t.1 by omega] at h)
    · refine of_offsets
        (fun t => t.1)
        (fun t => if t.1 = 0 then 0 else 6 - t.1)
        (fun t => if t.1 = 0 then 0 else c - t.1)
        (fun t => by omega)
        (fun t => by split_ifs <;> omega)
        (fun t => by split_ifs <;> omega)
        rfl rfl rfl
        (fun x y h => Fin.ext h)
        (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
        (fun x y h => by dsimp at h; split_ifs at h <;> exact Fin.ext (by omega))
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun x y hx hy h => by split_ifs at h <;> omega)
        (fun t => hshift_step t.1)
        (fun t => by
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]; simpa [hδ5] using hchord
          · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
            have h := (hshift_step (6 - (t.1 + 1))).symm
            rwa [show 6 - (t.1 + 1) + 1 = 6 - t.1 by omega] at h)
        (fun t => by
          by_cases ht0 : t.1 = 0
          · simp only [ht0, ↓reduceIte, zero_add, one_ne_zero]
            have h := (hshift_step (c - 1)).symm
            rwa [show c - 1 + 1 = c by omega, hshift_c] at h
          · simp only [ht0, ↓reduceIte, show ¬ (t.1 + 1 = 0) by omega]
            have h := (hshift_step (c - (t.1 + 1))).symm
            rwa [show c - (t.1 + 1) + 1 = c - t.1 by omega] at h)

/-- If a tree `T` of order `m` has `K = {v | 2 ≤ deg v}` with `|K| ≥ 3` and `m - |K| < |K| - 1`,
    then both sides of any bipartition contain at least `2` vertices of `K`. -/
lemma bipartition_internal_ge2 {m : ℕ} (T : SimpleGraph (Fin m)) (_hT : T.IsTree)
    (K : Finset (Fin m)) (hK_eq : K = Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v))
    (hK_ge : 3 ≤ K.card) (hnot_star : m - K.card < K.card - 1)
    (side : Fin m → Bool) (hbip : ∀ u v, T.Adj u v → side u ≠ side v) (b : Bool) :
    2 ≤ (K.filter (fun u => side u = b)).card := by
  by_contra hlt
  have hle1 : (K.filter (fun u => side u = b)).card ≤ 1 := by omega
  have hK_other : K.card - 1 ≤ (K.filter (fun u => side u = !b)).card := by
    have hdisj : Disjoint (K.filter (fun u => side u = b)) (K.filter (fun u => side u = !b)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      cases b <;> simp_all
    have hunion : K.filter (fun u => side u = b) ∪ K.filter (fun u => side u = !b) = K := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; cases hsb : side x <;> cases b <;> simp_all
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this; omega
  have hex_leaf : ∀ u ∈ K.filter (fun u => side u = !b), ∃ w : Fin m, w ∉ K ∧ T.Adj u w := by
    intro u hu
    have huK : u ∈ K := (Finset.mem_filter.mp hu).1
    have hus : side u = !b := (Finset.mem_filter.mp hu).2
    have hdeg2 : 2 ≤ (T.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have hu' : u ∈ Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v) := hK_eq ▸ huK
      exact (Finset.mem_filter.mp hu').2
    have hsub_K : T.neighborFinset u ∩ K ⊆ K.filter (fun v => side v = b) := by
      intro v hv
      have huv : T.Adj u v := (SimpleGraph.mem_neighborFinset T u v).mp (Finset.mem_inter.mp hv).1
      have hvK : v ∈ K := (Finset.mem_inter.mp hv).2
      refine Finset.mem_filter.mpr ⟨hvK, ?_⟩
      have hne := hbip u v huv
      rw [hus] at hne
      cases b <;> cases hsv : side v <;> simp_all
    have hle_inter : (T.neighborFinset u ∩ K).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub_K) hle1
    have hsplit := Finset.card_sdiff_add_card_inter (T.neighborFinset u) K
    have hpos : 0 < (T.neighborFinset u \ K).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_sdiff.mp hw).2, (SimpleGraph.mem_neighborFinset T u w).mp (Finset.mem_sdiff.mp hw).1⟩
  let S_other := K.filter (fun u => side u = !b)
  let f : Fin m → Fin m := fun u => if h : u ∈ S_other then (hex_leaf u h).choose else u
  have hf_mem : ∀ u ∈ S_other, f u ∈ Finset.univ \ K := fun u hu => by
    simp only [f, dif_pos hu, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact (hex_leaf u hu).choose_spec.1
  have hf_inj : Set.InjOn f S_other := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (hex_leaf u₁ hu₁).choose_spec
    have h2 := (hex_leaf u₂ hu₂).choose_spec
    have heq' : (hex_leaf u₁ hu₁).choose = (hex_leaf u₂ hu₂).choose := by
      dsimp only [f] at heq; rw [dif_pos (Finset.mem_coe.mp hu₁), dif_pos (Finset.mem_coe.mp hu₂)] at heq; exact heq
    set w := (hex_leaf u₁ hu₁).choose
    have hw_notK : w ∉ K := h1.1
    have hw_deg1 : T.degree w ≤ 1 := by
      rw [hK_eq] at hw_notK; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw_notK; omega
    have hu1_mem : u₁ ∈ T.neighborFinset w := (SimpleGraph.mem_neighborFinset T w u₁).mpr h1.2.symm
    have hu2_mem : u₂ ∈ T.neighborFinset w := (SimpleGraph.mem_neighborFinset T w u₂).mpr (by rw [heq']; exact h2.2.symm)
    by_contra hne
    have hpair : ({u₁, u₂} : Finset (Fin m)) ⊆ T.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hpair
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  have hcard_le : (K.filter (fun u => side u = !b)).card ≤ (Finset.univ \ K).card := by
    have := Finset.card_le_card (show S_other.image f ⊆ Finset.univ \ K by
      intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact hf_mem u hu)
    rwa [Finset.card_image_of_injOn hf_inj] at this
  have hsdiff : (Finset.univ \ K).card = m - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact count of even/odd positive indices on `Fin (r + 1)`. -/
private lemma card_pos_even_odd (r : ℕ) :
    (Finset.univ.filter (fun t : Fin (r + 1) => 0 < t.1 ∧ Even t.1)).card = r / 2 ∧
    (Finset.univ.filter (fun t : Fin (r + 1) => 0 < t.1 ∧ ¬ Even t.1)).card = (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : ∀ P : ℕ → Prop, [DecidablePred P] →
        (Finset.univ.filter (fun t : Fin (r + 2) => 0 < t.1 ∧ P t.1)).card =
        (Finset.univ.filter (fun t : Fin (r + 1) => 0 < t.1 ∧ P t.1)).card +
        if P (r + 1) then 1 else 0 := by
      intro P _
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      simp
    have hE := hsplit Even
    have hO := hsplit (fun x => ¬ Even x)
    constructor
    · rw [hE, ih.1]
      by_cases he : Even (r + 1)
      · rw [if_pos he]; obtain ⟨t, ht⟩ := he; omega
      · rw [if_neg he]; have hodd : Odd (r + 1) := Nat.not_even_iff_odd.mp he; obtain ⟨t, ht⟩ := hodd; omega
    · rw [hO, ih.2]
      by_cases he : Even (r + 1)
      · rw [if_neg (not_not.mpr he)]; obtain ⟨t, ht⟩ := he; omega
      · rw [if_pos he]; have hodd : Odd (r + 1) := Nat.not_even_iff_odd.mp he; obtain ⟨t, ht⟩ := hodd; omega

/-- Bipartite peeling lower bound for any 3-leaf spider `T(a, b, d)` with `2 ≤ a ≤ b ≤ d`
    and `m ∈ {11, 12}` in a normalized `T`-free host `(H, L)` with `L.card = 12`:
    - When `m = 12`: `e(H[L]) ≥ 32` (`64 ≤ 2 * e(H[L])`).
    - When `m = 11`: `e(H[L]) ≥ 36` (`72 ≤ 2 * e(H[L])`). -/
lemma spider_ge2_bipartite_eL_lower {k m a b d : ℕ}
    (hk12 : k = 12) (ha2 : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hm_range : m = 11 ∨ m = 12)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (hnotH : ¬ T.IsContained H) :
    (if m = 12 then 64 else 72) ≤ 2 * (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard := by
  have hm_eq : m = a + b + d + 1 := D.hm.symm
  have hmk : m ≤ k := by omega
  obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
  let root := D.p₁ ⟨0, by omega⟩
  let l₁ := D.p₁ ⟨a, by omega⟩
  let l₂ := D.p₂ ⟨b, by omega⟩
  let l₃ := D.p₃ ⟨d, by omega⟩
  have h12 : l₁ ≠ l₂ := D.hdisj₁₂ ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h13 : l₁ ≠ l₃ := D.hdisj₁₃ ⟨a, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h23 : l₂ ≠ l₃ := D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hdeg1 : T.degree l₁ = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨D.p₁ ⟨a - 1, by omega⟩, by
        have h := (D.hp₁.2 ⟨a - 1, by omega⟩).symm
        convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₁_unique_adj hT⟩
  have hdeg2 : T.degree l₂ = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨D.p₂ ⟨b - 1, by omega⟩, by
        have h := (D.hp₂.2 ⟨b - 1, by omega⟩).symm
        convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₂_unique_adj hT⟩
  have hdeg3 : T.degree l₃ = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨D.p₃ ⟨d - 1, by omega⟩, by
        have h := (D.hp₃.2 ⟨d - 1, by omega⟩).symm
        convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₃_unique_adj hT⟩
  let cntF := ({l₁, l₂, l₃} : Finset (Fin m)).filter (fun w => side0 w = false)
  let side : Fin m → Bool := if 2 ≤ cntF.card then side0 else fun x => !(side0 x)
  have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
    dsimp only [side]; split_ifs
    · exact hbip0 u v huv
    · have h := hbip0 u v huv; cases side0 u <;> cases side0 v <;> simp_all
  let R_B : Finset (Fin m) := ({l₁, l₂, l₃} : Finset (Fin m)).filter (fun w => side w = false)
  have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => (Finset.mem_filter.mp hw).2
  have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
    have hmem := (Finset.mem_filter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> assumption
  have hRB_ge2 : 2 ≤ R_B.card := by
    dsimp only [R_B, side]
    split_ifs with h
    · exact h
    · have hcard3 : ({l₁, l₂, l₃} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hpart : cntF.card + (({l₁, l₂, l₃} : Finset (Fin m)).filter (fun w => (!side0 w) = false)).card = 3 := by
        have hdisj : Disjoint cntF (({l₁, l₂, l₃} : Finset (Fin m)).filter (fun w => (!side0 w) = false)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
          cases side0 x <;> simp_all
        have hun : cntF ∪ ({l₁, l₂, l₃} : Finset (Fin m)).filter (fun w => (!side0 w) = false) = {l₁, l₂, l₃} := by
          ext x; simp only [cntF, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx; cases side0 x <;> simp [hx]
        rw [← Finset.card_union_of_disjoint hdisj, hun, hcard3]
      change 2 ≤ (({l₁, l₂, l₃} : Finset (Fin m)).filter (fun w => (!side0 w) = false)).card
      omega
  have hparity : ∀ (r : ℕ) (q : Fin (r + 1) → Fin m), Paths.IsSimplePath T r q →
      q ⟨0, by omega⟩ = root →
      ∀ t : Fin (r + 1), side (q t) = if Even t.1 then side root else !(side root) := by
    intro r q hq hq0 t
    induction t using Fin.induction with
    | zero =>
      have h0 : (0 : Fin (r + 1)) = ⟨0, by omega⟩ := rfl
      rw [h0, hq0]; simp
    | succ s ih =>
      have hne := hbip _ _ (hq.2 s)
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      have hev : Even (s.1 + 1) ↔ ¬ Even s.1 := by simp [Nat.even_add_one]
      by_cases hs : Even s.1
      · rw [if_pos hs] at ih; rw [if_neg (by simpa [hev] using hs)]
        cases h0 : side root <;> cases h1 : side (q s.succ) <;> simp_all
      · rw [if_neg hs] at ih; rw [if_pos (by simpa [hev] using hs)]
        cases h0 : side root <;> cases h1 : side (q s.succ) <;> simp_all
  -- Exact sizes of `same` and `opp` color classes:
  have hsame_card : (Finset.univ.filter (fun u : Fin m => side u = side root)).card =
      1 + a / 2 + b / 2 + d / 2 := by
    let S0 : Finset (Fin m) := {root}
    let S1 : Finset (Fin m) := (Finset.univ.filter (fun t : Fin (a + 1) => 0 < t.1 ∧ Even t.1)).image D.p₁
    let S2 : Finset (Fin m) := (Finset.univ.filter (fun t : Fin (b + 1) => 0 < t.1 ∧ Even t.1)).image D.p₂
    let S3 : Finset (Fin m) := (Finset.univ.filter (fun t : Fin (d + 1) => 0 < t.1 ∧ Even t.1)).image D.p₃
    have heq : Finset.univ.filter (fun u : Fin m => side u = side root) = S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
      ext u; simp only [S0, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hu
        rcases D.cover u with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
        · by_cases hi0 : i.1 = 0
          · left; exact congrArg D.p₁ (Fin.ext hi0)
          · right; left; refine ⟨i, ⟨by omega, ?_⟩, rfl⟩
            have hp := hparity a D.p₁ D.hp₁ rfl i
            by_contra hne; rw [if_neg hne] at hp; rw [hp] at hu; cases side root <;> simp_all
        · right; right; left; refine ⟨j, ⟨hj, ?_⟩, rfl⟩
          have hp := hparity b D.p₂ D.hp₂ D.hroot₁₂.symm j
          by_contra hne; rw [if_neg hne] at hp; rw [hp] at hu; cases side root <;> simp_all
        · right; right; right; refine ⟨l, ⟨hl, ?_⟩, rfl⟩
          have hp := hparity d D.p₃ D.hp₃ D.hroot₁₃.symm l
          by_contra hne; rw [if_neg hne] at hp; rw [hp] at hu; cases side root <;> simp_all
      · rintro (rfl | ⟨i, ⟨_, he⟩, rfl⟩ | ⟨j, ⟨_, he⟩, rfl⟩ | ⟨l, ⟨_, he⟩, rfl⟩)
        · rfl
        · rw [hparity a D.p₁ D.hp₁ rfl i, if_pos he]
        · rw [hparity b D.p₂ D.hp₂ D.hroot₁₂.symm j, if_pos he]
        · rw [hparity d D.p₃ D.hp₃ D.hroot₁₃.symm l, if_pos he]
    have hd23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h2
      exact D.hdisj₂₃ j l (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hl).2.1 he.symm
    have hd123 : Disjoint S1 (S2 ∪ S3) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      rcases Finset.mem_union.mp h2 with h2 | h3
      · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h2
        exact D.hdisj₁₂ i j (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 he.symm
      · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h3
        exact D.hdisj₁₃ i l (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hl).2.1 he.symm
    have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ S3)) := by
      rw [Finset.disjoint_left]; intro x h0 h123
      rw [Finset.mem_singleton.mp h0] at h123
      rcases Finset.mem_union.mp h123 with h1 | h23'
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h1
        have := congrArg Fin.val (D.hp₁.1 he); dsimp at this; have := (Finset.mem_filter.mp hi).2.1; omega
      · rcases Finset.mem_union.mp h23' with h2 | h3
        · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h2
          have := congrArg Fin.val (D.hp₂.1 (he.trans D.hroot₁₂)); dsimp at this; have := (Finset.mem_filter.mp hj).2.1; omega
        · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h3
          have := congrArg Fin.val (D.hp₃.1 (he.trans D.hroot₁₃)); dsimp at this; have := (Finset.mem_filter.mp hl).2.1; omega
    rw [heq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd23, Finset.card_singleton,
        Finset.card_image_of_injective _ D.hp₁.1, Finset.card_image_of_injective _ D.hp₂.1,
        Finset.card_image_of_injective _ D.hp₃.1,
        (card_pos_even_odd a).1, (card_pos_even_odd b).1, (card_pos_even_odd d).1]
    omega
  set P := Finset.univ.filter (fun u : Fin m => side u = true)
  set F := Finset.univ.filter (fun u : Fin m => side u = false)
  set Q := F \ R_B
  have hPF : P.card + F.card = m := by
    have hd : Disjoint P F := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hu : P ∪ F = Finset.univ := by
      ext x; simp only [P, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases side x <;> simp
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hQcard : Q.card = F.card - R_B.card := by
    have hsub : R_B ⊆ F := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hRB_side w hw⟩
    have h1 : Q.card + R_B.card = F.card := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hP1 : 1 ≤ P.card := by
    cases hsr : side root
    · rw [hsr] at hsame_card; change F.card = _ at hsame_card; omega
    · rw [hsr] at hsame_card; change P.card = _ at hsame_card; omega
  have hQ1 : 1 ≤ Q.card := by
    have hRB_le3 : R_B.card ≤ 3 := by
      calc R_B.card ≤ ({l₁, l₂, l₃} : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ ≤ 3 := by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    cases hsr : side root
    · rw [hsr] at hsame_card; change F.card = _ at hsame_card; omega
    · rw [hsr] at hsame_card; change P.card = _ at hsame_card; omega
  have hpeel := Bipartite.normalized_bipartite_peeling_lower hmk H L hL_card hL_deg
    T hT hnotH side hbip R_B hRB_side hRB_leaf hP1 hQ1
  dsimp only at hpeel
  have hkmul_eq : k * (k - m + R_B.card + 2) = 12 * (12 - m + R_B.card + 2) := by rw [hk12]
  rw [hkmul_eq] at hpeel
  by_cases hRB3 : 3 ≤ R_B.card
  · have hmul : 12 * (12 - m + 5) ≤ 12 * (12 - m + R_B.card + 2) := Nat.mul_le_mul_left 12 (by omega)
    rcases hm_range with rfl | rfl
    · simp only [show (11 : ℕ) ≠ 12 by omega, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hRB_le3 : R_B.card ≤ 3 := by
        calc R_B.card ≤ ({l₁, l₂, l₃} : Finset (Fin 12)).card := Finset.card_filter_le _ _
          _ ≤ 3 := by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hPQ4 : 5 ≤ P.card ∧ 2 ≤ Q.card := by
        cases hsr : side root
        · rw [hsr] at hsame_card; change F.card = _ at hsame_card; omega
        · rw [hsr] at hsame_card; change P.card = _ at hsame_card; omega
      have hprod : 4 ≤ (P.card - 1) * (Q.card - 1) := by
        have := Nat.mul_le_mul (by omega : 4 ≤ P.card - 1) (by omega : 1 ≤ Q.card - 1); omega
      change 12 * (12 - 12 + R_B.card + 2) + (P.card - 1) * (Q.card - 1) ≤ _ at hpeel
      omega
  · have hRB2 : R_B.card = 2 := by omega
    -- Compute `a % 2 + b % 2 + d % 2` from `R_B.card = 2`!
    have hl1_s : side l₁ = if Even a then side root else !(side root) := hparity a D.p₁ D.hp₁ rfl ⟨a, by omega⟩
    have hl2_s : side l₂ = if Even b then side root else !(side root) := hparity b D.p₂ D.hp₂ D.hroot₁₂.symm ⟨b, by omega⟩
    have hl3_s : side l₃ = if Even d then side root else !(side root) := hparity d D.p₃ D.hp₃ D.hroot₁₃.symm ⟨d, by omega⟩
    have hRB_cnt : (if side l₁ = false then 1 else 0) + (if side l₂ = false then 1 else 0) +
        (if side l₃ = false then 1 else 0) = 2 := by
      have h1 : R_B.card = ∑ w ∈ ({l₁, l₂, l₃} : Finset (Fin m)), if side w = false then 1 else 0 :=
        Finset.card_filter _ _
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at h1
      omega
    -- Check all 8 parity combos of `(Even a, Even b, Even d)` and both values of `side root`!
    have ha_div : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    have hb_div : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    have hd_div : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
    have ha_ev : Even a ↔ a % 2 = 0 := Nat.even_iff
    have hb_ev : Even b ↔ b % 2 = 0 := Nat.even_iff
    have hd_ev : Even d ↔ d % 2 = 0 := Nat.even_iff
    have ha_m : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    have hb_m : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    have hd_m : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
    rcases hm_range with rfl | rfl
    · simp only [show (11 : ℕ) ≠ 12 by omega, ↓reduceIte]
      have hPQ : P.card = 5 ∧ Q.card = 4 := by
        cases hsr : side root <;> rw [hsr] at hsame_card hl1_s hl2_s hl3_s
        · change F.card = _ at hsame_card
          rcases ha_m with ha_p | ha_p <;> rcases hb_m with hb_p | hb_p <;> rcases hd_m with hd_p | hd_p
          all_goals simp only [ha_ev, hb_ev, hd_ev, ha_p, hb_p, hd_p,
            one_ne_zero, ↓reduceIte, Bool.not_false] at hl1_s hl2_s hl3_s
          all_goals simp only [hl1_s, hl2_s, hl3_s, ↓reduceIte, Bool.true_eq_false] at hRB_cnt
          all_goals omega
        · change P.card = _ at hsame_card
          rcases ha_m with ha_p | ha_p <;> rcases hb_m with hb_p | hb_p <;> rcases hd_m with hd_p | hd_p
          all_goals simp only [ha_ev, hb_ev, hd_ev, ha_p, hb_p, hd_p,
            one_ne_zero, ↓reduceIte, Bool.not_true] at hl1_s hl2_s hl3_s
          all_goals simp only [hl1_s, hl2_s, hl3_s, ↓reduceIte, Bool.true_eq_false] at hRB_cnt
          all_goals omega
      have hprod : (P.card - 1) * (Q.card - 1) = 12 := by rw [hPQ.1, hPQ.2]
      change 12 * (12 - 11 + R_B.card + 2) + (P.card - 1) * (Q.card - 1) ≤ _ at hpeel
      omega
    · simp only [↓reduceIte]
      have hPQ : P.card = 6 ∧ Q.card = 4 := by
        cases hsr : side root <;> rw [hsr] at hsame_card hl1_s hl2_s hl3_s
        · change F.card = _ at hsame_card
          rcases ha_m with ha_p | ha_p <;> rcases hb_m with hb_p | hb_p <;> rcases hd_m with hd_p | hd_p
          all_goals simp only [ha_ev, hb_ev, hd_ev, ha_p, hb_p, hd_p,
            one_ne_zero, ↓reduceIte, Bool.not_false] at hl1_s hl2_s hl3_s
          all_goals simp only [hl1_s, hl2_s, hl3_s, ↓reduceIte, Bool.true_eq_false] at hRB_cnt
          all_goals omega
        · change P.card = _ at hsame_card
          rcases ha_m with ha_p | ha_p <;> rcases hb_m with hb_p | hb_p <;> rcases hd_m with hd_p | hd_p
          all_goals simp only [ha_ev, hb_ev, hd_ev, ha_p, hb_p, hd_p,
            one_ne_zero, ↓reduceIte, Bool.not_true] at hl1_s hl2_s hl3_s
          all_goals simp only [hl1_s, hl2_s, hl3_s, ↓reduceIte, Bool.true_eq_false] at hRB_cnt
          all_goals omega
      have hprod : (P.card - 1) * (Q.card - 1) = 15 := by rw [hPQ.1, hPQ.2]
      change 12 * (12 - 12 + R_B.card + 2) + (P.card - 1) * (Q.card - 1) ≤ _ at hpeel
      omega

/-- **All 5 spiders with `m = 12, f = 9`** (`T(2,2,7)`, `T(2,3,6)`, `T(2,4,5)`, `T(3,3,5)`, `T(3,4,4)`)
    satisfy Erdős #580 at `n / 2 = 12`. -/
theorem erdos_580_m12_f9_spiders {n m a b d : ℕ}
    (hk12 : n / 2 = 12) (hm12 : m = 12)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hsum11 : a + b + d = 11)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d) :
    T.IsContained G := by
  obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
  obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
  apply hH0_to_G
  by_contra hnot0
  have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
    hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
  have hcardL : Fintype.card (L : Set (Fin (2 * (n / 2)))) = 12 := by simp [hL_card, hk12]
  have heL_ge64 : 64 ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
    have h := spider_ge2_bipartite_eL_lower hk12 ha2 hab hbd (Or.inr hm12) H L hL_card hL_deg T hT D hnotH
    simpa [hm12] using h
  have heL_ge32 : 32 ≤ (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by omega
  have hhand := Bipartite.normalized_handshake H L hL_card hL_deg
  have h144 : (n / 2) * (n / 2) = 144 := by rw [hk12]
  -- Upper bound on `2 * e(H[L])` from the 9-vertex internal core `K`: `2 * e(H[L]) ≤ 7 * 12 = 84`.
  set K : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 2 ≤ T.degree v)
  have hK_card : K.card = 9 := by
    have hdisj : Disjoint K (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : K ∪ Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = Finset.univ := by
      ext x; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
    have hleaves3 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = 3 := by
      -- The 3 leaves of `D` are exactly `{p₁ a, p₂ b, p₃ d}`.
      let l₁ := D.p₁ ⟨a, by omega⟩
      let l₂ := D.p₂ ⟨b, by omega⟩
      let l₃ := D.p₃ ⟨d, by omega⟩
      have h12 : l₁ ≠ l₂ := D.hdisj₁₂ ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have h13 : l₁ ≠ l₃ := D.hdisj₁₃ ⟨a, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have h23 : l₂ ≠ l₃ := D.hdisj₂₃ ⟨b, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have heq3 : Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1) = {l₁, l₂, l₃} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hdeg
          rcases D.cover x with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
          · by_cases hi0 : i.1 = 0
            · exfalso
              have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [h0] at hdeg
              have hn1 : D.p₁ ⟨1, by omega⟩ ∈ T.neighborFinset (D.p₁ ⟨0, by omega⟩) :=
                (SimpleGraph.mem_neighborFinset T _ _).mpr (D.hp₁.2 ⟨0, by omega⟩)
              have hn2 : D.p₂ ⟨1, by omega⟩ ∈ T.neighborFinset (D.p₁ ⟨0, by omega⟩) :=
                (SimpleGraph.mem_neighborFinset T _ _).mpr (D.hroot₁₂ ▸ D.hp₂.2 ⟨0, by omega⟩)
              have hne := D.hdisj₁₂ ⟨1, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              have hle := Finset.card_le_card (show ({D.p₁ ⟨1, by omega⟩, D.p₂ ⟨1, by omega⟩} : Finset _) ⊆
                T.neighborFinset (D.p₁ ⟨0, by omega⟩) by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
              rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
            · by_cases hia : i.1 = a
              · left; exact congrArg D.p₁ (Fin.ext hia)
              · exfalso
                have hn1 : D.p₁ ⟨i.1 - 1, by omega⟩ ∈ T.neighborFinset (D.p₁ i) :=
                  (SimpleGraph.mem_neighborFinset T _ _).mpr (by
                    have h := (D.hp₁.2 ⟨i.1 - 1, by omega⟩).symm
                    convert h using 2 <;> (apply Fin.ext; simp; try omega))
                have hn2 : D.p₁ ⟨i.1 + 1, by omega⟩ ∈ T.neighborFinset (D.p₁ i) :=
                  (SimpleGraph.mem_neighborFinset T _ _).mpr (by
                    have h := D.hp₁.2 ⟨i.1, by omega⟩
                    convert h using 2 <;> (apply Fin.ext; simp; try omega))
                have hne : D.p₁ ⟨i.1 - 1, by omega⟩ ≠ D.p₁ ⟨i.1 + 1, by omega⟩ := fun h => by
                  have := congrArg Fin.val (D.hp₁.1 h); dsimp at this; omega
                have hle := Finset.card_le_card (show ({D.p₁ ⟨i.1 - 1, by omega⟩, D.p₁ ⟨i.1 + 1, by omega⟩} : Finset _) ⊆
                  T.neighborFinset (D.p₁ i) by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
                rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
          · by_cases hjb : j.1 = b
            · right; left; exact congrArg D.p₂ (Fin.ext hjb)
            · exfalso
              have hn1 : D.p₂ ⟨j.1 - 1, by omega⟩ ∈ T.neighborFinset (D.p₂ j) :=
                (SimpleGraph.mem_neighborFinset T _ _).mpr (by
                  have h := (D.hp₂.2 ⟨j.1 - 1, by omega⟩).symm
                  convert h using 2 <;> (apply Fin.ext; simp; try omega))
              have hn2 : D.p₂ ⟨j.1 + 1, by omega⟩ ∈ T.neighborFinset (D.p₂ j) :=
                (SimpleGraph.mem_neighborFinset T _ _).mpr (by
                  have h := D.hp₂.2 ⟨j.1, by omega⟩
                  convert h using 2 <;> (apply Fin.ext; simp; try omega))
              have hne : D.p₂ ⟨j.1 - 1, by omega⟩ ≠ D.p₂ ⟨j.1 + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val (D.hp₂.1 h); dsimp at this; omega
              have hle := Finset.card_le_card (show ({D.p₂ ⟨j.1 - 1, by omega⟩, D.p₂ ⟨j.1 + 1, by omega⟩} : Finset _) ⊆
                T.neighborFinset (D.p₂ j) by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
              rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
          · by_cases hld : l.1 = d
            · right; right; exact congrArg D.p₃ (Fin.ext hld)
            · exfalso
              have hn1 : D.p₃ ⟨l.1 - 1, by omega⟩ ∈ T.neighborFinset (D.p₃ l) :=
                (SimpleGraph.mem_neighborFinset T _ _).mpr (by
                  have h := (D.hp₃.2 ⟨l.1 - 1, by omega⟩).symm
                  convert h using 2 <;> (apply Fin.ext; simp; try omega))
              have hn2 : D.p₃ ⟨l.1 + 1, by omega⟩ ∈ T.neighborFinset (D.p₃ l) :=
                (SimpleGraph.mem_neighborFinset T _ _).mpr (by
                  have h := D.hp₃.2 ⟨l.1, by omega⟩
                  convert h using 2 <;> (apply Fin.ext; simp; try omega))
              have hne : D.p₃ ⟨l.1 - 1, by omega⟩ ≠ D.p₃ ⟨l.1 + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val (D.hp₃.1 h); dsimp at this; omega
              have hle := Finset.card_le_card (show ({D.p₃ ⟨l.1 - 1, by omega⟩, D.p₃ ⟨l.1 + 1, by omega⟩} : Finset _) ⊆
                T.neighborFinset (D.p₃ l) by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
              rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
        · rintro (rfl | rfl | rfl)
          · have h1 : T.degree l₁ = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
              ⟨D.p₁ ⟨a - 1, by omega⟩, by
                have h := (D.hp₁.2 ⟨a - 1, by omega⟩).symm
                convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₁_unique_adj hT⟩; omega
          · have h2 : T.degree l₂ = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
              ⟨D.p₂ ⟨b - 1, by omega⟩, by
                have h := (D.hp₂.2 ⟨b - 1, by omega⟩).symm
                convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₂_unique_adj hT⟩; omega
          · have h3 : T.degree l₃ = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
              ⟨D.p₃ ⟨d - 1, by omega⟩, by
                have h := (D.hp₃.2 ⟨d - 1, by omega⟩).symm
                convert h using 2 <;> (apply Fin.ext; simp; try omega), D.leaf₃_unique_adj hT⟩; omega
      rw [heq3, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    omega
  obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
  have heL_le84 : 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard ≤ 84 := by
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by rw [hK_card]; omega)
    have hup := Bipartite.normalized_eL_upper_core hm_le_k H L hL_card hL_deg T hnotH
      K (by omega) (hK_tree hK_ne) parent hpar_in hleaves
    have hmul84 : (K.card - 2) * (n / 2) = 84 := by rw [hK_card, hk12]
    omega
  -- Case split on whether `H[L]` contains a cycle of length `≥ 8`!
  by_cases hex8 : ∃ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
      8 ≤ c ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C
  · obtain ⟨c, C, hc8, hC⟩ := hex8
    have hc_le12 : c ≤ 12 := by
      have := Fintype.card_le_of_injective C hC.2.1; rw [Fintype.card_fin, hcardL] at this; exact this
    -- Reduce `c = 12` to `8 ≤ c' ≤ 10` via `chord_3_to_5_of_C12` + `cycle_of_chord_arc`!
    have hex_proper : ∃ (c' : ℕ) (C' : Fin c' → (L : Set (Fin (2 * (n / 2))))),
        8 ≤ c' ∧ c' ≤ 11 ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c' C' := by
      by_cases hc11 : c ≤ 11
      · exact ⟨c, C, hc8, hc11, hC⟩
      · have hc12 : c = 12 := by omega
        subst hc12
        obtain ⟨i, j, hij, hδ3, hδ5⟩ := chord_3_to_5_of_C12 hcardL C hC (by omega)
        obtain ⟨C', hC'⟩ := cycle_of_chord_arc C hC i j hij (by omega) (by omega)
        exact ⟨12 - (j.1 + 12 - i.1) % 12 + 1, C', by omega, by omega, hC'⟩
    obtain ⟨c', C', hc'8, hc'11, hC'⟩ := hex_proper
    by_cases ha_eq2 : a = 2
    · subst ha_eq2
      exact hnotH (Spiders.spider_two_of_proper_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
        H L hL_card hS_indep hL_deg T hT D
        (Subtype.val ∘ C') (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC')
        (fun t => (C' t).2))
    · have ha3 : a = 3 := by omega
      subst ha3
      -- Helper: any cycle of length `8` or `9` in `H[L]` contradicts `2 * e(H[L]) ≤ 84`!
      have contra_8_9 : ∀ (c0 : ℕ) (C0 : Fin c0 → (L : Set (Fin (2 * (n / 2))))),
          8 ≤ c0 → c0 ≤ 9 → Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c0 C0 → False := by
        intro c0 C0 hc08 hc09 hC0
        have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
          H L hL_card hL_deg T hT D hnotH
          (Subtype.val ∘ C0) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC0)
          (fun t => (C0 t).2)
        have h48 : (n / 2) * max (c0 / 2) (n / 2 - c0) ≤ 48 := by
          rw [hk12]
          have hmax4 : max (c0 / 2) (12 - c0) ≤ 4 := by rw [max_le_iff]; omega
          exact le_trans (Nat.mul_le_mul_left 12 hmax4) (by decide)
        omega
      by_cases hc'9 : c' ≤ 9
      · exact contra_8_9 c' C' hc'8 hc'9 hC'
      · -- `c' ∈ {10, 11}`: `spider_three_of_cycle` forces `2 * e(H[L]) = 84`, hence `e(S_{c'}) > 2 * c'`!
        have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
          H L hL_card hL_deg T hT D hnotH
          (Subtype.val ∘ C') (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC')
          (fun t => (C' t).2)
        have h60 : (n / 2) * max (c' / 2) (n / 2 - c') ≤ 60 := by
          rw [hk12]
          have hmax5 : max (c' / 2) (12 - c') ≤ 5 := by rw [max_le_iff]; omega
          exact le_trans (Nat.mul_le_mul_left 12 hmax5) (by decide)
        have heL_eq42 : (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard = 42 := by omega
        -- Induce on `S = im(Subtype.val ∘ C') ⊆ L` of size `c' ∈ {10, 11}`:
        let S : Finset (Fin (2 * (n / 2))) := Finset.univ.image (Subtype.val ∘ C')
        have hS_sub : S ⊆ L := fun x hx => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact (C' t).2
        have hS_card : S.card = c' := by
          rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp hC'.2.1), Finset.card_fin]
        have hS_fcard : Fintype.card (S : Set (Fin (2 * (n / 2)))) = c' := by simp [hS_card]
        let CS : Fin c' → (S : Set (Fin (2 * (n / 2)))) :=
          fun t => ⟨(C' t).1, Finset.mem_image_of_mem (Subtype.val ∘ C') (Finset.mem_univ t)⟩
        have hCS : Cycles.IsSimpleCycle (H.induce (S : Set (Fin (2 * (n / 2))))) c' CS :=
          ⟨hC'.1, fun x y h => hC'.2.1 (Subtype.ext (by have hv := congrArg Subtype.val h; exact hv)), fun t => hC'.2.2 t⟩
        -- Count edges lost when deleting `L \ S` (1 or 2 vertices):
        have hL_ed : Kopylov.inducedDoubleEdges H L = 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard :=
          Bipartite.sum_internal_deg_eq_twice_edges H L
        have hS_ed : Kopylov.inducedDoubleEdges H S = 2 * (H.induce (S : Set (Fin (2 * (n / 2))))).edgeSet.ncard :=
          Bipartite.sum_internal_deg_eq_twice_edges H S
        have hL12 : L.card = 12 := by rw [hL_card, hk12]
        have hS_dense : 2 * c' < (H.induce (S : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
          have hdiff_card : (L \ S).card = 12 - c' := by
            have := Finset.card_sdiff_add_card_eq_card hS_sub; rw [hL12, hS_card] at this; omega
          by_cases hc'11' : c' = 11
          · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show (L \ S).card = 1 by omega)
            have huL : u ∈ L := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
            have hS_er : S = L.erase u := by
              ext x; simp only [Finset.mem_erase]
              constructor
              · intro hxS; refine ⟨fun h => ?_, hS_sub hxS⟩
                exact (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2 (h ▸ hxS)
              · rintro ⟨hne, hxL⟩; by_contra hnot
                have : x ∈ L \ S := Finset.mem_sdiff.mpr ⟨hxL, hnot⟩
                rw [hu_eq, Finset.mem_singleton] at this; exact hne this
            have her := Kopylov.inducedDoubleEdges_erase H L huL
            rw [← hS_er, hL_ed, hS_ed] at her
            have hdeg_le : (H.neighborFinset u ∩ L).card ≤ 11 := by
              have hsub : H.neighborFinset u ∩ L ⊆ L.erase u := fun w hw =>
                Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset H u w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                  (Finset.mem_inter.mp hw).2⟩
              have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem huL, hL12] at hle; exact hle
            omega
          · have hc'10 : c' = 10 := by omega
            obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp (show (L \ S).card = 2 by omega)
            have huL : u ∈ L := (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_self u {v})).1
            have hvL : v ∈ L := (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
            have hv_er : v ∈ L.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvL⟩
            have hS_er : S = (L.erase u).erase v := by
              ext x; simp only [Finset.mem_erase]
              constructor
              · intro hxS
                have hxu : x ≠ u := fun h =>
                  (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_self u {v})).2 (h ▸ hxS)
                have hxv : x ≠ v := fun h =>
                  (Finset.mem_sdiff.mp (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2 (h ▸ hxS)
                exact ⟨hxv, hxu, hS_sub hxS⟩
              · rintro ⟨hxv, hxu, hxL⟩; by_contra hnot
                have : x ∈ L \ S := Finset.mem_sdiff.mpr ⟨hxL, hnot⟩
                rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
            have her1 := Kopylov.inducedDoubleEdges_erase H L huL
            have her2 := Kopylov.inducedDoubleEdges_erase H (L.erase u) hv_er
            rw [← hS_er, hS_ed] at her2
            rw [hL_ed] at her1
            have hdu : (H.neighborFinset u ∩ L).card ≤ 11 := by
              have hsub : H.neighborFinset u ∩ L ⊆ L.erase u := fun w hw =>
                Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset H u w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                  (Finset.mem_inter.mp hw).2⟩
              have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem huL, hL12] at hle; exact hle
            have hdv : (H.neighborFinset v ∩ L.erase u).card ≤ 10 := by
              have hsub : H.neighborFinset v ∩ L.erase u ⊆ (L.erase u).erase v := fun w hw =>
                Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset H v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
                  (Finset.mem_inter.mp hw).2⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huL, hL12] at hle; exact hle
            omega
        obtain ⟨i, j, hij, hδ3, hδhi⟩ := chord_ge3_of_dense_cycle (by omega) hS_fcard CS hCS hS_dense
        set δ := (j.1 + c' - i.1) % c'
        have hc'_or : c' = 10 ∨ c' = 11 := by omega
        rcases hc'_or with hc10 | hc11
        · by_cases hδ3_eq : δ = 3
          · obtain ⟨C'', hC''⟩ := cycle_of_chord_arc CS hCS i j hij (by omega) (by omega)
            let C''L : Fin (c' - δ + 1) → (L : Set (Fin (2 * (n / 2)))) := fun t => ⟨(C'' t).1, hS_sub (C'' t).2⟩
            have hC''L : Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) (c' - δ + 1) C''L :=
              ⟨hC''.1, fun x y h => hC''.2.1 (Subtype.ext (by have hv := congrArg Subtype.val h; exact hv)), fun t => hC''.2.2 t⟩
            exact contra_8_9 (c' - δ + 1) C''L (by omega) (by omega) hC''L
          · exact hnotH (embed_m12_spider3_of_cycle_chord (by omega) hbd (by omega) hm_le_k (by omega)
              H L hL_deg T hT D (Or.inl hc10) C' hC' i j hij (Or.inl ⟨hc10, by omega⟩))
        · by_cases hδ_lt5 : δ ≤ 4
          · obtain ⟨C'', hC''⟩ := cycle_of_chord_arc CS hCS i j hij (by omega) (by omega)
            let C''L : Fin (c' - δ + 1) → (L : Set (Fin (2 * (n / 2)))) := fun t => ⟨(C'' t).1, hS_sub (C'' t).2⟩
            have hC''L : Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) (c' - δ + 1) C''L :=
              ⟨hC''.1, fun x y h => hC''.2.1 (Subtype.ext (by have hv := congrArg Subtype.val h; exact hv)), fun t => hC''.2.2 t⟩
            exact contra_8_9 (c' - δ + 1) C''L (by omega) (by omega) hC''L
          · exact hnotH (embed_m12_spider3_of_cycle_chord (by omega) hbd (by omega) hm_le_k (by omega)
              H L hL_deg T hT D (Or.inr hc11) C' hC' i j hij (Or.inr ⟨hc11, by omega⟩))
  · -- No cycle of length `≥ 8` in `H[L]` → `twelve_vertex_no_C8_refined`!
    have hno8 : ¬ ∃ c ≥ 8, ∃ f : Fin c → (L : Set (Fin (2 * (n / 2)))),
        Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c f := fun ⟨c, hc, f, hf⟩ => hex8 ⟨c, f, hc, hf⟩
    rcases twelve_vertex_no_C8_refined hcardL _ heL_ge32 hno8 with
      ⟨v, A, B, P, C7, hvA, hvB, hdisj, _, hB6, hP_inj, hP0, hP_in, hP_adj, hC7, hC7_0, hC7_in, _, heB17, _⟩ |
      ⟨w, K5, K7, hw5, hw7, hinter, hK5c, hK7c, hK5, hK7⟩
    · exact hnotH (embed_m12_spider_of_P6_C7 ha2 hab hbd hsum11 hm_le_k (by omega)
        H L hL_deg T hT D v A B P C7 hvA hvB hdisj hB6 hP_inj hP0 hP_in hP_adj hC7 hC7_0 hC7_in heB17)
    · exact hnotH (embed_m12_spider_of_K5_K7 ha2 hab hbd hsum11 hm_le_k (by omega)
        H L hL_deg T hT D w K5 K7 hw5 hw7 hinter hK5c hK7c hK5 hK7)

/-- **All 16 caterpillars with `m = 12, f = 8`** (whose internal core `T[K]` is a path `P_8`):
    if `H[L]` has `12` vertices and `e(H[L]) ≥ 32`, then `T` embeds into `H` via `path_8_of_12_32`
    and `embed_T_of_core_in_L`. -/
theorem embed_caterpillar_f8_of_eL32 {k m : ℕ}
    (hk12 : k = 12) (hmk : m ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_card : L.card = k) (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (heL32 : 32 ≤ (H.induce (L : Set (Fin (2 * k)))).edgeSet.ncard)
    (T : SimpleGraph (Fin m))
    (K : Finset (Fin m)) (hK8 : K.card = 8) (hK_tree : (T.induce (K : Set (Fin m))).IsTree)
    (parent : Fin m → Fin m) (hpar_in : ∀ w ∉ K, parent w ∈ K)
    (hleaves : ∀ w ∉ K, ∀ z : Fin m, T.Adj w z → z = parent w)
    (q : Fin 8 → (K : Set (Fin m))) (hq_inj : Function.Injective q)
    (hq_adj : ∀ i : Fin 7, (T.induce (K : Set (Fin m))).Adj (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩)) :
    T.IsContained H := by
  have hcardL : Fintype.card (L : Set (Fin (2 * k))) = 12 := by simp [hL_card, hk12]
  obtain ⟨P, hP_inj, hP_adj⟩ := path_8_of_12_32 hcardL _ heL32
  have hq_bij : Function.Bijective q :=
    (Fintype.bijective_iff_injective_and_card q).mpr ⟨hq_inj, by simp [hK8]⟩
  let eqK : Fin 8 ≃ (K : Set (Fin m)) := Equiv.ofBijective q hq_bij
  -- In a tree of order 8, `edgeFinset.card = 7`, and the 7 path edges of `q` are distinct edges
  -- of `T[K]`, so every edge of `T[K]` is a path edge `q i ~ q (i + 1)`!
  let TK := T.induce (K : Set (Fin m))
  let pathEdges : Finset (Sym2 (K : Set (Fin m))) :=
    Finset.univ.image (fun i : Fin 7 => s(q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩))
  have hpe_sub : pathEdges ⊆ TK.edgeFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hq_adj i)
  have hpe_inj : Function.Injective (fun i : Fin 7 => s(q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩)) := by
    intro a b hab
    rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (hq_inj h1); dsimp at this; exact Fin.ext this
    · have := congrArg Fin.val (hq_inj h1); have := congrArg Fin.val (hq_inj h2); dsimp at *; omega
  have hpe_card : pathEdges.card = 7 := by
    rw [Finset.card_image_of_injective _ hpe_inj, Finset.card_univ, Fintype.card_fin]
  have hTK_card : TK.edgeFinset.card = 7 := by
    have h : TK.edgeFinset.card + 1 = Fintype.card (K : Set (Fin m)) := hK_tree.card_edgeFinset
    have hcardK : Fintype.card (K : Set (Fin m)) = 8 := by simp [hK8]
    omega
  have hTK_eq : TK.edgeFinset = pathEdges :=
    (Finset.eq_of_subset_of_card_le hpe_sub (by omega)).symm
  -- Embed `T[K]` into `H[L]` via `P ∘ eqK.symm`:
  refine embed_T_of_core_in_L hmk (by omega) H L hL_deg T K parent hpar_in hleaves ⟨⟨⟨P ∘ eqK.symm, ?_⟩, ?_⟩⟩
  · intro u v huv
    have hmem : s(u, v) ∈ pathEdges := hTK_eq ▸ SimpleGraph.mem_edgeFinset.mpr huv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    rcases Sym2.eq_iff.mp hi with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have h1 : eqK.symm u = ⟨i.1, by omega⟩ := by rw [← hu]; exact eqK.symm_apply_apply _
      have h2 : eqK.symm v = ⟨i.1 + 1, by omega⟩ := by rw [← hv]; exact eqK.symm_apply_apply _
      simp only [Function.comp_apply, h1, h2]; exact hP_adj i
    · have h1 : eqK.symm u = ⟨i.1 + 1, by omega⟩ := by rw [← hu]; exact eqK.symm_apply_apply _
      have h2 : eqK.symm v = ⟨i.1, by omega⟩ := by rw [← hv]; exact eqK.symm_apply_apply _
      simp only [Function.comp_apply, h1, h2]; exact (hP_adj i).symm
  · exact hP_inj.comp eqK.symm.injective

/-- **All trees of order `m ≤ 11` satisfy Erdős #580 at `n / 2 = 12` (`n ∈ {24, 25}`).** -/
theorem erdos_580_k12_le_11 {n m : ℕ}
    (hk12 : n / 2 = 12) (hm11 : m ≤ 11)
    (G : SimpleGraph (Fin n)) (hG : ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ))
    (hm : (m : ℚ) ≤ (n : ℚ) / 2)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    T.IsContained G := by
  by_cases hm2 : m ≤ 2
  · exact Infinite.erdos_580_at_most_six_internal G hG hm T hT
      ((Finset.card_le_univ _).trans (by simp; omega))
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
  · -- `m ∈ {10, 11}`, `K.card = 7`: closed by `erdos_580_bipartite_leaf_bound`!
    obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
    obtain ⟨side0, hbip0⟩ := Infinite.tree_bipartition T hT
    set Lset := Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)
    have hLset_ge3 : 3 ≤ Lset.card := by omega
    let cntF := Lset.filter (fun w => side0 w = false)
    let side : Fin m → Bool := if 2 ≤ cntF.card then side0 else fun x => !(side0 x)
    have hbip : ∀ u v, T.Adj u v → side u ≠ side v := fun u v huv => by
      dsimp only [side]; split_ifs
      · exact hbip0 u v huv
      · have h := hbip0 u v huv; cases side0 u <;> cases side0 v <;> simp_all
    let R_B : Finset (Fin m) := Lset.filter (fun w => side w = false)
    have hRB_side : ∀ w ∈ R_B, side w = false := fun w hw => (Finset.mem_filter.mp hw).2
    have hRB_leaf : ∀ w ∈ R_B, T.degree w = 1 := fun w hw => by
      have hle1 : T.degree w ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hpos : 0 < T.degree w := by
        have hconn := hT.1
        have hex_ne : ∃ u : Fin m, w ≠ u :=
          ⟨if w.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
            split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega⟩
        obtain ⟨u, hu⟩ := hex_ne
        obtain ⟨p⟩ := hconn w u
        cases p with
        | nil => exact absurd rfl hu
        | cons hadj _ =>
          exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T w _).mpr hadj⟩
      omega
    have hRB_ge2 : 2 ≤ R_B.card := by
      dsimp only [R_B, side]
      split_ifs with h
      · exact h
      · have hpart : cntF.card + (Lset.filter (fun w => (!side0 w) = false)).card = Lset.card := by
          have hd : Disjoint cntF (Lset.filter (fun w => (!side0 w) = false)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            cases side0 x <;> simp_all
          have hu : cntF ∪ Lset.filter (fun w => (!side0 w) = false) = Lset := by
            ext x; simp only [cntF, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx; cases side0 x <;> simp [hx]
          rw [← Finset.card_union_of_disjoint hd, hu]
        change 2 ≤ (Lset.filter (fun w => (!side0 w) = false)).card
        omega
    -- Both sides of `K` have size ≥ 2, so `P.card ≥ 2` and `Q.card ≥ 2`:
    have hKt2 : 2 ≤ (K.filter (fun u => side u = true)).card :=
      bipartition_internal_ge2 T hT K rfl (by omega) (by omega) side hbip true
    have hKf2 : 2 ≤ (K.filter (fun u => side u = false)).card :=
      bipartition_internal_ge2 T hT K rfl (by omega) (by omega) side hbip false
    have hP2 : 2 ≤ (Finset.univ.filter (fun u => side u = true)).card :=
      le_trans hKt2 (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩))
    have hQ2 : 2 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card := by
      refine le_trans hKf2 (Finset.card_le_card ?_)
      intro x hx
      have hxK : x ∈ K := (Finset.mem_filter.mp hx).1
      have hxs : side x = false := (Finset.mem_filter.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxs⟩, ?_⟩
      intro hxRB
      have h1 := hRB_leaf x hxRB
      have h2 := (Finset.mem_filter.mp hxK).2
      omega
    have hprod1 : 1 ≤ ((Finset.univ.filter (fun u => side u = true)).card - 1) *
        (((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1) := by
      have := Nat.mul_le_mul (by omega : 1 ≤ (Finset.univ.filter (fun u => side u = true)).card - 1)
        (by omega : 1 ≤ ((Finset.univ.filter (fun u => side u = false)) \ R_B).card - 1)
      omega
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by rw [hf7]; omega)
    refine Infinite.erdos_580_bipartite_leaf_bound G hG hm T hT K (by omega)
      (hK_tree hK_ne)
      parent hpar_in hleaves side hbip R_B hRB_side hRB_leaf (by omega) (by omega) ?_
    rw [hf7, hk12]
    have hmul : 12 * 5 ≤ 12 * (12 - m + R_B.card + 2) := Nat.mul_le_mul_left 12 (by omega)
    omega
  · -- Unique remaining case: `m = 11`, `K.card = 8`, 3 leaves → spider `T(a, b, d)` with `a + b + d = 10`!
    have hm_eq11 : m = 11 := by omega
    have hK8 : K.card = 8 := by omega
    have hr3 : (Finset.univ.filter (fun v : Fin m => T.degree v ≤ 1)).card = 3 := by omega
    obtain ⟨a, b, d, ha1, hab, hbd, ⟨D⟩⟩ := Spiders.tree_three_leaves_is_spider (by omega) T hT hr3
    have hsum10 : a + b + d = 10 := by have := D.hm; omega
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      obtain ⟨p, idx, hp, hstar⟩ := Spiders.spider_one_is_path_plus_star T hT D
      exact Paths.erdos_580_path_plus_star G hG hm T hT p hp idx hstar
    · -- `2 ≤ a ≤ b ≤ d`, `a + b + d = 10`: normalize host `(H, L)` (`L.card = 12`).
      obtain ⟨H0, hm_le_k, hH0_deg, hH0_to_G⟩ := Bipartite.reduce_to_even G hG hm T
      obtain ⟨H, L, hH_le, hL_card, hS_indep, hL_deg⟩ := Bipartite.exists_normalized_host H0 hH0_deg
      apply hH0_to_G
      by_contra hnot0
      have hnotH : ¬ T.IsContained H := fun ⟨f⟩ =>
        hnot0 ⟨⟨⟨f, fun hadj => hH_le (f.toHom.map_adj hadj)⟩, f.injective⟩⟩
      have hcardL : Fintype.card (L : Set (Fin (2 * (n / 2)))) = 12 := by simp [hL_card, hk12]
      have heL_ge72 : 72 ≤ 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard := by
        have h := spider_ge2_bipartite_eL_lower hk12 (by omega) hab hbd (Or.inl hm_eq11) H L hL_card hL_deg T hT D hnotH
        simpa [hm_eq11] using h
      obtain ⟨_, _, ⟨parent, hpar_in, hleaves⟩, hK_tree⟩ := Infinite.tree_internal_core_props (by omega) T hT
      have heL_le72 : 2 * (H.induce (L : Set (Fin (2 * (n / 2))))).edgeSet.ncard ≤ 72 := by
        have hK_ne : K.Nonempty := Finset.card_pos.mp (by rw [hK8]; omega)
        have hup := Bipartite.normalized_eL_upper_core hm_le_k H L hL_card hL_deg T hnotH
          K (by omega) (hK_tree hK_ne) parent hpar_in hleaves
        have hmul72 : (K.card - 2) * (n / 2) = 72 := by rw [hK8, hk12]
        omega
      have hhand := Bipartite.normalized_handshake H L hL_card hL_deg
      have h144 : (n / 2) * (n / 2) = 144 := by rw [hk12]
      -- Helper: any proper cycle of length `7 ≤ c ≤ 11` in `H[L]` immediately closes both `a = 2` and `a = 3`!
      have contra_7_11 : ∀ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
          7 ≤ c → c ≤ 11 → Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C → False := by
        intro c C hc7 hc11 hC
        by_cases ha_eq2 : a = 2
        · subst ha_eq2
          exact hnotH (Spiders.spider_two_of_proper_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
            H L hL_card hS_indep hL_deg T hT D
            (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
            (fun t => (C t).2))
        · have ha3 : a = 3 := by omega
          subst ha3
          have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) hm_le_k (by omega) (by omega)
            H L hL_card hL_deg T hT D hnotH
            (Subtype.val ∘ C) (Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
            (fun t => (C t).2)
          have h60 : (n / 2) * max (c / 2) (n / 2 - c) ≤ 60 := by
            rw [hk12]
            have hmax5 : max (c / 2) (12 - c) ≤ 5 := by rw [max_le_iff]; omega
            exact le_trans (Nat.mul_le_mul_left 12 hmax5) (by decide)
          omega
      by_cases hex8 : ∃ (c : ℕ) (C : Fin c → (L : Set (Fin (2 * (n / 2))))),
          8 ≤ c ∧ Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c C
      · obtain ⟨c, C, hc8, hC⟩ := hex8
        have hc_le12 : c ≤ 12 := by
          have := Fintype.card_le_of_injective C hC.2.1; rw [Fintype.card_fin, hcardL] at this; exact this
        by_cases hc11 : c ≤ 11
        · exact contra_7_11 c C (by omega) hc11 hC
        · have hc12 : c = 12 := by omega
          subst hc12
          obtain ⟨i, j, hij, hδ3, hδ5⟩ := chord_3_to_5_of_C12 hcardL C hC (by omega)
          obtain ⟨C', hC'⟩ := cycle_of_chord_arc C hC i j hij (by omega) (by omega)
          exact contra_7_11 (12 - (j.1 + 12 - i.1) % 12 + 1) C' (by omega) (by omega) hC'
      · have hno8 : ¬ ∃ c ≥ 8, ∃ f : Fin c → (L : Set (Fin (2 * (n / 2)))),
            Cycles.IsSimpleCycle (H.induce (L : Set (Fin (2 * (n / 2))))) c f := fun ⟨c, hc, f, hf⟩ => hex8 ⟨c, f, hc, hf⟩
        rcases twelve_vertex_no_C8_refined hcardL _ (by omega) hno8 with
          ⟨v, A, B, P, C7, _, _, _, _, _, _, _, _, _, hC7, _, _, _, _, _⟩ |
          ⟨w, K5, K7, hw5, hw7, hinter, hK5c, hK7c, hK5, hK7⟩
        · exact contra_7_11 7 C7 (by omega) (by omega) hC7
        · have hcardK : Fintype.card (K : Set (Fin m)) = 8 := by simp [hK8]
          have hK_ne : K.Nonempty := Finset.card_pos.mp (by rw [hK8]; omega)
          have hcore := embed_any_order8_of_K5_K7 hcardK _ (hK_tree hK_ne) _ w K5 K7 hw5 hw7 hinter hK5c hK7c hK5 hK7
          exact hnotH (embed_T_of_core_in_L hm_le_k (by omega) H L hL_deg T K parent hpar_in hleaves hcore)

end Erdos580.Order25Spiders
