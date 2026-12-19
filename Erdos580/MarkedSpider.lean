import Erdos580.HighCycle
import Erdos580.Order25Spiders

open SimpleGraph Erdos580.Spiders
open scoped Classical
namespace Erdos580.HighCycle

/-- Place leaves at low parents in reserved slots before greedy extension. -/
private lemma marked {m n : ℕ} (T : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n))
    (K : Finset (Fin m)) (parent : Fin m → Fin m)
    (hp : ∀ w ∉ K, parent w ∈ K) (hl : ∀ w ∉ K, ∀ z, T.Adj w z → z = parent w)
    (φ : Fin m → Fin n) (hi : Set.InjOn φ K)
    (ha : ∀ x ∈ K, ∀ y ∈ K, T.Adj x y → G.Adj (φ x) (φ y))
    (L : Finset (Fin n)) (hd : ∀ v ∈ L, m - 1 ≤ (G.neighborFinset v).card)
    (tag : Fin m → ℕ) (mark : Fin n → ℕ)
    (hz : ∀ x ∈ K, mark (φ x) = 0)
    (ht : ∀ w ∉ K, tag w ≠ 0)
    (ht' : ∀ x ∉ K, ∀ y ∉ K, tag x = tag y → x = y)
    (hr : ∀ w ∉ K, φ (parent w) ∉ L → ∃ z, G.Adj (φ (parent w)) z ∧ mark z = tag w) :
    T.IsContained G := by
  let A := Finset.univ.filter fun w => w ∈ K ∨ φ (parent w) ∉ L
  have sub : K ⊆ A := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hx⟩
  have he (x) (hx : x ∈ A) (hn : x ∉ K) := hr x hn ((Finset.mem_filter.mp hx).2.resolve_left hn)
  let f (x) := if h : x ∈ A ∧ x ∉ K then (he x h.1 h.2).choose else φ x
  have old (x) (hx : x ∈ K) : f x = φ x := by simp [f,hx]
  have fresh (x) (hx : x ∈ A) (hn : x ∉ K) :
      G.Adj (φ (parent x)) (f x) ∧ mark (f x) = tag x := by
    rw [show f x = _ from dif_pos (show x ∈ A ∧ x ∉ K from ⟨hx,hn⟩)]
    exact (he x hx hn).choose_spec
  have out (x) (hx : x ∉ A) : x ∉ K := fun h => hx (sub h)
  have adj (x) (hx : x ∈ A) (hn : x ∉ K) (y) (h : T.Adj x y) : G.Adj (f x) (f y) := by
    rw [hl x hn y h,old _ (hp x hn)]
    exact (fresh x hx hn).1.symm
  refine Diam5.extend_embedding_leaves T G A parent (fun x hx => sub (hp x (out x hx)))
    (fun x hx => hl x (out x hx)) f ?_ ?_ ?_
  · intro x hx y hy e
    have eq := congrArg mark e
    by_cases h : x ∈ K <;> by_cases k : y ∈ K
    · rw [old x h,old y k] at e
      exact hi h k e
    · rw [old x h,hz x h,(fresh y hy k).2] at eq
      exact (ht y k eq.symm).elim
    · rw [old y k,hz y k,(fresh x hx h).2] at eq
      exact (ht x h eq).elim
    · rw [(fresh x hx h).2,(fresh y hy k).2] at eq
      exact ht' x h y k eq
  · intro x hx y hy h
    by_cases p : x ∈ K
    · by_cases q : y ∈ K
      · rw [old x p,old y q]
        exact ha x p y q h
      exact (adj y hy q x h.symm).symm
    exact adj x hx p y h
  · intro x hx
    rw [old _ (hp x (out x hx))]
    exact hd _ (by by_contra h; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩))

set_option maxHeartbeats 1500000 in
lemma embed_reserved {k m a b d : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hd2 : 2 ≤ d) (hmk : m ≤ k) (_hk1 : 1 ≤ k)
    (H : SimpleGraph (Fin (2 * k))) (L : Finset (Fin (2 * k)))
    (hL_deg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (q₁ : Fin a → Fin (2 * k)) (q₂ : Fin b → Fin (2 * k)) (q₃ : Fin d → Fin (2 * k))
    (mark : Fin (2*k) → ℕ)
    (mz₁ : ∀ i, mark (q₁ i) = 0) (mz₂ : ∀ i, mark (q₂ i) = 0) (mz₃ : ∀ i, mark (q₃ i) = 0)
    (slot1 : ∀ v, v = q₁ ⟨a-1,by omega⟩ → v ∉ L → ∃ z, H.Adj v z ∧ mark z = 1)
    (slot2 : ∀ v, v = q₂ ⟨b-1,by omega⟩ → v ∉ L → ∃ z, H.Adj v z ∧ mark z = 2)
    (slot3 : ∀ v, v = q₃ ⟨d-1,by omega⟩ → v ∉ L → ∃ z, H.Adj v z ∧ mark z = 3)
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
  let tag (x : Fin m) : ℕ := if x = leaf₁ then 1 else if x = leaf₂ then 2 else 3
  apply marked T H K parent hpar_in hleaves φ (fun {_} h {_} k => hφ_inj _ h _ k)
    hφ_adj L (fun v hv => by rw [hL_deg v hv]; omega) tag mark
  · intro x hx
    rcases hK_cover x hx with ⟨i,rfl⟩|⟨j,hj,rfl⟩|⟨l,hl,rfl⟩
    · rw [hφ_p₁,mz₁]
    · rw [hφ_p₂ j hj,mz₂]
    · rw [hφ_p₃ l hl,mz₃]
  · intro x _
    unfold tag
    split_ifs <;> decide
  · intro x hx y hy eq
    have h := (hnotK_iff x).mp hx
    have k := (hnotK_iff y).mp hy
    unfold tag at eq
    split_ifs at eq <;> grind
  · intro w _
    dsimp only [tag,parent]
    split_ifs
    · exact slot1 _ (hφ_p₁ ⟨a-1,by omega⟩)
    · exact slot2 _ (hφ_p₂ ⟨b-1,by omega⟩ (by dsimp; omega))
    · exact slot3 _ (hφ_p₃ ⟨d-1,by omega⟩ (by dsimp; omega))

end Erdos580.HighCycle
