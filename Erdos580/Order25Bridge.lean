import Erdos580.Order25Cover

open SimpleGraph Erdos580.Order25Class
open scoped Classical
namespace Erdos580.Order25Cover

variable {V W : Type*} [Fintype W]

lemma edge_bound {G : SimpleGraph V} (H : SimpleGraph W) (g : W → V)
    (hg : Function.Injective g) (hadj : ∀ a b, H.Adj a b → G.Adj (g a) (g b))
    {n : ℕ} (hn : n ≤ 12) (f : ℕ → V)
    (hcover : ∀ x, ∃ i < n, f i = g x) :
    H.edgeSet.ncard ≤ (actual G f (pool n)).card := by
  let q : ℕ → Sym2 V := fun e => s(f (e / 12), f (e % 12))
  have sub : H.edgeFinset.image (Sym2.map g) ⊆ (actual G f (pool n)).image q := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    induction d using Sym2.ind with
    | _ a b =>
      have hab := hadj a b (SimpleGraph.mem_edgeFinset.mp hd)
      obtain ⟨i,hi,hia⟩ := hcover a
      obtain ⟨j,hj,hjb⟩ := hcover b
      have hne : i ≠ j := by intro h; exact hab.ne (hia.symm.trans ((congrArg f h).trans hjb))
      refine Finset.mem_image.mpr ⟨code i j, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [List.mem_toFinset, pool, List.mem_flatMap]
        rcases lt_or_gt_of_ne hne with h|h
        · exact ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j, by simp [hj,h],rfl⟩⟩
        · exact ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨i, by simp [hi,h],
            by simp [code, min_comm, max_comm]⟩⟩
      · rw [hit_code (by omega) (by omega), hia, hjb]; exact hab
      · simp only [q, code, Sym2.map_mk]
        rw [show (12 * min i j + max i j) / 12 = min i j by omega,
            show (12 * min i j + max i j) % 12 = max i j by omega]
        rcases le_total i j with h|h
        · rw [min_eq_left h, max_eq_right h, hia, hjb]
        · rw [min_eq_right h, max_eq_left h, hia, hjb, Sym2.eq_swap]
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (Sym2.map.injective hg)] at h
  have heq : H.edgeFinset.card = H.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  exact heq ▸ h

lemma extend_order [Fintype V] (hv : Fintype.card V = 12) {c : ℕ} (hc : 0 < c)
    (C : Fin c → V) (hinj : Function.Injective C) :
    ∃ f : ℕ → V, Distinct f ∧ (∀ i : Fin c, f i = C i) ∧ ∀ x, ∃ i < 12, f i = x := by
  have hcl : c ≤ 12 := by
    have := Fintype.card_le_of_injective C hinj
    rwa [Fintype.card_fin, hv] at this
  have aux : ∀ n : ℕ, c ≤ n → n ≤ 12 → ∃ f : ℕ → V,
      (∀ i j : ℕ, i < n → j < n → f i = f j → i = j) ∧ ∀ i : Fin c, f i = C i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      refine ⟨fun i => C ⟨i%c, Nat.mod_lt _ hc⟩, ?_, ?_⟩
      · intro i j hi hj h
        have := congrArg Fin.val (hinj h)
        simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
      · intro i; exact congrArg C (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    | succ n hn ih =>
      intro hle
      obtain ⟨f, hf, he⟩ := ih (by omega)
      have hout : ∃ v, v ∉ (Finset.range n).image f := by
        by_contra! h
        have hsub : Finset.univ ⊆ (Finset.range n).image f := fun v _ => h v
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_univ, hv, Finset.card_range] at this
        omega
      obtain ⟨v,hv'⟩ := hout
      refine ⟨fun i => if i = n then v else f i, ?_, ?_⟩
      · intro i j hi hj h
        dsimp only at h
        split_ifs at h with a b b
        · omega
        · exact (hv' (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), h.symm⟩)).elim
        · exact (hv' (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), h⟩)).elim
        · exact hf i j (by omega) (by omega) h
      · intro i; simp [show i.val ≠ n by omega, he]
  obtain ⟨f,hf,he⟩ := aux 12 hcl le_rfl
  refine ⟨f,hf,he,?_⟩
  have hu : (Finset.range 12).image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_univ, hv]
    intro i hi j hj
    exact hf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  intro x
  simpa using (show x ∈ (Finset.range 12).image f by rw [hu]; simp)

lemma ring_inside {G : SimpleGraph V} {c : ℕ} {C : Fin c → V}
    (hC : Cycles.IsSimpleCycle G c C) (hc : c ≤ 12)
    {f : ℕ → V} (he : ∀ i : Fin c, f i = C i) : Inside G f (ring c) := by
  intro e h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  have hm := Nat.mod_lt (i+1) (show 0 < c by omega)
  rw [hit_code (by omega) (by omega), he ⟨i,hi'⟩, he ⟨_,hm⟩]
  exact hC.2.2 ⟨i,hi'⟩

lemma cycle_maximal {G : SimpleGraph V} {c : ℕ} {C : Fin c → V}
    (hC : Cycles.IsSimpleCycle G c C) (hc : c ≤ 12)
    (hmax : ∀ d > c, ∀ D : Fin d → V, ¬ Cycles.IsSimpleCycle G d D)
    {f : ℕ → V} (hf : Distinct f) (he : ∀ i : Fin c, f i = C i) : Maximal G f c := by
  intro a b hab ha hb
  rw [blocked, decide_eq_true_eq] at hab
  obtain ⟨heq,hout,hac,hbc,hor⟩ := hab
  let z := f (a%12)
  have hz : ∀ i : Fin c, C i ≠ z := by
    intro i hi
    rw [← he] at hi
    have := hf i (a%12) (by omega) (by omega) hi
    omega
  have hc3 : 3 ≤ c := hC.1
  have hno_consec : ∀ i : Fin c, ¬ (G.Adj z (C i) ∧ G.Adj z (C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩)) := by
    intro i ⟨h1, h2⟩
    -- Inserting z between C[i] and C[(i+1)%c] gives a simple cycle of length c + 1!
    let f : Fin (c + 1) → V := fun r =>
      if hr : r.1 = c then z
      else C ⟨(i.1 + 1 + r.1) % c, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab; dsimp only [f] at hab
      split_ifs at hab with ha hb hb'
      · exact Fin.ext (by omega)
      · exact (hz _ hab.symm).elim
      · exact (hz _ hab).elim
      · have h1' := congrArg Fin.val (hC.2.1 hab); dsimp at h1'
        have hd1 : (i.1 + 1 + a.1) % c = if i.1 + 1 + a.1 < c then i.1 + 1 + a.1 else i.1 + 1 + a.1 - c := by
          split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
        have hd2 : (i.1 + 1 + b.1) % c = if i.1 + 1 + b.1 < c then i.1 + 1 + b.1 else i.1 + 1 + b.1 - c := by
          split_ifs with h <;> [exact Nat.mod_eq_of_lt h; (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)])]
        rw [hd1, hd2] at h1'; split_ifs at h1' <;> exact Fin.ext (by omega)
    have hf_adj : ∀ r : Fin (c + 1), G.Adj (f r) (f ⟨(r.1 + 1) % (c + 1), Nat.mod_lt _ (by omega)⟩) := by
      intro r
      by_cases hrc : r.1 = c
      · simp only [f, hrc, ↓reduceDIte, Nat.mod_self, show ¬ (0 = c) by omega]
        rw [show (⟨(i.1 + 1 + 0) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
            ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩ from Fin.ext rfl]
        exact h2
      · by_cases hrm : r.1 + 1 = c
        · have hmod : (r.1 + 1) % (c + 1) = c := by rw [hrm]; exact Nat.mod_eq_of_lt (by omega)
          simp only [f, hrc, ↓reduceDIte, hmod]
          have heq : (i.1 + 1 + r.1) % c = i.1 := by
            have : i.1 + 1 + r.1 = i.1 + c := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          rw [show (⟨(i.1 + 1 + r.1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i from Fin.ext heq]
          exact h1.symm
        · have hmod : (r.1 + 1) % (c + 1) = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [f, hrc, ↓reduceDIte, hmod, hrm]
          have hstep := hC.2.2 ⟨(i.1 + 1 + r.1) % c, Nat.mod_lt _ (by omega)⟩
          have hnext : ((i.1 + 1 + r.1) % c + 1) % c = (i.1 + 1 + (r.1 + 1)) % c := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
          rw [show (⟨(i.1 + 1 + (r.1 + 1)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
              ⟨((i.1 + 1 + r.1) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ from Fin.ext hnext.symm]
          exact hstep
    exact hmax (c + 1) (by omega) f ⟨by omega, hf_inj, hf_adj⟩

  unfold hit at ha hb
  rw [← heq] at hb
  rcases hor with h|h
  · apply hno_consec ⟨a/12,hac⟩
    rw [← he, ← he]; dsimp; rw [h]; exact ⟨ha.symm,hb.symm⟩
  · apply hno_consec ⟨b/12,hbc⟩
    rw [← he, ← he]; dsimp; rw [h]; exact ⟨hb.symm,ha.symm⟩

end Erdos580.Order25Cover

