import Erdos580.Kopylov

/-!
# General Kopylov's Theorem (1977) for Arbitrary Circumference `c ≥ 3`

In this module we formalize the full general **Kopylov Theorem (1977)** for all forbidden
cycle lengths `k ≥ 4` (i.e., circumference `c = k - 1 ≥ 3`) and all orders `N ≥ k`, following
Ruth Luo's short `k`-closure + disintegration proof (*The maximum number of cliques in graphs
without long cycles*, arXiv:1701.07472, 2017) together with a complete self-contained proof of
Kopylov's general path-to-cycle lemma via minimal bridge chains (vines).

## Main results

1. **`kopylov_path_cycle_general`**: in any 2-connected graph `G`, a simple path `P` of length
   `m ≥ 2` with endpoint neighbor sets `A, B` on `P` yields a simple cycle of length at least
   `min (m + 1) (|A| + |B|)`.
2. **`kopylov_2connected_no_C4`**: every 2-connected graph on `N ≥ 4` vertices contains a simple
   cycle of length `≥ 4`.
3. **`kopylov_2connected_general`** / **`kopylov_2connected_edges`**: for all `k ≥ 5` and `N ≥ k`,
   every 2-connected graph on `N` vertices with no simple cycle of length `≥ k` satisfies
   $$e(G) \le \max\big(f(N, k, 2),\; f(N, k, \lfloor (k - 1)/2 \rfloor)\big)$$
   where $f(N, k, a) = \binom{k - a}{2} + a (N - k + a)$.
4. **Corollaries**: `kopylov_2connected_no_C8` (for `N ≥ 8`, in particular `e ≤ 31` at `N = 12`)
   and `kopylov_2connected_no_C9` (for `N ≥ 9`, in particular `e ≤ 38` at `N = 12`).
-/

open SimpleGraph
open scoped Classical

namespace Erdos580.KopylovGeneral

open Erdos580.Kopylov

/-! ### Part 1: List utilities & Walk-to-SimpleList conversion -/

/-- Reversing a simple list preserves `IsSimpleList`. -/
lemma isSimpleList_reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsSimpleList G L) : IsSimpleList G L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have := (hL.2 (L.length - 1 - (i + 1)) (by omega)).symm
  convert this using 2; omega

/-- A simple list yields a `G.Walk` between its first and last elements whose support is the list. -/
lemma walk_of_isSimpleList {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hne : 0 < L.length), IsSimpleList G L →
      ∃ w : G.Walk (L[0]'hne) (L[L.length - 1]'(by omega)),
        ∀ x ∈ w.support, x ∈ L
  | [], hne, _ => by simp at hne
  | [a], _, _ => ⟨Walk.nil, fun x hx => by simpa using hx⟩
  | a :: b :: rest, _, hL => by
    have hadj : G.Adj a b := hL.2 0 (by simp)
    have htail : IsSimpleList G (b :: rest) := by
      refine ⟨(List.nodup_cons.mp hL.1).2, fun i hi => ?_⟩
      have := hL.2 (i + 1) (by simp at hi ⊢; omega)
      simpa using this
    obtain ⟨w, hw⟩ := walk_of_isSimpleList (b :: rest) (by simp) htail
    refine ⟨Walk.cons hadj (by simpa using w), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (hw x hx')

/-- Every `G.Walk u v` contains a simple list from `u` to `v` supported inside `w.support`. -/
lemma simpleList_of_walk {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∃ (L : List V) (hne : 0 < L.length), IsSimpleList G L ∧
      L[0]'hne = u ∧ L[L.length - 1]'(by omega) = v ∧
      ∀ x ∈ L, x ∈ w.support := by
  let p := w.toPath
  refine ⟨p.1.support, by simp [Walk.length_support], ⟨p.2.support_nodup, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact List.isChain_iff_getElem.mp (Walk.isChain_adj_support p.1) i hi
  · exact walk_support_getElem_zero p.1
  · have hlast := Walk.getLast_support p.1
    rwa [List.getLast_eq_getElem] at hlast
  · intro x hx
    exact Walk.support_toPath_subset_support w hx

/-- Support of `w1.append w2` is contained in `w1.support ∪ w2.support`. -/
lemma mem_support_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {z : V} (hz : z ∈ (p.append q).support) :
    z ∈ p.support ∨ z ∈ q.support := by
  rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

/-- Last element of `L₁ ++ L₂` when `L₂` is nonempty. -/
lemma getElem_append_last {V : Type*} (L₁ L₂ : List V) (h2 : 0 < L₂.length) :
    (L₁ ++ L₂)[(L₁ ++ L₂).length - 1]'(by rw [List.length_append]; omega) =
      L₂[L₂.length - 1]'(by omega) := by
  rw [List.getElem_append_right (by rw [List.length_append]; omega)]
  congr 1; rw [List.length_append]; omega

/-- Appending two simple lists that share only their junction vertex (`L₁.last = L₂[0]`). -/
lemma isSimpleList_glue {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List V)
    (h1ne : 0 < L₁.length) (h2ne : 0 < L₂.length)
    (h1 : IsSimpleList G L₁) (h2 : IsSimpleList G L₂)
    (hmatch : L₁[L₁.length - 1]'(by omega) = L₂[0]'h2ne)
    (hdisj : ∀ x ∈ L₁, x ∈ L₂.drop 1 → False) :
    IsSimpleList G (L₁ ++ L₂.drop 1) := by
  have h2tail : IsSimpleList G (L₂.drop 1) := by
    refine ⟨h2.1.drop, fun i hi => ?_⟩
    rw [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    have := h2.2 (1 + i) (by omega)
    convert this using 2; omega
  refine isSimpleList_append L₁ (L₂.drop 1) h1 h2tail (fun x hx1 hx2 => hdisj x hx1 hx2) ?_
  intro _ h2tne
  rw [List.length_drop] at h2tne
  rw [List.getElem_drop, hmatch]
  have := h2.2 0 (by omega)
  convert this using 2

/-! ### Part 2: Minimal Bridge Chains (Vines) & General Kopylov Path-to-Cycle Lemma -/

/-- A `P`-bridge (ear): a simple list `Q` of length `≥ 2` with endpoints `P a` and `P b`
    (`a < b ≤ m`) and all internal vertices disjoint from `im(P)`. -/
structure Bridge {V : Type*} (G : SimpleGraph V) (m : ℕ) (P : Fin (m + 1) → V) where
  a : ℕ
  b : ℕ
  ha_lt_b : a < b
  hb_le : b ≤ m
  Q : List V
  hlen : 2 ≤ Q.length
  hsimple : IsSimpleList G Q
  hstart : Q[0]'(by omega) = P ⟨a, by omega⟩
  hend : Q[Q.length - 1]'(by omega) = P ⟨b, by omega⟩
  hint : ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < Q.length), ∀ k : Fin (m + 1), Q[i]'(by omega) ≠ P k

lemma Bridge.ha_lt {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (br : Bridge G m P) : br.a < m + 1 := by
  have := br.ha_lt_b; have := br.hb_le; omega

lemma Bridge.hb_lt {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (br : Bridge G m P) : br.b < m + 1 := by
  have := br.hb_le; omega

/-- The internal vertices of a bridge `br`: `br.Q` without its two endpoints. -/
def Bridge.intList {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (br : Bridge G m P) : List V :=
  (br.Q.drop 1).take (br.Q.length - 2)

lemma Bridge.mem_intList_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (br : Bridge G m P) (x : V) :
    x ∈ br.intList ↔ ∃ (i : ℕ) (_ : 1 ≤ i) (hi2 : i + 1 < br.Q.length), br.Q[i]'(by omega) = x := by
  unfold Bridge.intList
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj_lt : j < br.Q.length - 2 := by
      rw [List.length_take, List.length_drop] at hj; omega
    rw [List.getElem_take, List.getElem_drop]
    exact ⟨1 + j, by omega, by omega, rfl⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    have hidx : i - 1 < ((br.Q.drop 1).take (br.Q.length - 2)).length := by
      rw [List.length_take, List.length_drop]; omega
    have heq : ((br.Q.drop 1).take (br.Q.length - 2))[i - 1]'hidx = br.Q[i]'(by omega) := by
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx

lemma Bridge.intList_not_mem_P {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (br : Bridge G m P) {x : V} (hx : x ∈ br.intList) (k : Fin (m + 1)) : x ≠ P k := by
  obtain ⟨i, hi1, hi2, rfl⟩ := (br.mem_intList_iff x).mp hx
  exact br.hint i hi1 hi2 k

lemma Bridge.mem_Q_cases {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (br : Bridge G m P) {x : V} (hx : x ∈ br.Q) :
    x = P ⟨br.a, br.ha_lt⟩ ∨ x = P ⟨br.b, br.hb_lt⟩ ∨ x ∈ br.intList := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hi0 : i = 0
  · left; subst hi0; exact br.hstart
  · by_cases hil : i = br.Q.length - 1
    · right; left; subst hil; exact br.hend
    · right; right
      exact (br.mem_intList_iff _).mpr ⟨i, by omega, by omega, rfl⟩

/-- A valid chain of bridges covering `[i_max, j_min]`. -/
def ValidChain {V : Type*} {G : SimpleGraph V} {m : ℕ} {P : Fin (m + 1) → V}
    (i_max j_min : ℕ) (cs : List (Bridge G m P)) : Prop :=
  ∃ hne : 0 < cs.length,
    (cs[0]'hne).a < i_max ∧
    j_min < (cs[cs.length - 1]'(by omega)).b ∧
    ∀ (r : ℕ) (hr : r + 1 < cs.length), (cs[r + 1]'hr).a < (cs[r]'(by omega)).b

/-- Existence of a valid bridge chain in any 2-connected graph whenever `1 ≤ i_max ≤ j_min < m`. -/
lemma exists_valid_chain_from {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) {m : ℕ}
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    (j_min : ℕ) (hjm : j_min < m) :
    ∀ (d : ℕ) (s : ℕ), m - s = d → 1 ≤ s → s ≤ j_min →
      ∃ cs : List (Bridge G m P), ValidChain s j_min cs := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s hds hs1 hsj
    obtain ⟨a, b, ha, hb1, hb2, Q, hQlen, hQs, hQ0, hQlast, hQint⟩ :=
      shortest_bridge_avoiding h2c hP s hs1 (by omega)
    let br : Bridge G m P :=
      { a := a, b := b, ha_lt_b := by omega, hb_le := hb2, Q := Q,
        hlen := hQlen, hsimple := hQs, hstart := hQ0, hend := hQlast, hint := hQint }
    by_cases hbj : j_min < b
    · refine ⟨[br], by simp, ?_, ?_, ?_⟩
      · simpa [br] using ha
      · simpa [br] using hbj
      · intro r hr; simp at hr
    · obtain ⟨cs, hcs_ne, hcs_a0, hcs_bt, hcs_link⟩ :=
        ih (m - b) (by omega) b rfl (by omega) (by omega)
      refine ⟨br :: cs, by simp, ?_, ?_, ?_⟩
      · simpa [br] using ha
      · have hlast : (br :: cs)[(br :: cs).length - 1]'(by simp) = cs[cs.length - 1]'(by omega) := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          cases cs with
          | nil => simp at hcs_ne
          | cons c rest => simp
        rw [hlast]; exact hcs_bt
      · intro r hr
        cases r with
        | zero => simpa [br] using hcs_a0
        | succ r' =>
          have hr' : r' + 1 < cs.length := by simp at hr; omega
          simpa using hcs_link r' hr'

/-- Merging two bridges `br1, br2` that share an internal vertex (when `br1.a < br2.b`) into a
    single bridge from `P br1.a` to `P br2.b`. -/
lemma merge_intersecting_bridges {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    (br1 br2 : Bridge G m P) (hab : br1.a < br2.b)
    (x : V) (hx1 : x ∈ br1.intList) (hx2 : x ∈ br2.intList) :
    ∃ br' : Bridge G m P, br'.a = br1.a ∧ br'.b = br2.b := by
  have ha1_lt := br1.ha_lt
  have hb2_lt := br2.hb_lt
  obtain ⟨p, hp1, hp2, hpx⟩ := (br1.mem_intList_iff x).mp hx1
  obtain ⟨q, hq1, hq2, hqx⟩ := (br2.mem_intList_iff x).mp hx2
  let L1 : List V := br1.Q.take (p + 1)
  let L2 : List V := br2.Q.drop q
  have hL1_len : L1.length = p + 1 := by simp [L1]; omega
  have hL2_len : L2.length = br2.Q.length - q := by simp [L2]
  have hL1_s : IsSimpleList G L1 := by
    refine ⟨br1.hsimple.1.take, fun i hi => ?_⟩
    rw [hL1_len] at hi
    dsimp only [L1]; rw [List.getElem_take, List.getElem_take]
    exact br1.hsimple.2 i (by omega)
  have hL2_s : IsSimpleList G L2 := by
    refine ⟨br2.hsimple.1.drop, fun i hi => ?_⟩
    rw [hL2_len] at hi
    dsimp only [L2]; rw [List.getElem_drop, List.getElem_drop]
    have := br2.hsimple.2 (q + i) (by omega)
    convert this using 2; omega
  obtain ⟨w1, hw1⟩ := walk_of_isSimpleList L1 (by omega) hL1_s
  obtain ⟨w2, hw2⟩ := walk_of_isSimpleList L2 (by omega) hL2_s
  have hL1_0 : L1[0]'(by omega) = P ⟨br1.a, ha1_lt⟩ := by
    dsimp only [L1]; rw [List.getElem_take]; exact br1.hstart
  have hL1_last : L1[L1.length - 1]'(by omega) = x := by
    have hidx : L1.length - 1 = p := by omega
    calc L1[L1.length - 1]'(by omega) = L1[p]'(by omega) := by congr 1
      _ = br1.Q[p]'(by omega) := by dsimp only [L1]; rw [List.getElem_take]
      _ = x := hpx
  have hL2_0 : L2[0]'(by omega) = x := by
    dsimp only [L2]; rw [List.getElem_drop]; simpa using hqx
  have hL2_last : L2[L2.length - 1]'(by omega) = P ⟨br2.b, hb2_lt⟩ := by
    have hidx : q + (L2.length - 1) = br2.Q.length - 1 := by omega
    calc L2[L2.length - 1]'(by omega) = br2.Q[q + (L2.length - 1)]'(by omega) := by
            dsimp only [L2]; rw [List.getElem_drop]
      _ = br2.Q[br2.Q.length - 1]'(by omega) := by congr 1
      _ = P ⟨br2.b, hb2_lt⟩ := br2.hend
  let w : G.Walk (P ⟨br1.a, ha1_lt⟩) (P ⟨br2.b, hb2_lt⟩) :=
    (w1.copy hL1_0 hL1_last).append (w2.copy hL2_0 hL2_last)
  obtain ⟨Q', hQ'ne, hQ's, hQ'0, hQ'last, hQ'sub⟩ := simpleList_of_walk w
  have hQ'len : 2 ≤ Q'.length := by
    by_contra hlt
    have hlen1 : Q'.length = 1 := by omega
    have heq : P ⟨br1.a, ha1_lt⟩ = P ⟨br2.b, hb2_lt⟩ := by
      rw [← hQ'0, ← hQ'last]; congr 1; omega
    have := congrArg Fin.val (hP.1 heq); dsimp at this; omega
  have hQ'int : ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < Q'.length), ∀ k : Fin (m + 1), Q'[i]'(by omega) ≠ P k := by
    intro i hi1 hi2 k heq
    have hmem : Q'[i]'(by omega) ∈ w.support := hQ'sub _ (List.getElem_mem _)
    have hne0 : Q'[i]'(by omega) ≠ P ⟨br1.a, ha1_lt⟩ := by
      rw [← hQ'0]; intro h
      have := (List.Nodup.getElem_inj_iff hQ's.1).mp h; omega
    have hnel : Q'[i]'(by omega) ≠ P ⟨br2.b, hb2_lt⟩ := by
      rw [← hQ'last]; intro h
      have := (List.Nodup.getElem_inj_iff hQ's.1).mp h; omega
    rcases mem_support_append (w1.copy hL1_0 hL1_last) (w2.copy hL2_0 hL2_last) hmem with h1 | h2
    · rw [Walk.support_copy] at h1
      have hmemL1 : Q'[i]'(by omega) ∈ L1 := hw1 _ h1
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmemL1
      rw [hL1_len] at hj
      dsimp only [L1] at hj_eq; rw [List.getElem_take] at hj_eq
      by_cases hj0 : j = 0
      · subst hj0; exact hne0 (hj_eq.symm.trans br1.hstart)
      · exact br1.hint j (by omega) (by omega) k (hj_eq.trans heq)
    · rw [Walk.support_copy] at h2
      have hmemL2 : Q'[i]'(by omega) ∈ L2 := hw2 _ h2
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmemL2
      rw [hL2_len] at hj
      dsimp only [L2] at hj_eq; rw [List.getElem_drop] at hj_eq
      by_cases hjl : q + j = br2.Q.length - 1
      · have hlast2 : br2.Q[q + j]'(by omega) = P ⟨br2.b, hb2_lt⟩ := by
          calc br2.Q[q + j]'(by omega) = br2.Q[br2.Q.length - 1]'(by omega) := by congr 1
            _ = P ⟨br2.b, hb2_lt⟩ := br2.hend
        exact hnel (hj_eq.symm.trans hlast2)
      · exact br2.hint (q + j) (by omega) (by omega) k (hj_eq.trans heq)
  exact ⟨{ a := br1.a, b := br2.b, ha_lt_b := hab, hb_le := br2.hb_le, Q := Q',
           hlen := hQ'len, hsimple := hQ's, hstart := hQ'0, hend := hQ'last, hint := hQ'int }, rfl, rfl⟩

/-- A minimal valid bridge chain satisfies strict ordering of endpoints and pairwise internal
    disjointness of all bridges. -/
lemma min_valid_chain_props {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    {i_max j_min : ℕ} {cs : List (Bridge G m P)}
    (hvalid : ValidChain i_max j_min cs)
    (hmin : ∀ cs' : List (Bridge G m P), ValidChain i_max j_min cs' → cs.length ≤ cs'.length) :
    (∀ h2 : 1 < cs.length, i_max ≤ (cs[1]'h2).a) ∧
    (∀ h2 : 1 < cs.length, (cs[cs.length - 2]'(by omega)).b ≤ j_min) ∧
    (∀ (r : ℕ) (hr : r + 2 < cs.length), (cs[r]'(by omega)).b ≤ (cs[r + 2]'hr).a) ∧
    (∀ (r : ℕ) (hr : r + 1 < cs.length), (cs[r]'(by omega)).b < (cs[r + 1]'hr).b) ∧
    (∀ (r r' : ℕ) (hrr : r < r') (hr' : r' < cs.length) (x : V),
      x ∈ (cs[r]'(by omega)).intList → x ∉ (cs[r']'hr').intList) := by
  obtain ⟨hne, ha0, hbt, hlink⟩ := hvalid
  have h1 : ∀ h2 : 1 < cs.length, i_max ≤ (cs[1]'h2).a := by
    intro h2; by_contra hlt
    have hcs' : ValidChain i_max j_min (cs.drop 1) := by
      refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · rw [List.getElem_drop]; simpa using (by omega : (cs[1]'h2).a < i_max)
      · have hlast : (cs.drop 1)[(cs.drop 1).length - 1]'(by simp; omega) = cs[cs.length - 1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; simp; omega
        rw [hlast]; exact hbt
      · intro r hr
        rw [List.length_drop] at hr
        rw [List.getElem_drop, List.getElem_drop]
        have heq : cs[1 + (r + 1)]'(by omega) = cs[1 + r + 1]'(by omega) := by congr 1
        rw [heq]; exact hlink (1 + r) (by omega)
    have := hmin (cs.drop 1) hcs'
    simp at this; omega
  have h2 : ∀ h2 : 1 < cs.length, (cs[cs.length - 2]'(by omega)).b ≤ j_min := by
    intro hlen2; by_contra hlt
    have hcs' : ValidChain i_max j_min (cs.take (cs.length - 1)) := by
      refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · rw [List.getElem_take]; exact ha0
      · have hlen_t : (cs.take (cs.length - 1)).length = cs.length - 1 := by simp
        have hlast : (cs.take (cs.length - 1))[(cs.take (cs.length - 1)).length - 1]'(by omega) =
            cs[cs.length - 2]'(by omega) := by
          rw [List.getElem_take]; congr 1; omega
        rw [hlast]; omega
      · intro r hr
        rw [List.length_take] at hr
        rw [List.getElem_take, List.getElem_take]
        exact hlink r (by omega)
    have := hmin (cs.take (cs.length - 1)) hcs'
    rw [List.length_take] at this; omega
  have h3 : ∀ (r : ℕ) (hr : r + 2 < cs.length), (cs[r]'(by omega)).b ≤ (cs[r + 2]'hr).a := by
    intro r hr; by_contra hlt
    let cs' : List (Bridge G m P) := cs.take (r + 1) ++ cs.drop (r + 2)
    have hlen' : cs'.length = cs.length - 1 := by simp [cs']; omega
    have hget_l : ∀ (k : ℕ) (hk : k ≤ r), cs'[k]'(by omega) = cs[k]'(by omega) := by
      intro k hk
      dsimp only [cs']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    have hget_r : ∀ (k : ℕ) (hk1 : r + 1 ≤ k) (hk2 : k < cs'.length),
        cs'[k]'hk2 = cs[k + 1]'(by omega) := by
      intro k hk1 hk2
      dsimp only [cs']; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1; simp; omega
    have hcs' : ValidChain i_max j_min cs' := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hget_l 0 (Nat.zero_le r)]; exact ha0
      · rw [hget_r (cs'.length - 1) (by omega) (by omega)]
        have hidx : cs'.length - 1 + 1 = cs.length - 1 := by omega
        have hlast : cs[cs'.length - 1 + 1]'(by omega) = cs[cs.length - 1]'(by omega) := by congr 1
        rw [hlast]; exact hbt
      · intro k hk
        by_cases hkr : k < r
        · rw [hget_l (k + 1) (by omega), hget_l k (by omega)]
          exact hlink k (by omega)
        · by_cases hkeq : k = r
          · subst hkeq
            rw [hget_r (k + 1) (by omega) hk, hget_l k (le_refl k)]
            have heq : cs[k + 1 + 1]'(by omega) = cs[k + 2]'hr := by congr 1
            rw [heq]; omega
          · rw [hget_r (k + 1) (by omega) hk, hget_r k (by omega) (by omega)]
            exact hlink (k + 1) (by omega)
    have := hmin cs' hcs'; omega
  have h4 : ∀ (r : ℕ) (hr : r + 1 < cs.length), (cs[r]'(by omega)).b < (cs[r + 1]'hr).b := by
    intro r hr
    by_cases hlast : r + 2 = cs.length
    · have hle2 := h2 (by omega)
      have heq1 : cs[cs.length - 2]'(by omega) = cs[r]'(by omega) := by congr 1; omega
      have heq2 : cs[cs.length - 1]'(by omega) = cs[r + 1]'hr := by congr 1; omega
      rw [heq1] at hle2; rw [heq2] at hbt; omega
    · have hr2 : r + 2 < cs.length := by omega
      have hgap := h3 r hr2
      have hlk := hlink (r + 1) hr2
      have heq : cs[r + 1 + 1]'hr2 = cs[r + 2]'hr2 := by congr 1
      rw [heq] at hlk; omega
  have hb_mono : ∀ (r r' : ℕ) (hrr : r < r') (hr' : r' < cs.length),
      (cs[r]'(by omega)).b < (cs[r']'hr').b := by
    intro r r' hrr hr'
    induction r' with
    | zero => omega
    | succ k ih =>
      by_cases heq : r = k
      · subst heq; exact h4 r hr'
      · exact (ih (by omega) (by omega)).trans (h4 k hr')
  have h5 : ∀ (r r' : ℕ) (hrr : r < r') (hr' : r' < cs.length) (x : V),
      x ∈ (cs[r]'(by omega)).intList → x ∉ (cs[r']'hr').intList := by
    intro r r' hrr hr' x hx1 hx2
    have hab : (cs[r]'(by omega)).a < (cs[r']'hr').b :=
      (cs[r]'(by omega)).ha_lt_b.trans (hb_mono r r' hrr hr')
    obtain ⟨br', hbr'_a, hbr'_b⟩ :=
      merge_intersecting_bridges hP (cs[r]'(by omega)) (cs[r']'hr') hab x hx1 hx2
    let cs' : List (Bridge G m P) := cs.take r ++ [br'] ++ cs.drop (r' + 1)
    have hlen' : cs'.length = r + 1 + (cs.length - (r' + 1)) := by
      simp [cs']; omega
    have hget_l : ∀ (k : ℕ) (hk : k < r), cs'[k]'(by omega) = cs[k]'(by omega) := by
      intro k hk
      dsimp only [cs']
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_take]
    have hget_m : cs'[r]'(by omega) = br' := by
      dsimp only [cs']
      have htr : (cs.take r).length = r := by simp; omega
      rw [List.getElem_append_left (by simp [htr]), List.getElem_append_right (by rw [htr])]
      simp [htr]
    have hget_r : ∀ (k : ℕ) (hk1 : r < k) (hk2 : k < cs'.length),
        cs'[k]'hk2 = cs[k + (r' - r)]'(by omega) := by
      intro k hk1 hk2
      dsimp only [cs']
      rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1; simp; omega
    have hcs' : ValidChain i_max j_min cs' := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · by_cases hr0 : r = 0
        · subst hr0; rw [hget_m, hbr'_a]; exact ha0
        · rw [hget_l 0 (by omega)]; exact ha0
      · by_cases hr'last : r' + 1 = cs.length
        · have heq : cs'[cs'.length - 1]'(by omega) = br' := by
            calc cs'[cs'.length - 1]'(by omega) = cs'[r]'(by omega) := by congr 1; omega
              _ = br' := hget_m
          rw [heq, hbr'_b]
          have heq2 : cs[r']'hr' = cs[cs.length - 1]'(by omega) := by congr 1; omega
          rw [heq2]; exact hbt
        · rw [hget_r (cs'.length - 1) (by omega) (by omega)]
          have heq : cs[cs'.length - 1 + (r' - r)]'(by omega) = cs[cs.length - 1]'(by omega) := by
            congr 1; omega
          rw [heq]; exact hbt
      · intro k hk
        by_cases hkr1 : k + 1 < r
        · rw [hget_l (k + 1) hkr1, hget_l k (by omega)]; exact hlink k (by omega)
        · by_cases hkeq1 : k + 1 = r
          · have h1' : cs'[k + 1]'hk = br' := by
              calc cs'[k + 1]'hk = cs'[r]'(by omega) := by congr 1
                _ = br' := hget_m
            rw [h1', hget_l k (by omega), hbr'_a]
            have heq : cs[r]'(by omega) = cs[k + 1]'(by omega) := by congr 1; omega
            rw [heq]; exact hlink k (by omega)
          · by_cases hkeq2 : k = r
            · subst hkeq2
              rw [hget_r (k + 1) (by omega) hk, hget_m, hbr'_b]
              have heq : cs[k + 1 + (r' - k)]'(by omega) = cs[r' + 1]'(by omega) := by congr 1; omega
              rw [heq]; exact hlink r' (by omega)
            · rw [hget_r (k + 1) (by omega) hk, hget_r k (by omega) (by omega)]
              have heq : cs[k + 1 + (r' - r)]'(by omega) = cs[(k + (r' - r)) + 1]'(by omega) := by
                congr 1; omega
              rw [heq]; exact hlink (k + (r' - r)) (by omega)
    have := hmin cs' hcs'; omega
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Inductive construction of the two vertex-disjoint vine paths along a minimal bridge chain. -/
lemma vine_two_paths {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    {i_max j_min : ℕ} (hij : i_max ≤ j_min) (hjm : j_min < m)
    {cs : List (Bridge G m P)}
    (hvalid : ValidChain i_max j_min cs)
    (hmin : ∀ cs' : List (Bridge G m P), ValidChain i_max j_min cs' → cs.length ≤ cs'.length) :
    ∃ (W1 W2 : List V) (h1ne : 2 ≤ W1.length) (h2ne : 1 ≤ W2.length),
      IsSimpleList G W1 ∧ IsSimpleList G W2 ∧
      (∀ x ∈ W1, x ∉ W2) ∧
      ((W1[0]'(by omega) = P ⟨(cs[0]'hvalid.1).a, (cs[0]'hvalid.1).ha_lt⟩ ∧
        W2[0]'(by omega) = P ⟨i_max, by omega⟩) ∨
       (W1[0]'(by omega) = P ⟨i_max, by omega⟩ ∧
        W2[0]'(by omega) = P ⟨(cs[0]'hvalid.1).a, (cs[0]'hvalid.1).ha_lt⟩)) ∧
      W1[W1.length - 1]'(by omega) = P ⟨(cs[cs.length - 1]'(by have := hvalid.1; omega)).b, (cs[cs.length - 1]'(by have := hvalid.1; omega)).hb_lt⟩ ∧
      W2[W2.length - 1]'(by omega) = P ⟨j_min, by omega⟩ ∧
      (∀ x ∈ W1 ++ W2, ∀ k : Fin (m + 1), x = P k →
        k.1 = (cs[0]'hvalid.1).a ∨ (i_max ≤ k.1 ∧ k.1 ≤ j_min) ∨
        k.1 = (cs[cs.length - 1]'(by have := hvalid.1; omega)).b) := by
  obtain ⟨hne, ha0, hbt, hlink⟩ := hvalid
  obtain ⟨h1a, h2b, h3gap, h4b, h5disj⟩ := min_valid_chain_props hP ⟨hne, ha0, hbt, hlink⟩ hmin
  let a0 := (cs[0]'hne).a
  have ha0_lt : a0 < m + 1 := (cs[0]'hne).ha_lt
  have hmono_b : ∀ (t : ℕ) (ht : t < cs.length), (cs[0]'hne).b ≤ (cs[t]'ht).b := by
    intro t
    induction t with
    | zero => intro _; exact le_refl _
    | succ t' iht => intro ht; exact (iht (by omega)).trans (le_of_lt (h4b t' ht))
  have hb0_gt_i : i_max < (cs[0]'hne).b := by
    by_cases hlen1 : cs.length = 1
    · have heq : cs[cs.length - 1]'(by omega) = cs[0]'hne := by congr 1; omega
      rw [heq] at hbt; omega
    · have h1 := h1a (by omega)
      have hlk := hlink 0 (by omega)
      have heq : cs[0 + 1]'(by omega) = cs[1]'(by omega) := by congr 1
      rw [heq] at hlk; omega
  let pIdx : (r : ℕ) → r < cs.length → ℕ := fun r _ =>
    if h0 : r = 0 then i_max else (cs[r - 1]'(by omega)).b
  have hpIdx_ge_i : ∀ (r : ℕ) (hr : r < cs.length), i_max ≤ pIdx r hr := by
    intro r hr; dsimp only [pIdx]
    split_ifs with h0
    · exact le_refl _
    · exact le_of_lt (lt_of_lt_of_le hb0_gt_i (hmono_b (r - 1) (by omega)))
  have hpIdx_lt : ∀ (r : ℕ) (hr : r < cs.length), pIdx r hr < m + 1 := by
    intro r hr; dsimp only [pIdx]
    split_ifs with h0
    · omega
    · exact (cs[r - 1]'(by omega)).hb_lt
  have hstep : ∀ (r : ℕ) (hr : r < cs.length),
      ∃ (act pas : List V) (ha_len : 2 ≤ act.length) (hp_len : 1 ≤ pas.length),
        IsSimpleList G act ∧ IsSimpleList G pas ∧
        (∀ x ∈ act, x ∉ pas) ∧
        ((act[0]'(by omega) = P ⟨a0, ha0_lt⟩ ∧ pas[0]'(by omega) = P ⟨i_max, by omega⟩) ∨
         (act[0]'(by omega) = P ⟨i_max, by omega⟩ ∧ pas[0]'(by omega) = P ⟨a0, ha0_lt⟩)) ∧
        act[act.length - 1]'(by omega) = P ⟨(cs[r]'hr).b, (cs[r]'hr).hb_lt⟩ ∧
        pas[pas.length - 1]'(by omega) = P ⟨pIdx r hr, hpIdx_lt r hr⟩ ∧
        (∀ x ∈ act ++ pas,
          (∃ k : Fin (m + 1), x = P k ∧
            (k.1 = a0 ∨ (i_max ≤ k.1 ∧ k.1 ≤ pIdx r hr) ∨ k.1 = (cs[r]'hr).b)) ∨
          (∃ (q : ℕ) (hq : q ≤ r), x ∈ (cs[q]'(by omega)).intList)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      let br0 := cs[0]'hr
      refine ⟨br0.Q, [P ⟨i_max, by omega⟩], br0.hlen, le_refl 1, br0.hsimple,
        ⟨List.nodup_singleton _, fun i hi => by simp at hi⟩, ?_, ?_, br0.hend, ?_, ?_⟩
      · intro x hx1 hx2
        rw [List.mem_singleton] at hx2; subst hx2
        rcases br0.mem_Q_cases hx1 with heq | heq | hint
        · have := congrArg Fin.val (hP.1 heq); dsimp [br0] at this; omega
        · have := congrArg Fin.val (hP.1 heq); dsimp [br0] at this; omega
        · exact br0.intList_not_mem_P hint ⟨i_max, by omega⟩ rfl
      · left; exact ⟨br0.hstart, rfl⟩
      · simp [pIdx]
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases br0.mem_Q_cases hx1 with rfl | rfl | hint
          · left; exact ⟨⟨a0, ha0_lt⟩, rfl, Or.inl rfl⟩
          · left; exact ⟨⟨br0.b, br0.hb_lt⟩, rfl, Or.inr (Or.inr rfl)⟩
          · right; exact ⟨0, le_refl 0, hint⟩
        · rw [List.mem_singleton] at hx2; subst hx2
          left; exact ⟨⟨i_max, by omega⟩, rfl, Or.inr (Or.inl ⟨le_refl _, by simp [pIdx]⟩)⟩
    | succ r ih =>
      intro hr
      have hr0 : r < cs.length := by omega
      obtain ⟨act, pas, ha_len, hp_len, ha_s, hp_s, hdisj, hstarts, ha_end, hp_end, hmem⟩ := ih hr0
      let br_next := cs[r + 1]'hr
      let p_prev := pIdx r hr0
      have hp_ge_imax : i_max ≤ p_prev := hpIdx_ge_i r hr0
      have hp_le_anext : p_prev ≤ br_next.a := by
        dsimp only [p_prev, pIdx]
        split_ifs with h0
        · subst h0; exact h1a hr
        · have hgap := h3gap (r - 1) (by omega)
          have heq : cs[r - 1 + 2]'(by omega) = br_next := by congr 1; omega
          rwa [heq] at hgap
      have hanext_lt_br : br_next.a < (cs[r]'hr0).b := hlink r hr
      have hbr_lt_bnext : (cs[r]'hr0).b < br_next.b := h4b r hr
      have hanext_le : br_next.a ≤ m := by have := br_next.ha_lt_b; have := br_next.hb_le; omega
      let seg : List V := subPathFwd P p_prev br_next.a hanext_le
      have hseg_len : seg.length = br_next.a + 1 - p_prev := subPathFwd_length P p_prev br_next.a hanext_le
      have hseg_s : IsSimpleList G seg := isSimpleList_subPathFwd hP p_prev br_next.a hp_le_anext hanext_le
      have hseg_0 : seg[0]'(by omega) = P ⟨p_prev, hpIdx_lt r hr0⟩ := by
        dsimp only [seg]; rw [subPathFwd_getElem P p_prev br_next.a hp_le_anext hanext_le]; rfl
      have hseg_last : seg[seg.length - 1]'(by omega) = P ⟨br_next.a, br_next.ha_lt⟩ := by
        dsimp only [seg]; rw [subPathFwd_getElem P p_prev br_next.a hp_le_anext hanext_le]
        congr 1; exact Fin.ext (by dsimp; rw [show (subPathFwd P p_prev br_next.a hanext_le).length = br_next.a + 1 - p_prev from subPathFwd_length ..]; omega)
      have hseg_tail_mem : ∀ x ∈ seg.drop 1, ∃ k : Fin (m + 1), p_prev < k.1 ∧ k.1 ≤ br_next.a ∧ x = P k := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_drop, hseg_len] at hj
        rw [List.getElem_drop]
        dsimp only [seg]
        rw [subPathFwd_getElem P p_prev br_next.a hp_le_anext hanext_le]
        exact ⟨⟨p_prev + (1 + j), by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
      have hseg_disj_ap : ∀ x ∈ act ++ pas, x ∈ seg.drop 1 → False := by
        intro x hxap hxseg
        obtain ⟨k, hk1, hk2, rfl⟩ := hseg_tail_mem x hxseg
        rcases hmem (P k) hxap with ⟨k', heq, hcases⟩ | ⟨q, hq, hint⟩
        · have hk' := congrArg Fin.val (hP.1 heq)
          rcases hcases with h | ⟨_, h⟩ | h <;> omega
        · exact (cs[q]'(by omega)).intList_not_mem_P hint k rfl
      let pas_ext : List V := pas ++ seg.drop 1
      have hpas_ext_s : IsSimpleList G pas_ext :=
        isSimpleList_glue pas seg (by omega) (by omega) hp_s hseg_s
          (by rw [hp_end, hseg_0]) (fun x hx1 hx2 => hseg_disj_ap x (List.mem_append_right _ hx1) hx2)
      have hpas_ext_len : pas_ext.length = pas.length + (seg.length - 1) := by simp [pas_ext]
      have hpas_ext_end : pas_ext[pas_ext.length - 1]'(by omega) = P ⟨br_next.a, br_next.ha_lt⟩ := by
        by_cases hdt : (seg.drop 1).length = 0
        · have heqa : p_prev = br_next.a := by rw [List.length_drop, hseg_len] at hdt; omega
          have hnil : seg.drop 1 = [] := List.eq_nil_of_length_eq_zero hdt
          have hidx : pas_ext[pas_ext.length - 1]'(by omega) = pas[pas.length - 1]'(by omega) := by
            simp [pas_ext, hnil]
          rw [hidx, hp_end]; exact congrArg P (Fin.ext heqa)
        · dsimp only [pas_ext]
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          have h1 : (pas ++ seg.drop 1).length - 1 - pas.length = (seg.drop 1).length - 1 := by
            rw [List.length_append]; omega
          simp only [h1, List.getElem_drop]
          have hdt_pos : 0 < (seg.drop 1).length := Nat.pos_of_ne_zero hdt
          have h2 : 1 + ((seg.drop 1).length - 1) = seg.length - 1 := by rw [List.length_drop] at hdt_pos ⊢; omega
          calc seg[1 + ((seg.drop 1).length - 1)]'(by omega) = seg[seg.length - 1]'(by omega) := by congr 1
            _ = P ⟨br_next.a, br_next.ha_lt⟩ := hseg_last
      have hbr_tail_cases : ∀ x ∈ br_next.Q.drop 1, x = P ⟨br_next.b, br_next.hb_lt⟩ ∨ x ∈ br_next.intList := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_drop] at hj
        rw [List.getElem_drop]
        by_cases hjl : 1 + j = br_next.Q.length - 1
        · left
          calc br_next.Q[1 + j]'(by omega) = br_next.Q[br_next.Q.length - 1]'(by omega) := by congr 1
            _ = P ⟨br_next.b, br_next.hb_lt⟩ := br_next.hend
        · right; exact (br_next.mem_intList_iff _).mpr ⟨1 + j, by omega, by omega, rfl⟩
      have hbr_disj_ap : ∀ x ∈ act ++ pas, x ∈ br_next.Q.drop 1 → False := by
        intro x hxap hxbr
        rcases hbr_tail_cases x hxbr with rfl | hint_next
        · rcases hmem _ hxap with ⟨k', heq, hcases⟩ | ⟨q, hq, hint⟩
          · have hk' := congrArg Fin.val (hP.1 heq); dsimp at hk'
            rcases hcases with h | ⟨_, h⟩ | h <;> omega
          · exact (cs[q]'(by omega)).intList_not_mem_P hint ⟨br_next.b, br_next.hb_lt⟩ rfl
        · rcases hmem x hxap with ⟨k', rfl, _⟩ | ⟨q, hq, hint⟩
          · exact br_next.intList_not_mem_P hint_next k' rfl
          · exact h5disj q (r + 1) (by omega) hr x hint hint_next
      have hbr_disj_seg : ∀ x ∈ seg.drop 1, x ∈ br_next.Q.drop 1 → False := by
        intro x hxseg hxbr
        obtain ⟨k, _, hk2, rfl⟩ := hseg_tail_mem x hxseg
        rcases hbr_tail_cases (P k) hxbr with heq | hint_next
        · have := congrArg Fin.val (hP.1 heq); dsimp at this
          have := br_next.ha_lt_b; omega
        · exact br_next.intList_not_mem_P hint_next k rfl
      let new_act : List V := pas_ext ++ br_next.Q.drop 1
      have hnew_act_s : IsSimpleList G new_act :=
        isSimpleList_glue pas_ext br_next.Q (by omega) (by have := br_next.hlen; omega)
          hpas_ext_s br_next.hsimple (by rw [hpas_ext_end, br_next.hstart])
          (fun x hx1 hx2 => by
            rcases List.mem_append.mp hx1 with hxpas | hxseg
            · exact hbr_disj_ap x (List.mem_append_right _ hxpas) hx2
            · exact hbr_disj_seg x hxseg hx2)
      have hnew_act_len : 2 ≤ new_act.length := by
        have := br_next.hlen; simp [new_act]; omega
      have hnew_disj : ∀ x ∈ new_act, x ∉ act := by
        intro x hxna hxact
        rcases List.mem_append.mp hxna with hxpe | hxbr
        · rcases List.mem_append.mp hxpe with hxpas | hxseg
          · exact hdisj x hxact hxpas
          · exact hseg_disj_ap x (List.mem_append_left _ hxact) hxseg
        · exact hbr_disj_ap x (List.mem_append_left _ hxact) hxbr
      have hnew_act_0 : new_act[0]'(by omega) = pas[0]'(by omega) := by
        dsimp only [new_act, pas_ext]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      have hnew_act_end : new_act[new_act.length - 1]'(by omega) = P ⟨br_next.b, br_next.hb_lt⟩ := by
        have hbtne : 0 < (br_next.Q.drop 1).length := by have := br_next.hlen; simp; omega
        dsimp only [new_act]
        rw [getElem_append_last pas_ext (br_next.Q.drop 1) hbtne, List.getElem_drop]
        have h2 : 1 + ((br_next.Q.drop 1).length - 1) = br_next.Q.length - 1 := by rw [List.length_drop] at hbtne ⊢; omega
        calc br_next.Q[1 + ((br_next.Q.drop 1).length - 1)]'(by have := br_next.hlen; omega) = br_next.Q[br_next.Q.length - 1]'(by have := br_next.hlen; omega) := by congr 1
          _ = P ⟨br_next.b, br_next.hb_lt⟩ := br_next.hend
      refine ⟨new_act, act, hnew_act_len, by omega, hnew_act_s, ha_s, hnew_disj, ?_, hnew_act_end, ?_, ?_⟩
      · rw [hnew_act_0]
        rcases hstarts with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · right; exact ⟨hB, hA⟩
        · left; exact ⟨hB, hA⟩
      · simpa [pIdx] using ha_end
      · intro x hx
        have hnew_p : pIdx (r + 1) hr = (cs[r]'hr0).b := by simp [pIdx]
        rcases List.mem_append.mp hx with hxna | hxact
        · rcases List.mem_append.mp hxna with hxpe | hxbr
          · rcases List.mem_append.mp hxpe with hxpas | hxseg
            · rcases hmem x (List.mem_append_right _ hxpas) with ⟨k, heq, hcases⟩ | ⟨q, hq, hint⟩
              · left; refine ⟨k, heq, ?_⟩
                rcases hcases with h | ⟨h1, h2⟩ | h
                · exact Or.inl h
                · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · right; exact ⟨q, by omega, hint⟩
            · obtain ⟨k, hk1, hk2, rfl⟩ := hseg_tail_mem x hxseg
              left; exact ⟨k, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
          · rcases hbr_tail_cases x hxbr with rfl | hint_next
            · left; exact ⟨⟨br_next.b, br_next.hb_lt⟩, rfl, Or.inr (Or.inr rfl)⟩
            · right; exact ⟨r + 1, le_refl _, hint_next⟩
        · rcases hmem x (List.mem_append_left _ hxact) with ⟨k, heq, hcases⟩ | ⟨q, hq, hint⟩
          · left; refine ⟨k, heq, ?_⟩
            rcases hcases with h | ⟨h1, h2⟩ | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h1, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · right; exact ⟨q, by omega, hint⟩
  -- Finish at r = cs.length - 1: extend pas from pIdx (t - 1) to j_min!
  have ht_lt : cs.length - 1 < cs.length := by omega
  obtain ⟨act, pas, ha_len, hp_len, ha_s, hp_s, hdisj, hstarts, ha_end, hp_end, hmem⟩ :=
    hstep (cs.length - 1) ht_lt
  let p_last := pIdx (cs.length - 1) ht_lt
  have hp_ge_i : i_max ≤ p_last := hpIdx_ge_i (cs.length - 1) ht_lt
  have hp_le_j : p_last ≤ j_min := by
    dsimp only [p_last, pIdx]
    split_ifs with h0
    · exact hij
    · have h2b' := h2b (by omega)
      have heq : cs[cs.length - 1 - 1]'(by omega) = cs[cs.length - 2]'(by omega) := by congr 1
      rwa [heq]
  let tailSeg : List V := subPathFwd P p_last j_min (by omega)
  have hts_len : tailSeg.length = j_min + 1 - p_last := subPathFwd_length P p_last j_min (by omega)
  have hts_s : IsSimpleList G tailSeg := isSimpleList_subPathFwd hP p_last j_min hp_le_j (by omega)
  have hts_0 : tailSeg[0]'(by omega) = P ⟨p_last, hpIdx_lt (cs.length - 1) ht_lt⟩ := by
    dsimp only [tailSeg]; rw [subPathFwd_getElem P p_last j_min hp_le_j (by omega)]; rfl
  have hts_last : tailSeg[tailSeg.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
    dsimp only [tailSeg]; rw [subPathFwd_getElem P p_last j_min hp_le_j (by omega)]
    congr 1; exact Fin.ext (by dsimp; rw [show (subPathFwd P p_last j_min (by omega)).length = j_min + 1 - p_last from subPathFwd_length ..]; omega)
  have hts_tail_mem : ∀ x ∈ tailSeg.drop 1, ∃ k : Fin (m + 1), p_last < k.1 ∧ k.1 ≤ j_min ∧ x = P k := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop, hts_len] at hj
    rw [List.getElem_drop]
    dsimp only [tailSeg]; rw [subPathFwd_getElem P p_last j_min hp_le_j (by omega)]
    exact ⟨⟨p_last + (1 + j), by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
  have hts_disj_ap : ∀ x ∈ act ++ pas, x ∈ tailSeg.drop 1 → False := by
    intro x hxap hxts
    obtain ⟨k, hk1, hk2, rfl⟩ := hts_tail_mem x hxts
    rcases hmem (P k) hxap with ⟨k', heq, hcases⟩ | ⟨q, hq, hint⟩
    · have hk' := congrArg Fin.val (hP.1 heq)
      rcases hcases with h | ⟨_, h⟩ | h <;> omega
    · exact (cs[q]'(by omega)).intList_not_mem_P hint k rfl
  let W2 : List V := pas ++ tailSeg.drop 1
  have hW2_s : IsSimpleList G W2 :=
    isSimpleList_glue pas tailSeg (by omega) (by omega) hp_s hts_s
      (by rw [hp_end, hts_0]) (fun x hx1 hx2 => hts_disj_ap x (List.mem_append_right _ hx1) hx2)
  have hW2_len : W2.length = pas.length + (tailSeg.length - 1) := by simp [W2]
  have hW2_0 : W2[0]'(by omega) = pas[0]'(by omega) := by
    dsimp only [W2]; rw [List.getElem_append_left (by omega)]
  have hW2_end : W2[W2.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
    by_cases hdt : (tailSeg.drop 1).length = 0
    · have heqj : p_last = j_min := by rw [List.length_drop, hts_len] at hdt; omega
      have hnil : tailSeg.drop 1 = [] := List.eq_nil_of_length_eq_zero hdt
      have hidx : W2[W2.length - 1]'(by omega) = pas[pas.length - 1]'(by omega) := by
        simp [W2, hnil]
      rw [hidx, hp_end]; exact congrArg P (Fin.ext heqj)
    · dsimp only [W2]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      have h1 : (pas ++ tailSeg.drop 1).length - 1 - pas.length = (tailSeg.drop 1).length - 1 := by
        rw [List.length_append]; omega
      simp only [h1, List.getElem_drop]
      have hdt_pos : 0 < (tailSeg.drop 1).length := Nat.pos_of_ne_zero hdt
      have h2 : 1 + ((tailSeg.drop 1).length - 1) = tailSeg.length - 1 := by rw [List.length_drop] at hdt_pos ⊢; omega
      calc tailSeg[1 + ((tailSeg.drop 1).length - 1)]'(by omega) = tailSeg[tailSeg.length - 1]'(by omega) := by congr 1
        _ = P ⟨j_min, by omega⟩ := hts_last
  have hW_disj : ∀ x ∈ act, x ∉ W2 := by
    intro x hxa hxw2
    rcases List.mem_append.mp hxw2 with hxpas | hxts
    · exact hdisj x hxa hxpas
    · exact hts_disj_ap x (List.mem_append_left _ hxa) hxts
  refine ⟨act, W2, ha_len, by omega, ha_s, hW2_s, hW_disj, ?_, ha_end, hW2_end, ?_⟩
  · rw [hW2_0]; exact hstarts
  · intro x hx k hxk
    rcases List.mem_append.mp hx with hxa | hxw2
    · rcases hmem x (List.mem_append_left _ hxa) with ⟨k', heq, hcases⟩ | ⟨q, hq, hint⟩
      · have hk' := congrArg Fin.val (hP.1 (hxk.symm.trans heq))
        rcases hcases with h | ⟨h1, h2⟩ | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (by omega))
      · exact False.elim ((cs[q]'(by omega)).intList_not_mem_P hint k hxk)
    · rcases List.mem_append.mp hxw2 with hxpas | hxts
      · rcases hmem x (List.mem_append_right _ hxpas) with ⟨k', heq, hcases⟩ | ⟨q, hq, hint⟩
        · have hk' := congrArg Fin.val (hP.1 (hxk.symm.trans heq))
          rcases hcases with h | ⟨h1, h2⟩ | h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr (by omega))
        · exact False.elim ((cs[q]'(by omega)).intList_not_mem_P hint k hxk)
      · obtain ⟨k', hk1, hk2, heq⟩ := hts_tail_mem x hxts
        have hk' := congrArg Fin.val (hP.1 (hxk.symm.trans heq))
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- Helper: closing the 4-part vine cycle (`L1 ++ W1.drop 1 ++ L2.drop 1 ++ W2mid`) into a
    simple cycle of length `≥ min (m + 1) (A.card + B.card)`. Extracted as a standalone lemma
    to keep tactic elaboration fast and lightweight. -/
private lemma glue_vine_cycle {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    {i_max j_min a0 bt s1 s2 aCard bCard : ℕ}
    (ha0_lt : a0 < i_max) (hij : i_max ≤ j_min) (hbt_gt : j_min < bt) (hbt_le : bt ≤ m)
    (hs1 : s1 ≤ i_max) (hs2 : s2 ≤ i_max) (hs_set : (s1 = a0 ∧ s2 = i_max) ∨ (s1 = i_max ∧ s2 = a0))
    (ha_pos : 1 ≤ aCard) (hb_pos : 1 ≤ bCard)
    (W1 W2 L1 L2 : List V)
    (hW1_len : 2 ≤ W1.length) (hW2_len : 1 ≤ W2.length)
    (hW1_s : IsSimpleList G W1) (hW2_s : IsSimpleList G W2)
    (hW_disj : ∀ x ∈ W1, x ∉ W2)
    (hW1_0 : W1[0]'(by omega) = P ⟨s1, by omega⟩)
    (hW2_0 : W2[0]'(by omega) = P ⟨s2, by omega⟩)
    (hW1_end : W1[W1.length - 1]'(by omega) = P ⟨bt, by omega⟩)
    (hW2_end : W2[W2.length - 1]'(by omega) = P ⟨j_min, by omega⟩)
    (hW_memP : ∀ x ∈ W1 ++ W2, ∀ k : Fin (m + 1), x = P k →
      k.1 = a0 ∨ (i_max ≤ k.1 ∧ k.1 ≤ j_min) ∨ k.1 = bt)
    (hL1_s : IsSimpleList G L1) (hL1_len : aCard + 1 ≤ L1.length)
    (hL1_sub : ∀ x ∈ L1, ∃ k : Fin (m + 1), k.1 ≤ i_max ∧ P k = x)
    (hL1_0 : L1[0]'(by omega) = P ⟨s2, by omega⟩)
    (hL1_last : L1[L1.length - 1]'(by omega) = P ⟨s1, by omega⟩)
    (hL2_s : IsSimpleList G L2) (hL2_len : bCard + 1 ≤ L2.length)
    (hL2_sub : ∀ x ∈ L2, ∃ k : Fin (m + 1), j_min ≤ k.1 ∧ P k = x)
    (hL2_0 : L2[0]'(by omega) = P ⟨bt, by omega⟩)
    (hL2_last : L2[L2.length - 1]'(by omega) = P ⟨j_min, by omega⟩) :
    ∃ (len : ℕ) (f : Fin len → V),
      min (m + 1) (aCard + bCard) ≤ len ∧ Cycles.IsSimpleCycle G len f := by
  -- Step 1: C1 = L1 ++ W1.drop 1 (from P s2 to P bt)
  have hL1_W1_disj : ∀ x ∈ L1, x ∈ W1.drop 1 → False := by
    intro x hx1 hxw1
    obtain ⟨k, hk_le, rfl⟩ := hL1_sub x hx1
    have hxw1_mem : P k ∈ W1 := List.mem_of_mem_drop hxw1
    have hcases := hW_memP (P k) (List.mem_append_left _ hxw1_mem) k rfl
    have hne_s1 : P k ≠ P ⟨s1, by omega⟩ := by
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxw1
      rw [List.length_drop] at hj; rw [List.getElem_drop] at hj_eq
      rw [← hW1_0, ← hj_eq]
      intro h; have := (List.Nodup.getElem_inj_iff hW1_s.1).mp h; omega
    have hne_s2 : P k ≠ P ⟨s2, by omega⟩ := by
      intro h; rw [← hW2_0] at h
      exact hW_disj (P k) hxw1_mem (h ▸ List.getElem_mem (by omega))
    rcases hcases with h | ⟨h1, _⟩ | h
    · rcases hs_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_s1 (congrArg P (Fin.ext h))
      · exact hne_s2 (congrArg P (Fin.ext h))
    · have heqi : k.1 = i_max := by omega
      rcases hs_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_s2 (congrArg P (Fin.ext heqi))
      · exact hne_s1 (congrArg P (Fin.ext heqi))
    · omega
  let C1 : List V := L1 ++ W1.drop 1
  have hC1_s : IsSimpleList G C1 :=
    isSimpleList_glue L1 W1 (by omega) (by omega) hL1_s hW1_s (by rw [hL1_last, hW1_0]) hL1_W1_disj
  have hC1_len : C1.length = L1.length + (W1.length - 1) := by simp [C1]
  have hC1_0 : C1[0]'(by omega) = P ⟨s2, by omega⟩ := by
    dsimp only [C1]; rw [List.getElem_append_left (by omega)]; exact hL1_0
  have hC1_last : C1[C1.length - 1]'(by omega) = P ⟨bt, by omega⟩ := by
    dsimp only [C1]
    rw [List.getElem_append_right (by rw [List.length_append, List.length_drop]; omega)]
    have h1 : (L1 ++ W1.drop 1).length - 1 - L1.length = (W1.drop 1).length - 1 := by
      rw [List.length_append, List.length_drop]; omega
    simp only [h1, List.getElem_drop]
    have h2 : 1 + ((W1.drop 1).length - 1) = W1.length - 1 := by rw [List.length_drop]; omega
    calc W1[1 + ((W1.drop 1).length - 1)]'(by omega) = W1[W1.length - 1]'(by omega) := by congr 1
      _ = P ⟨bt, by omega⟩ := hW1_end
  by_cases hW2_one : W2.length = 1
  · -- Case A: W2 = [P s2] = [P j_min]
    have hs2_eq_j : P ⟨s2, by omega⟩ = P ⟨j_min, by omega⟩ := by
      rw [← hW2_0, ← hW2_end]; congr 1; omega
    let L2mid : List V := (L2.drop 1).take (L2.length - 2)
    have hL2mid_len : L2mid.length = L2.length - 2 := by simp [L2mid]; omega
    have hL2mid_s : IsSimpleList G L2mid := by
      refine ⟨hL2_s.1.drop.take, fun i hi => ?_⟩
      rw [hL2mid_len] at hi
      dsimp only [L2mid]; rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
      have := hL2_s.2 (1 + i) (by omega); convert this using 2; omega
    have hC1_L2mid_disj : ∀ x ∈ C1, x ∈ L2mid → False := by
      intro x hxc1 hxl2
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxl2
      rw [hL2mid_len] at hj
      dsimp only [L2mid] at hj_eq; rw [List.getElem_take, List.getElem_drop] at hj_eq
      have hx_in_L2 : x ∈ L2 := hj_eq ▸ List.getElem_mem (by omega)
      obtain ⟨k, hk_ge, rfl⟩ := hL2_sub x hx_in_L2
      have hne_bt : P k ≠ P ⟨bt, by omega⟩ := by
        rw [← hL2_0, ← hj_eq]; intro h
        have := (List.Nodup.getElem_inj_iff hL2_s.1).mp h; omega
      have hne_j : P k ≠ P ⟨j_min, by omega⟩ := by
        rw [← hL2_last, ← hj_eq]; intro h
        have := (List.Nodup.getElem_inj_iff hL2_s.1).mp h; omega
      rcases List.mem_append.mp hxc1 with hxl1 | hxw1
      · obtain ⟨k', hk'_le, heq⟩ := hL1_sub (P k) hxl1
        have := congrArg Fin.val (hP.1 heq)
        exact hne_j (congrArg P (Fin.ext (by dsimp; omega)))
      · have hcases := hW_memP (P k) (List.mem_append_left _ (List.mem_of_mem_drop hxw1)) k rfl
        rcases hcases with h | ⟨_, h2⟩ | h
        · omega
        · exact hne_j (congrArg P (Fin.ext (by dsimp; omega)))
        · exact hne_bt (congrArg P (Fin.ext h))
    let Cyc : List V := C1 ++ L2mid
    have hCyc_s : IsSimpleList G Cyc := by
      refine isSimpleList_append C1 L2mid hC1_s hL2mid_s (fun x hx1 hx2 => hC1_L2mid_disj x hx1 hx2) ?_
      intro _ hmidne
      rw [hC1_last]
      have h1 : L2mid[0]'hmidne = L2[1]'(by omega) := by
        dsimp only [L2mid]; rw [List.getElem_take, List.getElem_drop]
      rw [h1, ← hL2_0]
      exact hL2_s.2 0 (by omega)
    have hCyc_len : Cyc.length = L1.length + W1.length + L2.length - 3 := by
      simp [Cyc, hC1_len, hL2mid_len]; omega
    have hCyc_close : G.Adj (Cyc[Cyc.length - 1]'(by omega)) (Cyc[0]'(by omega)) := by
      have h0 : Cyc[0]'(by omega) = P ⟨j_min, by omega⟩ := by
        dsimp only [Cyc]; rw [List.getElem_append_left (by omega), hC1_0, hs2_eq_j]
      rw [h0]
      by_cases hmid0 : L2mid.length = 0
      · have hL2_2 : L2.length = 2 := by omega
        have hlast : Cyc[Cyc.length - 1]'(by omega) = P ⟨bt, by omega⟩ := by
          dsimp only [Cyc]
          rw [List.getElem_append_left (by rw [List.length_append, hmid0]; omega)]
          calc C1[(C1 ++ L2mid).length - 1]'(by rw [List.length_append, hmid0]; omega) =
              C1[C1.length - 1]'(by omega) := by congr 1; rw [List.length_append, hmid0]; omega
            _ = P ⟨bt, by omega⟩ := hC1_last
        rw [hlast, ← hL2_0]
        have h1 : P ⟨j_min, by omega⟩ = L2[1]'(by omega) := by
          rw [← hL2_last]; congr 1; omega
        rw [h1]; exact hL2_s.2 0 (by omega)
      · have hmid_pos : 0 < L2mid.length := Nat.pos_of_ne_zero hmid0
        have hlast : Cyc[Cyc.length - 1]'(by omega) = L2[L2.length - 2]'(by omega) := by
          dsimp only [Cyc]
          rw [getElem_append_last C1 L2mid hmid_pos]
          have h1 : L2mid[L2mid.length - 1]'(by omega) = L2[1 + (L2mid.length - 1)]'(by omega) := by
            dsimp only [L2mid]; rw [List.getElem_take, List.getElem_drop]
          rw [h1]; congr 1; omega
        rw [hlast, ← hL2_last]
        have := hL2_s.2 (L2.length - 2) (by omega)
        convert this using 2; omega
    exact ⟨Cyc.length, _, by omega, isSimpleCycle_of_list Cyc (by omega) hCyc_s.1 hCyc_s.2 hCyc_close⟩
  · -- Case B: 2 ≤ W2.length
    have hW2_ge2 : 2 ≤ W2.length := by omega
    have hs2_ne_j : P ⟨s2, by omega⟩ ≠ P ⟨j_min, by omega⟩ := by
      rw [← hW2_0, ← hW2_end]; intro h
      have := (List.Nodup.getElem_inj_iff hW2_s.1).mp h; omega
    have hs2_lt_j : s2 < j_min := by
      have : s2 ≠ j_min := fun h => hs2_ne_j (congrArg P (Fin.ext h))
      omega
    have hC1_L2_disj : ∀ x ∈ C1, x ∈ L2.drop 1 → False := by
      intro x hxc1 hxl2
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxl2
      rw [List.length_drop] at hj; rw [List.getElem_drop] at hj_eq
      have hx_in_L2 : x ∈ L2 := hj_eq ▸ List.getElem_mem (by omega)
      obtain ⟨k, hk_ge, rfl⟩ := hL2_sub x hx_in_L2
      have hne_bt : P k ≠ P ⟨bt, by omega⟩ := by
        rw [← hL2_0, ← hj_eq]; intro h
        have := (List.Nodup.getElem_inj_iff hL2_s.1).mp h; omega
      rcases List.mem_append.mp hxc1 with hxl1 | hxw1
      · obtain ⟨k', hk'_le, heq⟩ := hL1_sub (P k) hxl1
        have hk' := congrArg Fin.val (hP.1 heq)
        have hs1_eq_j : s1 = j_min := by
          rcases hs_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have hmem1 : P ⟨j_min, by omega⟩ ∈ W1 := by
          have : P ⟨s1, by omega⟩ = P ⟨j_min, by omega⟩ := congrArg P (Fin.ext hs1_eq_j)
          rw [← this, ← hW1_0]; exact List.getElem_mem (by omega)
        have hmem2 : P ⟨j_min, by omega⟩ ∈ W2 := by
          rw [← hW2_end]; exact List.getElem_mem (by omega)
        exact hW_disj _ hmem1 hmem2
      · have hcases := hW_memP (P k) (List.mem_append_left _ (List.mem_of_mem_drop hxw1)) k rfl
        rcases hcases with h | ⟨_, h2⟩ | h
        · omega
        · have hkj : k.1 = j_min := by omega
          have hmem1 : P ⟨j_min, by omega⟩ ∈ W1 := by
            have : P k = P ⟨j_min, by omega⟩ := congrArg P (Fin.ext hkj)
            exact this ▸ List.mem_of_mem_drop hxw1
          have hmem2 : P ⟨j_min, by omega⟩ ∈ W2 := by
            rw [← hW2_end]; exact List.getElem_mem (by omega)
          exact hW_disj _ hmem1 hmem2
        · exact hne_bt (congrArg P (Fin.ext h))
    let C2 : List V := C1 ++ L2.drop 1
    have hC2_s : IsSimpleList G C2 :=
      isSimpleList_glue C1 L2 (by omega) (by omega) hC1_s hL2_s (by rw [hC1_last, hL2_0]) hC1_L2_disj
    have hC2_len : C2.length = L1.length + (W1.length - 1) + (L2.length - 1) := by
      simp [C2, hC1_len]
    have hC2_0 : C2[0]'(by omega) = P ⟨s2, by omega⟩ := by
      dsimp only [C2]; rw [List.getElem_append_left (by omega)]; exact hC1_0
    have hC2_last : C2[C2.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
      have hL2drop_pos : 0 < (L2.drop 1).length := by rw [List.length_drop]; omega
      dsimp only [C2]
      rw [getElem_append_last C1 (L2.drop 1) hL2drop_pos, List.getElem_drop]
      have h2 : 1 + ((L2.drop 1).length - 1) = L2.length - 1 := by rw [List.length_drop] at hL2drop_pos ⊢; omega
      calc L2[1 + ((L2.drop 1).length - 1)]'(by omega) = L2[L2.length - 1]'(by omega) := by congr 1
        _ = P ⟨j_min, by omega⟩ := hL2_last
    let W2r : List V := W2.reverse
    have hW2r_s : IsSimpleList G W2r := isSimpleList_reverse hW2_s
    have hW2r_len : W2r.length = W2.length := List.length_reverse
    have hW2r_0 : W2r[0]'(by omega) = P ⟨j_min, by omega⟩ := by
      dsimp only [W2r]; rw [List.getElem_reverse]; simpa using hW2_end
    have hW2r_last : W2r[W2r.length - 1]'(by omega) = P ⟨s2, by omega⟩ := by
      dsimp only [W2r]; rw [List.getElem_reverse]
      calc W2[W2.length - 1 - (W2.reverse.length - 1)]'(by simp; omega) = W2[0]'(by omega) := by
              congr 1; simp
        _ = P ⟨s2, by omega⟩ := hW2_0
    let W2mid : List V := (W2r.drop 1).take (W2.length - 2)
    have hW2mid_len : W2mid.length = W2.length - 2 := by simp [W2mid, hW2r_len]; omega
    have hW2mid_s : IsSimpleList G W2mid := by
      refine ⟨hW2r_s.1.drop.take, fun i hi => ?_⟩
      rw [hW2mid_len] at hi
      dsimp only [W2mid]; rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
      have := hW2r_s.2 (1 + i) (by omega); convert this using 2; omega
    have hC2_W2mid_disj : ∀ x ∈ C2, x ∈ W2mid → False := by
      intro x hxc2 hxwm
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxwm
      rw [hW2mid_len] at hj
      dsimp only [W2mid] at hj_eq; rw [List.getElem_take, List.getElem_drop] at hj_eq
      have hx_in_W2r : x ∈ W2r := hj_eq ▸ List.getElem_mem (by omega)
      have hx_in_W2 : x ∈ W2 := List.mem_reverse.mp hx_in_W2r
      have hne_j : x ≠ P ⟨j_min, by omega⟩ := by
        rw [← hW2r_0, ← hj_eq]; intro h
        have := (List.Nodup.getElem_inj_iff hW2r_s.1).mp h; omega
      have hne_s2 : x ≠ P ⟨s2, by omega⟩ := by
        rw [← hW2r_last, ← hj_eq]; intro h
        have := (List.Nodup.getElem_inj_iff hW2r_s.1).mp h; omega
      rcases List.mem_append.mp hxc2 with hxc1 | hxl2
      · rcases List.mem_append.mp hxc1 with hxl1 | hxw1
        · obtain ⟨k, hk_le, rfl⟩ := hL1_sub x hxl1
          have hcases := hW_memP (P k) (List.mem_append_right _ hx_in_W2) k rfl
          have hne_s1 : P k ≠ P ⟨s1, by omega⟩ := fun h =>
            hW_disj (P k) (h ▸ hW1_0 ▸ List.getElem_mem (by omega)) hx_in_W2
          rcases hcases with h | ⟨h1, _⟩ | h
          · rcases hs_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne_s1 (congrArg P (Fin.ext h))
            · exact hne_s2 (congrArg P (Fin.ext h))
          · have hki : k.1 = i_max := by omega
            rcases hs_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne_s2 (congrArg P (Fin.ext hki))
            · exact hne_s1 (congrArg P (Fin.ext hki))
          · omega
        · exact hW_disj x (List.mem_of_mem_drop hxw1) hx_in_W2
      · obtain ⟨k, hk_ge, rfl⟩ := hL2_sub x (List.mem_of_mem_drop hxl2)
        have hcases := hW_memP (P k) (List.mem_append_right _ hx_in_W2) k rfl
        rcases hcases with h | ⟨_, h2⟩ | h
        · omega
        · exact hne_j (congrArg P (Fin.ext (by dsimp; omega)))
        · have hmem1 : P ⟨bt, by omega⟩ ∈ W1 := hW1_end ▸ List.getElem_mem (by omega)
          have : P k = P ⟨bt, by omega⟩ := congrArg P (Fin.ext h)
          exact hW_disj _ hmem1 (this ▸ hx_in_W2)
    let Cyc : List V := C2 ++ W2mid
    have hCyc_s : IsSimpleList G Cyc := by
      refine isSimpleList_append C2 W2mid hC2_s hW2mid_s (fun x hx1 hx2 => hC2_W2mid_disj x hx1 hx2) ?_
      intro _ hmidne
      rw [hC2_last]
      have h1 : W2mid[0]'hmidne = W2r[1]'(by omega) := by
        dsimp only [W2mid]; rw [List.getElem_take, List.getElem_drop]
      rw [h1, ← hW2r_0]
      exact hW2r_s.2 0 (by omega)
    have hCyc_len : Cyc.length = L1.length + (W1.length - 1) + (L2.length - 1) + (W2.length - 2) := by
      simp [Cyc, hC2_len, hW2mid_len]
    have hCyc_close : G.Adj (Cyc[Cyc.length - 1]'(by omega)) (Cyc[0]'(by omega)) := by
      have h0 : Cyc[0]'(by omega) = P ⟨s2, by omega⟩ := by
        dsimp only [Cyc]; rw [List.getElem_append_left (by omega)]; exact hC2_0
      rw [h0]
      by_cases hmid0 : W2mid.length = 0
      · have hW2_2 : W2r.length = 2 := by omega
        have hlast : Cyc[Cyc.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
          dsimp only [Cyc]
          rw [List.getElem_append_left (by rw [List.length_append, hmid0]; omega)]
          calc C2[(C2 ++ W2mid).length - 1]'(by rw [List.length_append, hmid0]; omega) =
              C2[C2.length - 1]'(by omega) := by congr 1; rw [List.length_append, hmid0]; omega
            _ = P ⟨j_min, by omega⟩ := hC2_last
        rw [hlast, ← hW2r_0]
        have h1 : P ⟨s2, by omega⟩ = W2r[1]'(by omega) := by
          rw [← hW2r_last]; congr 1; omega
        rw [h1]; exact hW2r_s.2 0 (by omega)
      · have hmid_pos : 0 < W2mid.length := Nat.pos_of_ne_zero hmid0
        have hlast : Cyc[Cyc.length - 1]'(by omega) = W2r[W2r.length - 2]'(by omega) := by
          dsimp only [Cyc]
          rw [getElem_append_last C2 W2mid hmid_pos]
          have h1 : W2mid[W2mid.length - 1]'(by omega) = W2r[1 + (W2mid.length - 1)]'(by omega) := by
            dsimp only [W2mid]; rw [List.getElem_take, List.getElem_drop]
          rw [h1]; congr 1; omega
        rw [hlast, ← hW2r_last]
        have := hW2r_s.2 (W2r.length - 2) (by omega)
        convert this using 2; omega
    exact ⟨Cyc.length, _, by omega, isSimpleCycle_of_list Cyc (by omega) hCyc_s.1 hCyc_s.2 hCyc_close⟩

/-- **General Kopylov Path-to-Cycle Lemma (Kopylov 1977, Lemma 2.1):**
    In a 2-connected graph `G`, if `P : Fin (m + 1) → V` is a simple path (`m ≥ 2`), `A ⊆ {1..m}`
    consists of indices of neighbors of `P 0` (`A.Nonempty`), and `B ⊆ {0..m-1}` consists of
    indices of neighbors of `P m` (`B.Nonempty`), then `G` contains a simple cycle of length at
    least `min (m + 1) (A.card + B.card)`. -/
theorem kopylov_path_cycle_general {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) {m : ℕ} (hm : 2 ≤ m)
    {P : Fin (m + 1) → V} (hP : IsSPath G m P)
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA_sub : ∀ i ∈ A, 1 ≤ i ∧ ∃ hi : i ≤ m, G.Adj (P ⟨0, by omega⟩) (P ⟨i, by omega⟩))
    (hB_sub : ∀ j ∈ B, ∃ hj : j < m, G.Adj (P ⟨m, by omega⟩) (P ⟨j, by omega⟩)) :
    ∃ (len : ℕ) (f : Fin len → V),
      min (m + 1) (A.card + B.card) ≤ len ∧ Cycles.IsSimpleCycle G len f := by
  obtain ⟨i_max, him_mem, him_max⟩ := Finset.exists_max_image A id hAne
  obtain ⟨j_min, hjm_mem, hjm_min⟩ := Finset.exists_min_image B id hBne
  have him_bounds := hA_sub i_max him_mem
  have hjm_bounds := hB_sub j_min hjm_mem
  have him_ge1 : 1 ≤ i_max := him_bounds.1
  have him_le : i_max ≤ m := him_bounds.2.1
  have hjm_lt : j_min < m := hjm_bounds.1
  -- Case 1: Overlap (j_min < i_max)
  by_cases hov : j_min < i_max
  · exact path_cycle_of_overlap hm hP A B hA_sub hB_sub ⟨j_min, hjm_mem, i_max, him_mem, hov⟩
  -- Case 2: No overlap (i_max ≤ j_min)
  have hij : i_max ≤ j_min := by omega
  have hex_chain : ∃ t : ℕ, ∃ cs : List (Bridge G m P), cs.length = t ∧ ValidChain i_max j_min cs := by
    obtain ⟨cs, hcs⟩ := exists_valid_chain_from h2c hP j_min hjm_lt (m - i_max) i_max rfl him_ge1 hij
    exact ⟨cs.length, cs, rfl, hcs⟩
  obtain ⟨cs, hcs_len, hcs_valid⟩ := Nat.find_spec hex_chain
  have hcs_min : ∀ cs' : List (Bridge G m P), ValidChain i_max j_min cs' → cs.length ≤ cs'.length := by
    intro cs' hcs'
    rw [hcs_len]
    exact Nat.find_min' hex_chain ⟨cs', rfl, hcs'⟩
  obtain ⟨W1, W2, hW1_len, hW2_len, hW1_s, hW2_s, hW_disj, hW_starts, hW1_end, hW2_end, hW_memP⟩ :=
    vine_two_paths hP hij hjm_lt hcs_valid hcs_min
  have hcs_pos : 0 < cs.length := hcs_valid.1
  let a0 := (cs[0]'hcs_pos).a
  let bt := (cs[cs.length - 1]'(by omega)).b
  have ha0_lt : a0 < i_max := hcs_valid.2.1
  have hbt_gt : j_min < bt := hcs_valid.2.2.1
  have hbt_le : bt ≤ m := (cs[cs.length - 1]'(by omega)).hb_le
  -- Left detour R1 from P i_max to P a0
  obtain ⟨R1, hR1_s, hR1_sub, hR1_len, hR1_ends⟩ :=
    prefix_detour_path hP A hA_sub i_max him_mem (fun i hi => by simpa using him_max i hi) a0 ha0_lt
  have ha_pos : 1 ≤ A.card := Finset.card_pos.mpr hAne
  have hb_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  obtain ⟨hR1_0, hR1_last⟩ := hR1_ends (by omega)
  -- Right detour R2 from P j_min to P bt via reversed path Prev
  let Prev : Fin (m + 1) → V := fun i => P ⟨m - i.1, by omega⟩
  have hPrev : IsSPath G m Prev := isSPath_reverse hP
  let Brev : Finset ℕ := B.image (fun j => m - j)
  have hBrev_card : Brev.card = B.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => by
      have hx' := (hB_sub x hx).1; have hy' := (hB_sub y hy).1; omega)
  have hBrev_sub : ∀ i ∈ Brev, 1 ≤ i ∧ ∃ hi : i ≤ m, G.Adj (Prev ⟨0, by omega⟩) (Prev ⟨i, by omega⟩) := by
    intro i hi
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hj_lt, hj_adj⟩ := hB_sub j hjB
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [Prev]
    have h1 : (⟨m - 0, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp)
    have h2 : (⟨m - (m - j), by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact hj_adj
  have hjm_rev_mem : m - j_min ∈ Brev := Finset.mem_image_of_mem _ hjm_mem
  have hjm_rev_max : ∀ i ∈ Brev, i ≤ m - j_min := by
    intro i hi
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hi
    have hle : j_min ≤ j := by simpa using hjm_min j hjB
    omega
  obtain ⟨R2, hR2_s, hR2_sub_rev, hR2_len, hR2_ends⟩ :=
    prefix_detour_path hPrev Brev hBrev_sub (m - j_min) hjm_rev_mem hjm_rev_max (m - bt) (by omega)
  obtain ⟨hR2_0_rev, hR2_last_rev⟩ := hR2_ends (by omega)
  have hR2_0 : R2[0]'(by omega) = P ⟨j_min, by omega⟩ := by
    rw [hR2_0_rev]; dsimp only [Prev]; congr 1; exact Fin.ext (by dsimp; omega)
  have hR2_last : R2[R2.length - 1]'(by omega) = P ⟨bt, by omega⟩ := by
    rw [hR2_last_rev]; dsimp only [Prev]; congr 1; exact Fin.ext (by dsimp; omega)
  have hR2_sub : ∀ x ∈ R2, ∃ k : Fin (m + 1), j_min ≤ k.1 ∧ P k = x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := hR2_sub_rev x hx
    exact ⟨⟨m - k.1, by omega⟩, by dsimp; omega, rfl⟩
  let L2 := R2.reverse
  have hL2_s : IsSimpleList G L2 := isSimpleList_reverse hR2_s
  have hL2_len : B.card + 1 ≤ L2.length := by simp [L2]; omega
  have hL2_0 : L2[0]'(by omega) = P ⟨bt, by omega⟩ := by
    dsimp only [L2]; rw [List.getElem_reverse]; simpa using hR2_last
  have hL2_last : L2[L2.length - 1]'(by omega) = P ⟨j_min, by omega⟩ := by
    dsimp only [L2]; rw [List.getElem_reverse]
    calc R2[R2.length - 1 - (R2.reverse.length - 1)]'(by simp; omega) = R2[0]'(by omega) := by
            congr 1; simp
      _ = P ⟨j_min, by omega⟩ := hR2_0
  have hL2_sub : ∀ x ∈ L2, ∃ k : Fin (m + 1), j_min ≤ k.1 ∧ P k = x := fun x hx =>
    hR2_sub x (List.mem_reverse.mp hx)
  rcases hW_starts with ⟨hW1_0, hW2_0⟩ | ⟨hW1_0, hW2_0⟩
  · exact glue_vine_cycle hP ha0_lt hij hbt_gt hbt_le (by omega) (le_refl i_max) (Or.inl ⟨rfl, rfl⟩)
      ha_pos hb_pos W1 W2 R1 L2 hW1_len hW2_len hW1_s hW2_s hW_disj hW1_0 hW2_0 hW1_end hW2_end
      hW_memP hR1_s hR1_len hR1_sub hR1_0 hR1_last hL2_s hL2_len hL2_sub hL2_0 hL2_last
  · exact glue_vine_cycle hP ha0_lt hij hbt_gt hbt_le (le_refl i_max) (by omega) (Or.inr ⟨rfl, rfl⟩)
      ha_pos hb_pos W1 W2 R1.reverse L2 hW1_len hW2_len hW1_s hW2_s hW_disj hW1_0 hW2_0 hW1_end hW2_end
      hW_memP (isSimpleList_reverse hR1_s) (by simp; omega)
      (fun x hx => hR1_sub x (List.mem_reverse.mp hx))
      (by rw [List.getElem_reverse]; simpa using hR1_last)
      (by rw [List.getElem_reverse]
          calc R1[R1.length - 1 - (R1.reverse.length - 1)]'(by simp; omega) = R1[0]'(by omega) := by
                  congr 1; simp
            _ = P ⟨i_max, by omega⟩ := hR1_0)
      hL2_s hL2_len hL2_sub hL2_0 hL2_last

/-! ### Part 3: Core-preserving `α`-disintegration & Clique Extension in 2-connected Graphs -/

/-- `α`-disintegration returning the unique maximal `(α + 1)`-core `H ⊆ U` (containing every
    subset `T ⊆ U` with minimum induced degree `≥ α + 1`), along with both edge upper bounds. -/
lemma alpha_disintegration_core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℕ) :
    ∀ (k : ℕ) (U : Finset V), U.card = k →
    ∃ H : Finset V, H ⊆ U ∧
      (∀ v ∈ H, α + 1 ≤ (G.neighborFinset v ∩ H).card) ∧
      (∀ T : Finset V, T ⊆ U → (∀ v ∈ T, α + 1 ≤ (G.neighborFinset v ∩ T).card) → T ⊆ H) ∧
      inducedDoubleEdges G U ≤ inducedDoubleEdges G H + 2 * α * (U.card - H.card) ∧
      (H = ∅ → α ≤ U.card → inducedDoubleEdges G U ≤ α * (α - 1) + 2 * α * (U.card - α)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hUk
    by_cases hlow : ∃ v ∈ U, (G.neighborFinset v ∩ U).card ≤ α
    · obtain ⟨v, hvU, hvdeg⟩ := hlow
      have hcard_er : (U.erase v).card = k - 1 := by rw [Finset.card_erase_of_mem hvU, hUk]
      have hk_pos : 0 < k := by rw [← hUk]; exact Finset.card_pos.mpr ⟨v, hvU⟩
      obtain ⟨H, hHsub, hHdeg, hHmax, hHedges, hHempty⟩ := ih (k - 1) (by omega) (U.erase v) hcard_er
      have hHU : H ⊆ U := hHsub.trans (Finset.erase_subset v U)
      have hHcard : H.card ≤ (U.erase v).card := Finset.card_le_card hHsub
      have hstep := inducedDoubleEdges_erase G U hvU
      refine ⟨H, hHU, hHdeg, ?_, ?_, ?_⟩
      · intro T hTU hTdeg
        have hv_not_T : v ∉ T := by
          intro hvT
          have hsub : G.neighborFinset v ∩ T ⊆ G.neighborFinset v ∩ U :=
            Finset.inter_subset_inter_left hTU
          have h1 := hTdeg v hvT
          have h2 := Finset.card_le_card hsub
          omega
        exact hHmax T (Finset.subset_erase.mpr ⟨hTU, hv_not_T⟩) hTdeg
      · have hcard_diff : U.card - H.card = (U.erase v).card - H.card + 1 := by omega
        rw [hstep, hcard_diff]; nlinarith
      · intro hHe hαU
        by_cases hα_er : α ≤ (U.erase v).card
        · have h1 := hHempty hHe hα_er
          have hcard_diff : U.card - α = (U.erase v).card - α + 1 := by omega
          rw [hstep, hcard_diff]; nlinarith
        · have hUeq : U.card = α := by omega
          have hcl := inducedDoubleEdges_le_clique G U
          rw [hUeq] at hcl ⊢; simp; exact hcl
    · push Not at hlow
      refine ⟨U, Finset.Subset.refl U, fun v hv => hlow v hv, fun T hTU _ => hTU,
        by simp, fun hUe hαU => ?_⟩
      rw [hUe, Finset.card_empty] at hαU
      have hα0 : α = 0 := by omega
      subst hα0; rw [hUe]; simp [inducedDoubleEdges]

/-- In a 2-connected graph `G`, if `S` is a subset with `|S| ≥ 2` and `w ∉ S`, then there
    exist two distinct vertices `u1, u2 ∈ S` and a simple list `Q` of length `≥ 3` from `u1` to `u2`
    whose internal vertices are all outside `S`. -/
lemma two_connected_ear_on_set {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G)
    (S : Finset V) (hS2 : 2 ≤ S.card) (w : V) (hw : w ∉ S) :
    ∃ (u1 u2 : V) (_ : u1 ∈ S) (_ : u2 ∈ S) (_ : u1 ≠ u2) (Q : List V) (_ : 3 ≤ Q.length),
      IsSimpleList G Q ∧
      Q[0]'(by omega) = u1 ∧ Q[Q.length - 1]'(by omega) = u2 ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ (hi2 : i + 1 < Q.length), Q[i]'(by omega) ∉ S := by
  have hfirst_hit : ∀ (L : List V) (hne : 0 < L.length), IsSimpleList G L →
      L[0]'hne = w → L[L.length - 1]'(by omega) ∈ S →
      ∃ (L' : List V) (h' : 2 ≤ L'.length), IsSimpleList G L' ∧
        L'[0]'(by omega) = w ∧ L'[L'.length - 1]'(by omega) ∈ S ∧
        (∀ i (hi : i + 1 < L'.length), L'[i]'(by omega) ∉ S) ∧
        (∀ x ∈ L', x ∈ L) := by
    intro L hne hLs hL0 hLlast
    let hits := (Finset.range L.length).filter (fun i => ∃ hi : i < L.length, L[i]'hi ∈ S)
    have hhits_ne : hits.Nonempty := ⟨L.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hLlast⟩⟩⟩
    obtain ⟨idx, hidx_mem, hidx_min⟩ := Finset.exists_min_image hits id hhits_ne
    obtain ⟨hidx_lt, hidx_S⟩ := (Finset.mem_filter.mp hidx_mem).2
    have hidx_pos : 1 ≤ idx := by
      by_contra h0; have : idx = 0 := by omega
      subst this; exact hw (hL0 ▸ hidx_S)
    let L' := L.take (idx + 1)
    have hL'len : L'.length = idx + 1 := by simp [L']; omega
    refine ⟨L', by omega, ⟨hLs.1.take, fun i hi => by
        rw [hL'len] at hi; dsimp only [L']; rw [List.getElem_take, List.getElem_take]
        exact hLs.2 i (by omega)⟩,
      by dsimp only [L']; rw [List.getElem_take]; exact hL0,
      ?_,
      fun i hi => by
        rw [hL'len] at hi; dsimp only [L']; rw [List.getElem_take]
        intro hmemS
        have hmem : i ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hmemS⟩⟩
        have := hidx_min i hmem; simp at this; omega,
      fun x hx => List.mem_of_mem_take hx⟩
    have hlast_eq : L'[L'.length - 1]'(by omega) = L[idx]'hidx_lt := by
      calc L'[L'.length - 1]'(by omega) = L'[idx]'(by omega) := by congr 1; omega
        _ = L[idx]'hidx_lt := by dsimp only [L']; rw [List.getElem_take]
    rw [hlast_eq]; exact hidx_S
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨s1, hs1, hs1_ne⟩ := Finset.exists_mem_ne hS2 s0
  obtain ⟨w1⟩ := (h2c.2 s1) ⟨w, fun h => hw (h ▸ hs1)⟩ ⟨s0, hs1_ne.symm⟩
  let wp1 := w1.toPath
  let M1 : List V := wp1.1.support.map Subtype.val
  have hM1_ne : 0 < M1.length := by simp [M1, Walk.length_support]
  have hM1_s : IsSimpleList G M1 := by
    refine ⟨wp1.2.support_nodup.map Subtype.val_injective, fun i hi => ?_⟩
    simp only [M1, List.length_map] at hi
    simp only [M1, List.getElem_map]
    exact List.isChain_iff_getElem.mp (Walk.isChain_adj_support wp1.1) i hi
  have hM1_0 : M1[0]'hM1_ne = w := by simp [M1, walk_support_getElem_zero wp1.1]
  have hM1_last : M1[M1.length - 1]'(by omega) ∈ S := by
    have hlast := Walk.getLast_support wp1.1
    rw [List.getLast_eq_getElem] at hlast
    have : M1[M1.length - 1]'(by omega) = s0 := by
      simp only [M1, List.length_map, List.getElem_map]
      exact congrArg Subtype.val hlast
    rw [this]; exact hs0
  obtain ⟨P1, hP1_len, hP1_s, hP1_0, hP1_last_S, hP1_out, _⟩ := hfirst_hit M1 hM1_ne hM1_s hM1_0 hM1_last
  let u1 := P1[P1.length - 1]'(by omega)
  obtain ⟨s2, hs2, hs2_ne⟩ := Finset.exists_mem_ne hS2 u1
  obtain ⟨w2⟩ := (h2c.2 u1) ⟨w, fun h => hw (h ▸ hP1_last_S)⟩ ⟨s2, hs2_ne⟩
  let wp2 := w2.toPath
  let M2 : List V := wp2.1.support.map Subtype.val
  have hM2_ne : 0 < M2.length := by simp [M2, Walk.length_support]
  have hM2_s : IsSimpleList G M2 := by
    refine ⟨wp2.2.support_nodup.map Subtype.val_injective, fun i hi => ?_⟩
    simp only [M2, List.length_map] at hi
    simp only [M2, List.getElem_map]
    exact List.isChain_iff_getElem.mp (Walk.isChain_adj_support wp2.1) i hi
  have hM2_0 : M2[0]'hM2_ne = w := by simp [M2, walk_support_getElem_zero wp2.1]
  have hM2_last : M2[M2.length - 1]'(by omega) ∈ S := by
    have hlast := Walk.getLast_support wp2.1
    rw [List.getLast_eq_getElem] at hlast
    have : M2[M2.length - 1]'(by omega) = s2 := by
      simp only [M2, List.length_map, List.getElem_map]
      exact congrArg Subtype.val hlast
    rw [this]; exact hs2
  have hM2_no_u1 : u1 ∉ M2 := by
    intro hmem
    obtain ⟨⟨z, hz⟩, _, hzeq⟩ := List.mem_map.mp hmem
    exact hz hzeq
  obtain ⟨P2, hP2_len, hP2_s, hP2_0, hP2_last_S, hP2_out, hP2_sub⟩ := hfirst_hit M2 hM2_ne hM2_s hM2_0 hM2_last
  let u2 := P2[P2.length - 1]'(by omega)
  have hu1_ne_u2 : u1 ≠ u2 := fun heq => hM2_no_u1 (hP2_sub u2 (List.getElem_mem _) |> (heq ▸ ·))
  let inter1 := (Finset.range P1.length).filter (fun i => ∃ hi : i < P1.length, P1[i]'hi ∈ P2)
  have hinter_ne : inter1.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨by omega, by rw [hP1_0, ← hP2_0]; exact List.getElem_mem _⟩⟩⟩
  obtain ⟨i1, hi1_mem, hi1_max⟩ := Finset.exists_max_image inter1 id hinter_ne
  obtain ⟨hi1_lt, hi1_inP2⟩ := (Finset.mem_filter.mp hi1_mem).2
  have hi1_lt_last : i1 + 1 < P1.length := by
    by_contra hge
    have : i1 = P1.length - 1 := by omega
    subst this; exact hM2_no_u1 (hP2_sub _ hi1_inP2)
  obtain ⟨i2, hi2_lt, hi2_eq⟩ := List.getElem_of_mem hi1_inP2
  have hi2_lt_last : i2 + 1 < P2.length := by
    by_contra hge
    have : i2 = P2.length - 1 := by omega
    subst this
    have : P1[i1]'hi1_lt ∈ S := hi2_eq ▸ hP2_last_S
    exact hP1_out i1 hi1_lt_last this
  let Q1 := (P1.drop i1).reverse
  let Q2 := P2.drop i2
  have hQ1_len : Q1.length = P1.length - i1 := by simp [Q1]
  have hQ2_len : Q2.length = P2.length - i2 := by simp [Q2]
  have hQ1_s : IsSimpleList G Q1 := isSimpleList_reverse ⟨hP1_s.1.drop, fun j hj => by
    rw [List.length_drop] at hj; rw [List.getElem_drop, List.getElem_drop]
    have := hP1_s.2 (i1 + j) (by omega); convert this using 2; omega⟩
  have hQ2_s : IsSimpleList G Q2 := ⟨hP2_s.1.drop, fun j hj => by
    rw [List.length_drop] at hj; rw [List.getElem_drop, List.getElem_drop]
    have := hP2_s.2 (i2 + j) (by omega); convert this using 2; omega⟩
  have hQ1_0 : Q1[0]'(by omega) = u1 := by
    dsimp only [Q1]; rw [List.getElem_reverse, List.getElem_drop]
    calc P1[i1 + ((P1.drop i1).length - 1 - 0)]'(by rw [List.length_drop]; omega) =
        P1[P1.length - 1]'(by omega) := by congr 1; rw [List.length_drop]; omega
      _ = u1 := rfl
  have hQ1_last : Q1[Q1.length - 1]'(by omega) = P1[i1]'hi1_lt := by
    dsimp only [Q1]; rw [List.getElem_reverse, List.getElem_drop]
    congr 1; simp
  have hQ2_0 : Q2[0]'(by omega) = P1[i1]'hi1_lt := by
    dsimp only [Q2]; rw [List.getElem_drop]; simpa using hi2_eq
  have hQ2_last : Q2[Q2.length - 1]'(by omega) = u2 := by
    dsimp only [Q2]; rw [List.getElem_drop]
    calc P2[i2 + (Q2.length - 1)]'(by omega) = P2[P2.length - 1]'(by omega) := by congr 1; omega
      _ = u2 := rfl
  have hQ_disj : ∀ x ∈ Q1, x ∈ Q2.drop 1 → False := by
    intro x hx1 hx2
    have hx1' := List.mem_reverse.mp hx1
    obtain ⟨j1, hj1, hj1_eq⟩ := List.getElem_of_mem hx1'
    rw [List.length_drop] at hj1; rw [List.getElem_drop] at hj1_eq
    obtain ⟨j2, hj2, hj2_eq⟩ := List.getElem_of_mem hx2
    rw [List.length_drop, hQ2_len] at hj2; rw [List.getElem_drop] at hj2_eq
    dsimp only [Q2] at hj2_eq; rw [List.getElem_drop] at hj2_eq
    by_cases hj1_0 : j1 = 0
    · subst hj1_0
      have heq : P2[i2]'hi2_lt = P2[i2 + (1 + j2)]'(by omega) := hi2_eq.trans (hj1_eq.trans hj2_eq.symm)
      have := (List.Nodup.getElem_inj_iff hP2_s.1).mp heq; omega
    · have hmem : i1 + j1 ∈ inter1 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hj1_eq ▸ hj2_eq ▸ List.getElem_mem (by omega)⟩⟩
      have := hi1_max (i1 + j1) hmem; simp at this; omega
  let Q := Q1 ++ Q2.drop 1
  have hQ_s : IsSimpleList G Q :=
    isSimpleList_glue Q1 Q2 (by omega) (by omega) hQ1_s hQ2_s (by rw [hQ1_last, hQ2_0]) hQ_disj
  have hQ_len : 3 ≤ Q.length := by simp [Q, hQ1_len, hQ2_len]; omega
  refine ⟨u1, u2, hP1_last_S, hP2_last_S, hu1_ne_u2, Q, hQ_len, hQ_s, ?_, ?_, ?_⟩
  · dsimp only [Q]; rw [List.getElem_append_left (by omega)]; exact hQ1_0
  · dsimp only [Q]
    rw [List.getElem_append_right (by rw [List.length_append, List.length_drop]; omega)]
    have h1 : (Q1 ++ Q2.drop 1).length - 1 - Q1.length = (Q2.drop 1).length - 1 := by
      rw [List.length_append, List.length_drop]; omega
    simp only [h1, List.getElem_drop]
    calc Q2[1 + ((Q2.drop 1).length - 1)]'(by rw [List.length_drop]; omega) = Q2[Q2.length - 1]'(by omega) := by
            congr 1; rw [List.length_drop]; omega
      _ = u2 := hQ2_last
  · intro i hi1 hi2
    dsimp only [Q]
    by_cases hlt : i < Q1.length
    · rw [List.getElem_append_left hlt]
      dsimp only [Q1]; rw [List.getElem_reverse, List.getElem_drop]
      have hidx : i1 + ((P1.drop i1).length - 1 - i) + 1 < P1.length := by rw [List.length_drop]; omega
      exact hP1_out _ hidx
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      dsimp only [Q2]; rw [List.getElem_drop]
      have hidx : i2 + (1 + (i - Q1.length)) + 1 < P2.length := by
        rw [List.length_append, List.length_drop] at hi2; omega
      exact hP2_out _ hidx

/-- A clique `S` of size `≥ k - 1` inside a 2-connected graph on `N ≥ k ≥ 4` vertices forces a
    simple cycle of length `≥ k`. -/
lemma clique_in_two_connected_gives_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) {k : ℕ} (hk : 4 ≤ k) (hNk : k ≤ Fintype.card V)
    (S : Finset V) (hS_card : k - 1 ≤ S.card)
    (hS_clq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    ∃ (len : ℕ) (f : Fin len → V), k ≤ len ∧ Cycles.IsSimpleCycle G len f := by
  by_cases hrk : k ≤ S.card
  · let L := S.toList.take k
    have hL_len : L.length = k := by simp [L, Finset.length_toList]; omega
    have hL_nd : L.Nodup := (Finset.nodup_toList S).take
    have hL_mem : ∀ i (hi : i < L.length), L[i]'hi ∈ S := fun i hi =>
      Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem hi))
    have hL_adj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1] := by
      intro i hi
      refine hS_clq _ (hL_mem i (by omega)) _ (hL_mem (i + 1) hi) ?_
      intro heq; have := (List.Nodup.getElem_inj_iff hL_nd).mp heq; omega
    have hL_close : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
      refine hS_clq _ (hL_mem (L.length - 1) (by omega)) _ (hL_mem 0 (by omega)) ?_
      intro heq; have := (List.Nodup.getElem_inj_iff hL_nd).mp heq; omega
    exact ⟨L.length, _, by omega, isSimpleCycle_of_list L (by omega) hL_nd hL_adj hL_close⟩
  · have hS_eq : S.card = k - 1 := by omega
    have hex_w : ∃ w : V, w ∉ S := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ ⊆ S := fun x _ => hall x
      have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
    obtain ⟨w, hw⟩ := hex_w
    obtain ⟨u1, u2, hu1, hu2, hu12, Q, hQlen, hQs, hQ0, hQlast, hQout⟩ :=
      two_connected_ear_on_set h2c S (by omega) w hw
    let rest := ((S.erase u1).erase u2).toList
    let H : List V := u2 :: rest ++ [u1]
    have hrest_nd : rest.Nodup := Finset.nodup_toList _
    have hrest_len : rest.length = S.card - 2 := by
      simp only [rest, Finset.length_toList]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2⟩),
          Finset.card_erase_of_mem hu1]
      omega
    have hrest_mem : ∀ x ∈ rest, x ∈ S ∧ x ≠ u1 ∧ x ≠ u2 := by
      intro x hx
      have h1 := Finset.mem_toList.mp hx
      have h2 := Finset.mem_erase.mp h1
      have h3 := Finset.mem_erase.mp h2.2
      exact ⟨h3.2, h3.1, h2.1⟩
    have hH_nd : H.Nodup := by
      dsimp only [H]
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h => (hrest_mem u2 h).2.2 rfl, hrest_nd⟩,
        List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst hxy
      rcases List.mem_cons.mp hx with h | h
      · exact hu12 h
      · exact (hrest_mem x h).2.1 rfl
    have hH_memS : ∀ x ∈ H, x ∈ S := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hr
        · exact hu2
        · exact (hrest_mem x hr).1
      · rw [List.mem_singleton] at h2; subst h2; exact hu1
    have hH_len : H.length = S.card := by simp [H, hrest_len]; omega
    have hH_s : IsSimpleList G H := by
      refine ⟨hH_nd, fun i hi => ?_⟩
      refine hS_clq _ (hH_memS _ (List.getElem_mem (by omega))) _ (hH_memS _ (List.getElem_mem hi)) ?_
      intro heq; have := (List.Nodup.getElem_inj_iff hH_nd).mp heq; omega
    have hH_0 : H[0]'(by omega) = u2 := by simp [H]
    have hH_last : H[H.length - 1]'(by omega) = u1 := by
      dsimp only [H]
      rw [List.getElem_append_right (by simp)]
      simp
    let Qint := (Q.drop 1).take (Q.length - 2)
    have hQint_len : Qint.length = Q.length - 2 := by simp [Qint]; omega
    have hQint_s : IsSimpleList G Qint := by
      refine ⟨hQs.1.drop.take, fun i hi => ?_⟩
      rw [hQint_len] at hi
      dsimp only [Qint]; rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
      have := hQs.2 (1 + i) (by omega); convert this using 2; omega
    have hHQ_disj : ∀ x ∈ H, x ∉ Qint := by
      intro x hxH hxQ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxQ
      rw [hQint_len] at hj
      have hidx : Qint[j]'(by omega) = Q[1 + j]'(by omega) := by
        dsimp only [Qint]; rw [List.getElem_take, List.getElem_drop]
      rw [hidx] at hxH
      exact hQout (1 + j) (by omega) (by omega) (hH_memS _ hxH)
    let Cyc := H ++ Qint
    have hCyc_s : IsSimpleList G Cyc := by
      refine isSimpleList_append H Qint hH_s hQint_s hHQ_disj ?_
      intro _ _
      rw [hH_last]
      have h1 : Qint[0]'(by omega) = Q[1]'(by omega) := by
        dsimp only [Qint]; rw [List.getElem_take, List.getElem_drop]
      rw [h1, ← hQ0]; exact hQs.2 0 (by omega)
    have hCyc_len_eq : Cyc.length = H.length + Qint.length := List.length_append
    have hCyc_len : k ≤ Cyc.length := by omega
    have hCyc_close : G.Adj (Cyc[Cyc.length - 1]'(by omega)) (Cyc[0]'(by omega)) := by
      have h0 : Cyc[0]'(by omega) = u2 := by
        dsimp only [Cyc]; rw [List.getElem_append_left (by omega)]; exact hH_0
      rw [h0]
      have hQint_pos : 0 < Qint.length := by omega
      have hlast : Cyc[Cyc.length - 1]'(by omega) = Q[Q.length - 2]'(by omega) := by
        dsimp only [Cyc]
        rw [getElem_append_last H Qint hQint_pos]
        have h1 : Qint[Qint.length - 1]'(by omega) = Q[1 + (Qint.length - 1)]'(by omega) := by
          dsimp only [Qint]; rw [List.getElem_take, List.getElem_drop]
        rw [h1]; congr 1; omega
      rw [hlast, ← hQlast]
      have := hQs.2 (Q.length - 2) (by omega)
      convert this using 2; omega
    exact ⟨Cyc.length, _, hCyc_len, isSimpleCycle_of_list Cyc (by omega) hCyc_s.1 hCyc_s.2 hCyc_close⟩

/-- **Special case `k = 4` (`c = 3`):** every 2-connected graph on `N ≥ 4` vertices contains a
    simple cycle of length `≥ 4`. -/
theorem kopylov_2connected_no_C4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) (hN4 : 4 ≤ Fintype.card V) :
    ∃ (len : ℕ) (f : Fin len → V), 4 ≤ len ∧ Cycles.IsSimpleCycle G len f := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hex_adj : ∃ v : V, G.Adj u v := by
    by_contra hno; push Not at hno
    have hcard_er : 3 ≤ (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u).card)
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 2 ≤ (Finset.univ.erase u).card) x
    have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
    obtain ⟨w⟩ := (h2c.2 x) ⟨u, hxu.symm⟩ ⟨y, hyx⟩
    cases w with
    | nil => exact hyu rfl
    | cons hadj _ => exact hno _ hadj
  obtain ⟨v, huv⟩ := hex_adj
  have hS2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
  have hex_w : ∃ w : V, w ∉ ({u, v} : Finset V) := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show Finset.univ ⊆ ({u, v} : Finset V) from fun x _ => hall x)
    rw [Finset.card_univ, hS2] at this; omega
  obtain ⟨w, hw⟩ := hex_w
  obtain ⟨u1, u2, hu1, hu2, hu12, Q, hQlen, hQs, hQ0, hQlast, _⟩ :=
    two_connected_ear_on_set h2c {u, v} (by omega) w hw
  by_cases hQ4 : 4 ≤ Q.length
  · have hclose : G.Adj (Q[Q.length - 1]'(by omega)) (Q[0]'(by omega)) := by
      rw [hQlast, hQ0]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
      · exact absurd rfl hu12
      · exact huv.symm
      · exact huv
      · exact absurd rfl hu12
    exact ⟨Q.length, _, hQ4, isSimpleCycle_of_list Q (by omega) hQs.1 hQs.2 hclose⟩
  · have hQ3 : Q.length = 3 := by omega
    let tri : Finset V := {Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega)}
    have h01 : Q[0]'(by omega) ≠ Q[1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hQs.1).mp h; omega
    have h02 : Q[0]'(by omega) ≠ Q[2]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hQs.1).mp h; omega
    have h12 : Q[1]'(by omega) ≠ Q[2]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hQs.1).mp h; omega
    have htri_card : 3 ≤ tri.card := by
      dsimp only [tri]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hadj02 : G.Adj (Q[0]'(by omega)) (Q[2]'(by omega)) := by
      have hq2 : Q[2]'(by omega) = u2 := by
        calc Q[2]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1; omega
          _ = u2 := hQlast
      rw [hQ0, hq2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
      · exact absurd rfl hu12
      · exact huv
      · exact huv.symm
      · exact absurd rfl hu12
    have htri_clq : ∀ x ∈ tri, ∀ y ∈ tri, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hQs.2 0 (by omega)
      · exact hadj02
      · exact (hQs.2 0 (by omega)).symm
      · exact absurd rfl hxy
      · exact hQs.2 1 (by omega)
      · exact hadj02.symm
      · exact (hQs.2 1 (by omega)).symm
      · exact absurd rfl hxy
    exact clique_in_two_connected_gives_cycle h2c (le_refl 4) hN4 tri htri_card htri_clq

/-! ### Part 4: General Kopylov's Theorem (1977) for ALL `k ≥ 5` (`c = k - 1 ≥ 4`) -/

/-- Twice the Kopylov extremal edge count `2 * f(N, k, a) = (k - a)(k - a - 1) + 2 a (N - k + a)`. -/
def kopylovDoubleBound (N k a : ℕ) : ℕ :=
  (k - a) * (k - a - 1) + 2 * a * (N - k + a)

/-- Exact Kopylov extremal edge count `f(N, k, a) = C(k - a, 2) + a * (N - k + a)`. -/
def kopylovEdgeBound (N k a : ℕ) : ℕ :=
  (k - a).choose 2 + a * (N - k + a)

lemma two_mul_kopylovEdgeBound (N k a : ℕ) :
    2 * kopylovEdgeBound N k a = kopylovDoubleBound N k a := by
  unfold kopylovEdgeBound kopylovDoubleBound
  rw [mul_add, Nat.choose_two_right]
  have heven : 2 ∣ (k - a) * (k - a - 1) := Nat.even_mul_pred_self (k - a) |>.two_dvd
  rw [Nat.mul_div_cancel' heven]; ring

/-- Discrete convexity of `kopylovDoubleBound N k a` in `a` on `[2, t]`. -/
lemma kopylovDoubleBound_le_endpoints {N k t a : ℕ} (hk : 5 ≤ k) (hNk : k ≤ N)
    (ht : t = (k - 1) / 2) (ha2 : 2 ≤ a) (hat : a ≤ t) :
    kopylovDoubleBound N k a ≤ max (kopylovDoubleBound N k 2) (kopylovDoubleBound N k t) := by
  have htk : t < k := by omega
  have hak : a < k := by omega
  have hle : (kopylovDoubleBound N k a : ℤ) ≤
      max (kopylovDoubleBound N k 2 : ℤ) (kopylovDoubleBound N k t : ℤ) := by
    unfold kopylovDoubleBound
    have hz : ∀ x : ℕ, 2 ≤ x → x < k →
        (((k - x) * (k - x - 1) + 2 * x * (N - k + x) : ℕ) : ℤ) =
        3 * (x : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (x : ℤ) + (k : ℤ) * ((k : ℤ) - 1) := by
      intro x hx1 hx2
      have h1 : ((k - x : ℕ) : ℤ) = (k : ℤ) - (x : ℤ) := Nat.cast_sub (by omega)
      have h2 : ((k - x - 1 : ℕ) : ℤ) = (k : ℤ) - (x : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega), h1]; simp
      have h3 : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := Nat.cast_sub hNk
      push_cast; rw [h1, h2, h3]; ring
    rw [hz a ha2 hak, hz 2 (le_refl 2) (by omega), hz t (by omega) htk]
    by_cases h2t : 2 = t
    · have haeq : a = 2 := by omega
      subst haeq; exact le_max_left _ _
    · have hlin : ((t : ℤ) - 2) * (3 * (a : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (a : ℤ) + (k : ℤ) * ((k : ℤ) - 1)) ≤
          ((t : ℤ) - (a : ℤ)) * (3 * (2 : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * 2 + (k : ℤ) * ((k : ℤ) - 1)) +
          ((a : ℤ) - 2) * (3 * (t : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (t : ℤ) + (k : ℤ) * ((k : ℤ) - 1)) := by
        have hdiff : ((t : ℤ) - (a : ℤ)) * (3 * (2 : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * 2 + (k : ℤ) * ((k : ℤ) - 1)) +
            ((a : ℤ) - 2) * (3 * (t : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (t : ℤ) + (k : ℤ) * ((k : ℤ) - 1)) -
            ((t : ℤ) - 2) * (3 * (a : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (a : ℤ) + (k : ℤ) * ((k : ℤ) - 1)) =
            3 * ((t : ℤ) - 2) * ((t : ℤ) - (a : ℤ)) * ((a : ℤ) - 2) := by ring
        have hnn : 0 ≤ 3 * ((t : ℤ) - 2) * ((t : ℤ) - (a : ℤ)) * ((a : ℤ) - 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
        linarith
      have ht2_pos : (0 : ℤ) < (t : ℤ) - 2 := by omega
      have hta_nn : (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) := by omega
      have ha2_nn : (0 : ℤ) ≤ (a : ℤ) - 2 := by omega
      let M := max (3 * (2 : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * 2 + (k : ℤ) * ((k : ℤ) - 1))
                   (3 * (t : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (t : ℤ) + (k : ℤ) * ((k : ℤ) - 1))
      have hm1 : 3 * (2 : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * 2 + (k : ℤ) * ((k : ℤ) - 1) ≤ M := le_max_left _ _
      have hm2 : 3 * (t : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (t : ℤ) + (k : ℤ) * ((k : ℤ) - 1) ≤ M := le_max_right _ _
      have hM : ((t : ℤ) - 2) * (3 * (a : ℤ) ^ 2 + (2 * (N : ℤ) - 4 * (k : ℤ) + 1) * (a : ℤ) + (k : ℤ) * ((k : ℤ) - 1)) ≤
          ((t : ℤ) - 2) * M := by nlinarith
      exact le_of_mul_le_mul_left hM ht2_pos
  exact_mod_cast hle

/-- **General Kopylov's Theorem (Kopylov 1977) — doubled-edge form:**
    For every `k ≥ 5` and `N ≥ k`, every 2-connected graph `G` on `N` vertices with no simple
    cycle of length `≥ k` satisfies
    `2 * e(G) ≤ max (kopylovDoubleBound N k 2) (kopylovDoubleBound N k ((k - 1) / 2))`. -/
theorem kopylov_2connected_general {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 5 ≤ k) (hNk : k ≤ Fintype.card V)
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    (hnoCk : ∀ (len : ℕ) (f : Fin len → V), k ≤ len → ¬ Cycles.IsSimpleCycle G len f) :
    2 * G.edgeSet.ncard ≤
      max (kopylovDoubleBound (Fintype.card V) k 2)
          (kopylovDoubleBound (Fintype.card V) k ((k - 1) / 2)) := by
  let N := Fintype.card V
  let t := (k - 1) / 2
  have ht2 : 2 ≤ t := by omega
  have h2t2 : k ≤ 2 * t + 2 := by omega
  suffices hclosed : ∀ (d : ℕ) (H : SimpleGraph V),
      N * N - 2 * H.edgeSet.ncard = d →
      IsTwoConnected H →
      (∀ (len : ℕ) (f : Fin len → V), k ≤ len → ¬ Cycles.IsSimpleCycle H len f) →
      2 * H.edgeSet.ncard ≤ max (kopylovDoubleBound N k 2) (kopylovDoubleBound N k t) by
    exact hclosed (N * N - 2 * G.edgeSet.ncard) G rfl h2c hnoCk
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H hd hH2c hHno
    by_cases hadd : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧
        ∀ (len : ℕ) (f : Fin len → V), k ≤ len →
          ¬ Cycles.IsSimpleCycle (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) len f
    · obtain ⟨u, v, huv, hnadj, hno'⟩ := hadd
      let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hH_le : H ≤ H' := le_sup_left
      have hH'_2c : IsTwoConnected H' := by
        refine ⟨hH2c.1, fun x => ?_⟩
        refine { preconnected := fun a b => ?_, nonempty := (hH2c.2 x).nonempty }
        obtain ⟨w⟩ := (hH2c.2 x).preconnected a b
        have hle_ind : H.induce {z : V | z ≠ x} ≤ H'.induce {z : V | z ≠ x} :=
          fun _ _ hadj => hH_le hadj
        exact ⟨w.map (Hom.ofLE hle_ind)⟩
      have hmem_new : s(u, v) ∈ H'.edgeSet := by
        simp only [H', SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet]
        right; exact ⟨Set.mem_singleton _, huv⟩
      have hnmem_old : s(u, v) ∉ H.edgeSet := fun h => hnadj h
      have hsub_e : H.edgeSet ⊆ H'.edgeSet := SimpleGraph.edgeSet_mono hH_le
      have hlt_e : H.edgeSet.ncard < H'.edgeSet.ncard := by
        have hss : H.edgeSet ⊂ H'.edgeSet := ⟨hsub_e, fun h => hnmem_old (h hmem_new)⟩
        exact Set.ncard_lt_ncard hss (Set.toFinite _)
      have hH'_ub : 2 * H'.edgeSet.ncard ≤ N * N := by
        have h1 := inducedDoubleEdges_univ H'
        have h2 := inducedDoubleEdges_le_clique H' Finset.univ
        rw [Finset.card_univ] at h2
        have h3 : Fintype.card V * (Fintype.card V - 1) ≤ N * N :=
          Nat.mul_le_mul_left N (Nat.sub_le N 1)
        omega
      have hbound := ih (N * N - 2 * H'.edgeSet.ncard) (by omega) H' rfl hH'_2c hno'
      omega
    · push Not at hadd
      have hk_closed : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
          ∃ (m : ℕ) (P : Fin (m + 1) → V), k - 1 ≤ m ∧ IsSPath H m P ∧
            P ⟨0, by omega⟩ = u ∧ P ⟨m, by omega⟩ = v := by
        intro u v huv hnadj
        obtain ⟨len, f, hlenk, hcyc⟩ := hadd u v huv hnadj
        have huses : ∃ i : Fin len, ¬ H.Adj (f i) (f ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩) := by
          by_contra hall; push Not at hall
          exact hHno len f hlenk ⟨hcyc.1, hcyc.2.1, hall⟩
        obtain ⟨i0, hi0⟩ := huses
        have hi0_adj := hcyc.2.2 i0
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hi0_adj
        rcases hi0_adj with hH | ⟨heq, _⟩
        · exact (hi0 hH).elim
        · have hother : ∀ j : Fin len, j ≠ i0 → H.Adj (f j) (f ⟨(j.1 + 1) % len, Nat.mod_lt _ (by omega)⟩) := by
            intro j hj
            have hadj := hcyc.2.2 j
            simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
            rcases hadj with hH | ⟨heq', _⟩
            · exact hH
            · have heq2 : s(f j, f ⟨(j.1 + 1) % len, Nat.mod_lt _ (by omega)⟩) =
                  s(f i0, f ⟨(i0.1 + 1) % len, Nat.mod_lt _ (by omega)⟩) := heq'.trans heq.symm
              rcases Sym2.eq_iff.mp heq2 with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact (hj (hcyc.2.1 h1)).elim
              · have hlen3 := hcyc.1
                have hj1 : j.1 = (i0.1 + 1) % len := congrArg Fin.val (hcyc.2.1 h1)
                have hi1 : (j.1 + 1) % len = i0.1 := congrArg Fin.val (hcyc.2.1 h2)
                have hmod2 : (i0.1 + 2) % len = i0.1 := by
                  have hstep : ((i0.1 + 1) % len + 1) % len = (i0.1 + 2) % len := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  rw [← hstep, ← hj1, hi1]
                by_cases hwrap : i0.1 + 2 < len
                · rw [Nat.mod_eq_of_lt hwrap] at hmod2; omega
                · have hmod : (i0.1 + 2) % len = i0.1 + 2 - len := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  omega
          let m := len - 1
          let Q : Fin (m + 1) → V := fun r => f ⟨(i0.1 + 1 + r.1) % len, Nat.mod_lt _ (by omega)⟩
          have hQ_inj : Function.Injective Q := by
            intro r1 r2 hr
            have h1 : (i0.1 + 1 + r1.1) % len = (i0.1 + 1 + r2.1) % len := congrArg Fin.val (hcyc.2.1 hr)
            have hd1 : (i0.1 + 1 + r1.1) % len = if i0.1 + 1 + r1.1 < len then i0.1 + 1 + r1.1 else i0.1 + 1 + r1.1 - len := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hd2 : (i0.1 + 1 + r2.1) % len = if i0.1 + 1 + r2.1 < len then i0.1 + 1 + r2.1 else i0.1 + 1 + r2.1 - len := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hd1, hd2] at h1
            split_ifs at h1 <;> exact Fin.ext (by omega)
          have hQ_adj : ∀ r : Fin m, H.Adj (Q r.castSucc) (Q r.succ) := by
            intro r
            let j : Fin len := ⟨(i0.1 + 1 + r.1) % len, Nat.mod_lt _ (by omega)⟩
            have hj_ne : j ≠ i0 := by
              intro h; have := congrArg Fin.val h; dsimp [j] at this
              by_cases hw : i0.1 + 1 + r.1 < len
              · rw [Nat.mod_eq_of_lt hw] at this; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
            have hstep := hother j hj_ne
            have hnext : (j.1 + 1) % len = (i0.1 + 1 + (r.1 + 1)) % len := by
              dsimp only [j]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1
            have harg1 : Q r.castSucc = f j := rfl
            have harg2 : Q r.succ = f ⟨(j.1 + 1) % len, Nat.mod_lt _ (by omega)⟩ :=
              congrArg f (Fin.ext hnext.symm)
            rw [harg1, harg2]; exact hstep
          have hQ_s : IsSPath H m Q := ⟨hQ_inj, hQ_adj⟩
          have hQ0 : Q ⟨0, by omega⟩ = f ⟨(i0.1 + 1) % len, Nat.mod_lt _ (by omega)⟩ :=
            congrArg f (Fin.ext (by simp))
          have hQm : Q ⟨m, by omega⟩ = f i0 := by
            dsimp only [Q]; congr 1; apply Fin.ext; dsimp
            have : i0.1 + 1 + m = i0.1 + len := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.2]
          rcases Sym2.eq_iff.mp heq with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩
          · refine ⟨m, fun r => Q ⟨m - r.1, by omega⟩, by omega, isSPath_reverse hQ_s, ?_, ?_⟩
            · simp only [Nat.sub_zero]; exact hQm.trans hf0
            · simp only [Nat.sub_self]; exact hQ0.trans hf1
          · exact ⟨m, Q, by omega, hQ_s, hQ0.trans hf1, hQm.trans hf0⟩
      -- Step 2: Apply t-disintegration to H
      obtain ⟨St, _, hSt_deg, hSt_max, hSt_edges, hSt_empty⟩ :=
        alpha_disintegration_core H t N Finset.univ (Finset.card_univ)
      by_cases hSt_e : St = ∅
      · have hNt_le : t ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
        have hb := hSt_empty hSt_e hNt_le
        rw [inducedDoubleEdges_univ, Finset.card_univ] at hb
        have hle_ft : t * (t - 1) + 2 * t * (N - t) ≤ kopylovDoubleBound N k t := by
          unfold kopylovDoubleBound
          have : k = 2 * t + 1 ∨ k = 2 * t + 2 := by omega
          rcases this with hk1 | hk2
          · have h1 : k - t = t + 1 := by omega
            have h3 : N - k + t = N - t - 1 := by omega
            rw [h1, h3]; simp only [Nat.add_sub_cancel]
            have hNt : 1 ≤ N - t := by omega
            zify [hNt, show 1 ≤ t by omega, show t ≤ N by omega]; linarith
          · have h1 : k - t = t + 2 := by omega
            have h3 : N - k + t = N - t - 2 := by omega
            rw [h1, h3]
            have h2 : t + 2 - 1 = t + 1 := by omega
            rw [h2]
            have hNt : 2 ≤ N - t := by omega
            zify [hNt, show 1 ≤ t by omega, show t ≤ N by omega]; linarith
        exact hb.trans (hle_ft.trans (le_max_right _ _))
      -- Helper: Longest path maximality between two sets X, Y
      have hmax_nonedge_contradiction : ∀ (X Y : Finset V) (dx dy : ℕ),
          k ≤ dx + dy →
          (∀ x ∈ X, dx ≤ (H.neighborFinset x ∩ X).card) →
          (∀ y ∈ Y, dy ≤ (H.neighborFinset y ∩ Y).card) →
          (∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ¬ H.Adj x y) → False := by
        intro X Y dx dy hsum hXdeg hYdeg ⟨x0, hx0, y0, hy0, hne0, hnadj0⟩
        let Pset := (Finset.range (N + 1)).filter (fun m =>
          ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ¬ H.Adj x y ∧
            ∃ P : Fin (m + 1) → V, IsSPath H m P ∧ P ⟨0, by omega⟩ = x ∧ P ⟨m, by omega⟩ = y)
        have hPset_ne : Pset.Nonempty := by
          obtain ⟨m0, P0, hm0, hP0s, hP0_0, hP0_m⟩ := hk_closed x0 y0 hne0 hnadj0
          have hm0_le : m0 + 1 ≤ N := by
            have := Fintype.card_le_of_injective P0 hP0s.1; simpa using this
          exact ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            ⟨x0, hx0, y0, hy0, hne0, hnadj0, P0, hP0s, hP0_0, hP0_m⟩⟩⟩
        obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image Pset id hPset_ne
        obtain ⟨x, hxX, y, hyY, hxy_ne, hxy_nadj, P, hPs, hP0, hPm⟩ := (Finset.mem_filter.mp hm_mem).2
        have hm_ge : k - 1 ≤ m := by
          obtain ⟨m0, P0, hm0, hP0s, hP0_0, hP0_m⟩ := hk_closed x y hxy_ne hxy_nadj
          have hm0_le : m0 + 1 ≤ N := by
            have := Fintype.card_le_of_injective P0 hP0s.1; simpa using this
          have hmem0 : m0 ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            ⟨x, hxX, y, hyY, hxy_ne, hxy_nadj, P0, hP0s, hP0_0, hP0_m⟩⟩
          have := hm_max m0 hmem0; simp at this; omega
        have hx_on_P : ∀ x' ∈ H.neighborFinset x ∩ X, ∃ i : Fin (m + 1), P i = x' := by
          intro x' hx'
          obtain ⟨hadj_xx', hx'X⟩ := Finset.mem_inter.mp hx'
          have hadj_xx' := (mem_neighborFinset H x x').mp hadj_xx'
          by_contra hout; push Not at hout
          let P' : Fin (m + 2) → V := fun i =>
            if h0 : i.1 = 0 then x' else P ⟨i.1 - 1, by omega⟩
          have hP'_inj : Function.Injective P' := by
            intro a b hab
            dsimp only [P'] at hab
            split_ifs at hab with ha0 hb0 hb0
            · exact Fin.ext (by omega)
            · exact (hout ⟨b.1 - 1, by omega⟩ hab.symm).elim
            · exact (hout ⟨a.1 - 1, by omega⟩ hab).elim
            · have hval := congrArg Fin.val (hPs.1 hab); dsimp at hval; exact Fin.ext (by omega)
          have hP'_adj : ∀ i : Fin (m + 1), H.Adj (P' i.castSucc) (P' i.succ) := by
            intro i
            by_cases hi0 : i.1 = 0
            · have h1 : P' i.castSucc = x' := by dsimp only [P', Fin.val_castSucc]; rw [dif_pos hi0]
              have h2 : P' i.succ = x := by
                dsimp only [P', Fin.val_succ]; rw [dif_neg (by omega)]
                have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact hP0
              rw [h1, h2]; exact hadj_xx'.symm
            · have h1 : P' i.castSucc = P ⟨i.1 - 1, by omega⟩ := by dsimp only [P', Fin.val_castSucc]; rw [dif_neg hi0]
              have h2 : P' i.succ = P ⟨i.1, by omega⟩ := by
                dsimp only [P', Fin.val_succ]; rw [dif_neg (by omega)]; rfl
              rw [h1, h2]
              have hstep := hPs.2 ⟨i.1 - 1, by omega⟩
              have ha1 : (⟨i.1 - 1, by omega⟩ : Fin m).castSucc = ⟨i.1 - 1, by omega⟩ := rfl
              have ha2 : (⟨i.1 - 1, by omega⟩ : Fin m).succ = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [ha1, ha2] at hstep
          by_cases hadj_y : H.Adj x' y
          · have hcyc : Cycles.IsSimpleCycle H (m + 2) P' := by
              refine ⟨by omega, hP'_inj, fun i => ?_⟩
              by_cases hil : i.1 + 1 < m + 2
              · have hm1 : (i.1 + 1) % (m + 2) = i.1 + 1 := Nat.mod_eq_of_lt hil
                have h1 : P' i = P' (⟨i.1, by omega⟩ : Fin (m + 1)).castSucc := rfl
                have h2 : P' ⟨(i.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = P' (⟨i.1, by omega⟩ : Fin (m + 1)).succ :=
                  congrArg P' (Fin.ext hm1)
                rw [h1, h2]; exact hP'_adj ⟨i.1, by omega⟩
              · have hieq : i.1 = m + 1 := by omega
                have hm0 : (i.1 + 1) % (m + 2) = 0 := by
                  rw [show i.1 + 1 = m + 2 by omega, Nat.mod_self]
                have h1 : P' i = y := by
                  dsimp only [P']; rw [dif_neg (by omega)]
                  have hidx : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx]; exact hPm
                have h2 : P' ⟨(i.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = x' := by
                  dsimp only [P']; rw [dif_pos hm0]
                rw [h1, h2]; exact hadj_y.symm
            exact hHno (m + 2) P' (by omega) hcyc
          · have hm1_le : m + 2 ≤ N := by
              have := Fintype.card_le_of_injective P' hP'_inj; simpa using this
            have hx'y_ne : x' ≠ y := fun h => hout ⟨m, by omega⟩ (hPm.trans h.symm)
            have hP'0 : P' ⟨0, by omega⟩ = x' := by dsimp only [P']; rw [dif_pos rfl]
            have hP'last : P' ⟨m + 1, by omega⟩ = y := by
              dsimp only [P']; rw [dif_neg (by omega)]
              have : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp)
              rw [this]; exact hPm
            have hmem1 : m + 1 ∈ Pset := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega),
               ⟨x', hx'X, y, hyY, hx'y_ne, hadj_y, P', ⟨hP'_inj, hP'_adj⟩, hP'0, hP'last⟩⟩
            have := hm_max (m + 1) hmem1; simp at this
        have hy_on_P : ∀ y' ∈ H.neighborFinset y ∩ Y, ∃ j : Fin (m + 1), P j = y' := by
          intro y' hy'
          obtain ⟨hadj_yy', hy'Y⟩ := Finset.mem_inter.mp hy'
          have hadj_yy' := (mem_neighborFinset H y y').mp hadj_yy'
          by_contra hout; push Not at hout
          let P' : Fin (m + 2) → V := fun i =>
            if hi : i.1 ≤ m then P ⟨i.1, by omega⟩ else y'
          have hP'_inj : Function.Injective P' := by
            intro a b hab
            dsimp only [P'] at hab
            split_ifs at hab with ha hb hb
            · have hval := congrArg Fin.val (hPs.1 hab); dsimp at hval; exact Fin.ext (by omega)
            · exact (hout ⟨a.1, by omega⟩ hab).elim
            · exact (hout ⟨b.1, by omega⟩ hab.symm).elim
            · exact Fin.ext (by omega)
          have hP'_adj : ∀ i : Fin (m + 1), H.Adj (P' i.castSucc) (P' i.succ) := by
            intro i
            by_cases hil : i.1 < m
            · have h1 : P' i.castSucc = P ⟨i.1, by omega⟩ := by
                dsimp only [P', Fin.val_castSucc]; rw [dif_pos (by omega)]
              have h2 : P' i.succ = P ⟨i.1 + 1, by omega⟩ := by
                dsimp only [P', Fin.val_succ]; rw [dif_pos (by omega)]
              rw [h1, h2]; exact hPs.2 ⟨i.1, hil⟩
            · have hieq : i.1 = m := by omega
              have h1 : P' i.castSucc = y := by
                dsimp only [P', Fin.val_castSucc]; rw [dif_pos (by omega)]
                have hidx : (⟨i.1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext hieq
                rw [hidx]; exact hPm
              have h2 : P' i.succ = y' := by dsimp only [P', Fin.val_succ]; rw [dif_neg (by omega)]
              rw [h1, h2]; exact hadj_yy'
          by_cases hadj_x : H.Adj x y'
          · have hcyc : Cycles.IsSimpleCycle H (m + 2) P' := by
              refine ⟨by omega, hP'_inj, fun i => ?_⟩
              by_cases hil : i.1 + 1 < m + 2
              · have hm1 : (i.1 + 1) % (m + 2) = i.1 + 1 := Nat.mod_eq_of_lt hil
                have h1 : P' i = P' (⟨i.1, by omega⟩ : Fin (m + 1)).castSucc := rfl
                have h2 : P' ⟨(i.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = P' (⟨i.1, by omega⟩ : Fin (m + 1)).succ :=
                  congrArg P' (Fin.ext hm1)
                rw [h1, h2]; exact hP'_adj ⟨i.1, by omega⟩
              · have hieq : i.1 = m + 1 := by omega
                have hm0 : (i.1 + 1) % (m + 2) = 0 := by
                  rw [show i.1 + 1 = m + 2 by omega, Nat.mod_self]
                have h1 : P' i = y' := by dsimp only [P']; rw [dif_neg (by omega)]
                have h2 : P' ⟨(i.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = x := by
                  dsimp only [P']; rw [dif_pos (by omega)]
                  have hidx : (⟨(i.1 + 1) % (m + 2), by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext hm0
                  rw [hidx]; exact hP0
                rw [h1, h2]; exact hadj_x.symm
            exact hHno (m + 2) P' (by omega) hcyc
          · have hm1_le : m + 2 ≤ N := by
              have := Fintype.card_le_of_injective P' hP'_inj; simpa using this
            have hxy'_ne : x ≠ y' := fun h => hout ⟨0, by omega⟩ (hP0.trans h)
            have hP'0 : P' ⟨0, by omega⟩ = x := by dsimp only [P']; rw [dif_pos (by omega)]; exact hP0
            have hP'last : P' ⟨m + 1, by omega⟩ = y' := by dsimp only [P']; rw [dif_neg (by omega)]
            have hmem1 : m + 1 ∈ Pset := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega),
               ⟨x, hxX, y', hy'Y, hxy'_ne, hadj_x, P', ⟨hP'_inj, hP'_adj⟩, hP'0, hP'last⟩⟩
            have := hm_max (m + 1) hmem1; simp at this
        let A : Finset ℕ := (Finset.Ico 1 (m + 1)).filter (fun i =>
          ∃ hi : i ≤ m, H.Adj (P ⟨0, by omega⟩) (P ⟨i, by omega⟩))
        let B : Finset ℕ := (Finset.range m).filter (fun j =>
          ∃ hj : j < m, H.Adj (P ⟨m, by omega⟩) (P ⟨j, by omega⟩))
        have hA_card : dx ≤ A.card := by
          have hinj : (H.neighborFinset x ∩ X).card ≤ A.card := by
            refine Finset.card_le_card_of_injOn (fun x' =>
              if h : ∃ i : Fin (m + 1), P i = x' then (Classical.choose h).1 else 0) ?_ ?_
            · intro x' hx'
              have hex := hx_on_P x' hx'
              simp only [hex, ↓reduceDIte]
              let idx := Classical.choose hex
              have hidx : P idx = x' := Classical.choose_spec hex
              have hadj : H.Adj x x' := (mem_neighborFinset H x x').mp (Finset.mem_inter.mp hx').1
              have hidx_pos : 1 ≤ idx.1 := by
                by_contra h0; have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, hP0] at hidx; exact hadj.ne hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hidx_pos, idx.2⟩,
                ⟨by omega, by rw [hP0, hidx]; exact hadj⟩⟩
            · intro x1 hx1 x2 hx2 heq
              have h1 := hx_on_P x1 hx1; have h2 := hx_on_P x2 hx2
              simp only [h1, h2, ↓reduceDIte] at heq
              rw [← Classical.choose_spec h1, ← Classical.choose_spec h2]
              exact congrArg P (Fin.ext heq)
          exact (hXdeg x hxX).trans hinj
        have hB_card : dy ≤ B.card := by
          have hinj : (H.neighborFinset y ∩ Y).card ≤ B.card := by
            refine Finset.card_le_card_of_injOn (fun y' =>
              if h : ∃ j : Fin (m + 1), P j = y' then (Classical.choose h).1 else 0) ?_ ?_
            · intro y' hy'
              have hex := hy_on_P y' hy'
              simp only [hex, ↓reduceDIte]
              let idx := Classical.choose hex
              have hidx : P idx = y' := Classical.choose_spec hex
              have hadj : H.Adj y y' := (mem_neighborFinset H y y').mp (Finset.mem_inter.mp hy').1
              have hidx_lt : idx.1 < m := by
                by_contra hge; have : idx = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, hPm] at hidx; exact hadj.ne hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt,
                ⟨hidx_lt, by rw [hPm, hidx]; exact hadj⟩⟩
            · intro y1 hy1 y2 hy2 heq
              have h1 := hy_on_P y1 hy1; have h2 := hy_on_P y2 hy2
              simp only [h1, h2, ↓reduceDIte] at heq
              rw [← Classical.choose_spec h1, ← Classical.choose_spec h2]
              exact congrArg P (Fin.ext heq)
          exact (hYdeg y hyY).trans hinj
        have hAne : A.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩,
          ⟨by omega, hPs.2 ⟨0, by omega⟩⟩⟩⟩
        have hBne : B.Nonempty := ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          ⟨by omega, by have := (hPs.2 ⟨m - 1, by omega⟩).symm; convert this using 2 <;> (ext; simp; try omega)⟩⟩⟩
        obtain ⟨len, f, hlen, hcyc⟩ := kopylov_path_cycle_general hH2c (by omega) hPs A B hAne hBne
          (fun i hi => ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩)
          (fun j hj => (Finset.mem_filter.mp hj).2)
        exact hHno len f (by omega) hcyc
      -- Step 3: St is a clique
      have hSt_clq : ∀ x ∈ St, ∀ y ∈ St, x ≠ y → H.Adj x y := by
        intro x hx y hy hne
        by_contra hnadj
        exact hmax_nonedge_contradiction St St (t + 1) (t + 1) (by omega) hSt_deg hSt_deg ⟨x, hx, y, hy, hne, hnadj⟩
      -- Step 4: t + 2 ≤ r ≤ k - 2
      let r := St.card
      have hr_ge : t + 2 ≤ r := by
        obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hSt_e
        have h1 := hSt_deg x0 hx0
        have hsub : H.neighborFinset x0 ∩ St ⊆ St.erase x0 := by
          intro w hw
          have hadj := (mem_neighborFinset H x0 w).mp (Finset.mem_inter.mp hw).1
          exact Finset.mem_erase.mpr ⟨hadj.ne.symm, (Finset.mem_inter.mp hw).2⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx0] at h2; omega
      have hr_le : r ≤ k - 2 := by
        by_contra hge
        obtain ⟨len, f, hlen, hcyc⟩ :=
          clique_in_two_connected_gives_cycle hH2c (by omega) hNk St (by omega) hSt_clq
        exact hHno len f hlen hcyc
      -- Step 5: Apply (k - r)-disintegration to H
      have hkr_ge2 : 2 ≤ k - r := by omega
      have hkr_le_t : k - r ≤ t := by omega
      obtain ⟨S', _, hS'_deg, hS'_max, hS'_edges, _⟩ :=
        alpha_disintegration_core H (k - r) N Finset.univ (Finset.card_univ)
      have hSt_sub_S' : St ⊆ S' :=
        hS'_max St (Finset.subset_univ St) (fun v hv => by have := hSt_deg v hv; omega)
      have hS'_eq : S' = St := by
        by_contra hne_set
        have hex_nonedge : ∃ x ∈ St, ∃ y ∈ S', x ≠ y ∧ ¬ H.Adj x y := by
          have hex_y : ∃ y ∈ S', y ∉ St := by
            by_contra hall; push Not at hall
            exact hne_set (Finset.Subset.antisymm hall hSt_sub_S')
          obtain ⟨y, hyS', hy_not_St⟩ := hex_y
          by_contra hall_adj; push Not at hall_adj
          have hy_all : ∀ x ∈ St, H.Adj x y := fun x hx =>
            hall_adj x hx y hyS' (fun h => hy_not_St (h ▸ hx))
          have hT_deg : ∀ v ∈ insert y St, t + 1 ≤ (H.neighborFinset v ∩ insert y St).card := by
            intro v hv
            rcases Finset.mem_insert.mp hv with hvy | hvSt
            · subst hvy
              have hsub : St ⊆ H.neighborFinset v ∩ insert v St := fun x hx =>
                Finset.mem_inter.mpr ⟨(mem_neighborFinset H v x).mpr (hy_all x hx).symm,
                  Finset.mem_insert_of_mem hx⟩
              have := Finset.card_le_card hsub; omega
            · have hsub : H.neighborFinset v ∩ St ⊆ H.neighborFinset v ∩ insert y St :=
                Finset.inter_subset_inter_left (Finset.subset_insert y St)
              exact (hSt_deg v hvSt).trans (Finset.card_le_card hsub)
          have hT_sub := hSt_max (insert y St) (Finset.subset_univ _) hT_deg
          exact hy_not_St (hT_sub (Finset.mem_insert_self y St))
        have hSt_clq_deg : ∀ x ∈ St, r - 1 ≤ (H.neighborFinset x ∩ St).card := by
          intro x hx
          have hsub : St.erase x ⊆ H.neighborFinset x ∩ St := fun w hw =>
            Finset.mem_inter.mpr ⟨(mem_neighborFinset H x w).mpr
              (hSt_clq x hx w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm),
              (Finset.mem_erase.mp hw).2⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_erase_of_mem hx] at this
        exact hmax_nonedge_contradiction St S' (r - 1) (k - r + 1) (by omega)
          hSt_clq_deg hS'_deg hex_nonedge
      rw [hS'_eq, inducedDoubleEdges_univ, Finset.card_univ] at hS'_edges
      have hclq_e := inducedDoubleEdges_le_clique H St
      have hbound_kr : 2 * H.edgeSet.ncard ≤ kopylovDoubleBound N k (k - r) := by
        unfold kopylovDoubleBound
        have h1 : k - (k - r) = r := by omega
        have h2 : N - k + (k - r) = N - r := by omega
        rw [h1, h2]
        exact hS'_edges.trans (Nat.add_le_add_right hclq_e _)
      exact hbound_kr.trans (kopylovDoubleBound_le_endpoints hk hNk rfl hkr_ge2 hkr_le_t)

/-- **General Kopylov's Theorem (Kopylov 1977) — exact edge-count form:**
    For every `k ≥ 5` and `N ≥ k`, every 2-connected graph `G` on `N` vertices with no simple
    cycle of length `≥ k` satisfies
    `G.edgeSet.ncard ≤ max (kopylovEdgeBound N k 2) (kopylovEdgeBound N k ((k - 1) / 2))`. -/
theorem kopylov_2connected_edges {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 5 ≤ k) (hNk : k ≤ Fintype.card V)
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    (hnoCk : ∀ (len : ℕ) (f : Fin len → V), k ≤ len → ¬ Cycles.IsSimpleCycle G len f) :
    G.edgeSet.ncard ≤
      max (kopylovEdgeBound (Fintype.card V) k 2)
          (kopylovEdgeBound (Fintype.card V) k ((k - 1) / 2)) := by
  have h := kopylov_2connected_general hk hNk G h2c hnoCk
  rw [← two_mul_kopylovEdgeBound, ← two_mul_kopylovEdgeBound] at h
  have h2 : 2 * G.edgeSet.ncard ≤
      2 * max (kopylovEdgeBound (Fintype.card V) k 2)
              (kopylovEdgeBound (Fintype.card V) k ((k - 1) / 2)) := by
    rw [mul_max_of_nonneg _ _ (Nat.zero_le 2)]; exact h
  omega

/-! ### Part 5: Explicit Corollaries (`k = 7, 8, 9`) for `n ≤ 25` -/

/-- Corollary (`k = 8`, circumference `≤ 7`): every 2-connected graph on `N ≥ 8` vertices with no
    simple cycle of length `≥ 8` has at most `3 * N - 5` edges (in particular `≤ 31` for `N = 12`). -/
theorem kopylov_2connected_no_C8 {V : Type*} [Fintype V] [DecidableEq V]
    (hN8 : 8 ≤ Fintype.card V) (G : SimpleGraph V) (h2c : IsTwoConnected G)
    (hnoC8 : ∀ (len : ℕ) (f : Fin len → V), 8 ≤ len → ¬ Cycles.IsSimpleCycle G len f) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 5 := by
  have h := kopylov_2connected_edges (k := 8) (by omega) hN8 G h2c hnoC8
  have hc6 : Nat.choose 6 2 = 15 := rfl
  have hc5 : Nat.choose 5 2 = 10 := rfl
  have h1 : kopylovEdgeBound (Fintype.card V) 8 2 = 15 + 2 * (Fintype.card V - 6) := by
    unfold kopylovEdgeBound; simp only [show 8 - 2 = 6 by rfl, hc6]; omega
  have h2 : kopylovEdgeBound (Fintype.card V) 8 ((8 - 1) / 2) = 10 + 3 * (Fintype.card V - 5) := by
    unfold kopylovEdgeBound; simp only [show (8 - 1) / 2 = 3 by rfl, show 8 - 3 = 5 by rfl, hc5]; omega
  rw [h1, h2] at h; omega

/-- Corollary (`k = 9`, circumference `≤ 8`): every 2-connected graph on `N ≥ 9` vertices with no
    simple cycle of length `≥ 9` has at most `max (2 * N + 7) (4 * N - 10)` edges
    (in particular `≤ 38` for `N = 12`). -/
theorem kopylov_2connected_no_C9 {V : Type*} [Fintype V] [DecidableEq V]
    (hN9 : 9 ≤ Fintype.card V) (G : SimpleGraph V) (h2c : IsTwoConnected G)
    (hnoC9 : ∀ (len : ℕ) (f : Fin len → V), 9 ≤ len → ¬ Cycles.IsSimpleCycle G len f) :
    G.edgeSet.ncard ≤ max (2 * Fintype.card V + 7) (4 * Fintype.card V - 10) := by
  have h := kopylov_2connected_edges (k := 9) (by omega) hN9 G h2c hnoC9
  have hc7 : Nat.choose 7 2 = 21 := rfl
  have hc5 : Nat.choose 5 2 = 10 := rfl
  have h1 : kopylovEdgeBound (Fintype.card V) 9 2 = 21 + 2 * (Fintype.card V - 7) := by
    unfold kopylovEdgeBound; simp only [show 9 - 2 = 7 by rfl, hc7]; omega
  have h2 : kopylovEdgeBound (Fintype.card V) 9 ((9 - 1) / 2) = 10 + 4 * (Fintype.card V - 5) := by
    unfold kopylovEdgeBound; simp only [show (9 - 1) / 2 = 4 by rfl, show 9 - 4 = 5 by rfl, hc5]; omega
  rw [h1, h2] at h; omega

end Erdos580.KopylovGeneral
