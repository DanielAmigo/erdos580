import Erdos580.Order28

/-! Edge-cover certificates for the normalized set of 14 vertices.
The pattern order is variable. A certificate proves an edge upper bound
if that pattern is absent. All embeddings and splits are checked in Lean. -/

open SimpleGraph
open scoped Classical
namespace Erdos580.Order28Cover

structure Pattern where
  size : ℕ
  edges : List (Fin size × Fin size)

def graphOfEdges {m : ℕ} (es : List (Fin m × Fin m)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- To embed `graphOfEdges es` into `G`, it suffices to give an injective map `f : Fin m → V`
    preserving each edge in `es`. -/
lemma embed_graphOfEdges {m : ℕ} {V : Type*} {G : SimpleGraph V} {es : List (Fin m × Fin m)}
    (f : Fin m → V) (hf_inj : Function.Injective f)
    (hf_edges : ∀ p ∈ es, G.Adj (f p.1) (f p.2)) :
    (graphOfEdges es).IsContained G := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro u v ⟨_, h⟩
  rcases h with h | h
  · exact hf_edges (u, v) h
  · exact (hf_edges (v, u) h).symm

abbrev Pattern.graph (t : Pattern) := graphOfEdges t.edges

def code (i j : ℕ) := 14 * min i j + max i j

def pool (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (code i)

def ring (c : ℕ) : List ℕ := (List.range c).map fun i => code i ((i+1)%c)

def atV (w : List ℕ) (i : ℕ) := w[i]?.getD 0

def fits (t : Pattern) (b w : List ℕ) : Bool :=
  decide (w.length = t.size) && decide w.Nodup && w.all (· < 14) &&
  t.edges.all fun p => b.contains (code (atV w p.1) (atV w p.2))

variable {V : Type*} {G : SimpleGraph V} {f : ℕ → V} {t : Pattern}

def hit (G : SimpleGraph V) (f : ℕ → V) (e : ℕ) := G.Adj (f (e/14)) (f (e%14))

lemma hit_code {i j : ℕ} (hi : i < 14) (hj : j < 14) :
    hit G f (code i j) ↔ G.Adj (f i) (f j) := by
  unfold hit code
  rw [show (14 * min i j + max i j) / 14 = min i j by omega,
      show (14 * min i j + max i j) % 14 = max i j by omega]
  rcases le_total i j with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, adj_comm]

def Inside (G : SimpleGraph V) (f : ℕ → V) (b : List ℕ) := ∀ e ∈ b, hit G f e

def Distinct (f : ℕ → V) := ∀ i j : ℕ, i < 14 → j < 14 → f i = f j → i = j

lemma fits_sound {b w : List ℕ} (hf : Distinct f) (hb : Inside G f b)
    (h : fits t b w) : t.graph.IsContained G := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hn, hu⟩, hr⟩, he⟩ := h
  have hw (i : Fin t.size) : atV w i = w[i.val]'(by omega) := by
    simp [atV, List.getElem?_eq_getElem (show i.val < w.length by omega)]
  have lt (i : Fin t.size) : atV w i < 14 := by rw [hw]; exact hr _ (List.getElem_mem _)
  refine embed_graphOfEdges (fun i => f (atV w i)) ?_ ?_
  · intro i j hij
    have h' := hf _ _ (lt i) (lt j) hij
    rw [hw, hw] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hu).mp h')
  · intro p hp
    exact (hit_code (lt p.1) (lt p.2)).mp (hb _ (he p hp))

open Erdos580.Order25Cover (pairs pair_mem)

-- An empty witness uses maximality of the cycle. The two edges insert
-- the same outside vertex between two consecutive cycle vertices.
def blocked (c a b : ℕ) : Bool :=
  decide (a%14 = b%14 ∧ c ≤ a%14 ∧ a/14 < c ∧ b/14 < c ∧
    ((a/14+1)%c = b/14 ∨ (b/14+1)%c = a/14))

def Maximal (G : SimpleGraph V) (f : ℕ → V) (c : ℕ) :=
  ∀ a b, blocked c a b → hit G f a → hit G f b → False

def verify (t : Pattern) (c : ℕ) (base : List ℕ) :
    List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | (a,b)::ps, w::ws =>
    (if w.isEmpty then blocked c a b else fits t (a::b::base) w) && verify t c base ps ws

structure Avoid (G : SimpleGraph V) (f : ℕ → V) (t : Pattern) (c : ℕ) (base : List ℕ) : Prop where
  inj : Distinct f
  maximal : Maximal G f c
  known : Inside G f base
  free : ¬t.graph.IsContained G

variable {base : List ℕ} {c : ℕ}

lemma verify_sound (h : Avoid G f t c base) {ps : List (ℕ × ℕ)} {ws : List (List ℕ)}
    (ok : verify t c base ps ws) : ∀ p ∈ ps, hit G f p.1 → hit G f p.2 → False := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    cases ws with
    | nil => simp [verify] at ok
    | cons w ws =>
      rw [verify, Bool.and_eq_true] at ok
      intro p hp ha hb
      rcases List.mem_cons.mp hp with rfl|hp
      · have ho := ok.1
        split at ho
        · exact h.maximal a b ho ha hb
        · apply h.free (fits_sound h.inj _ ho)
          intro e he
          rcases List.mem_cons.mp he with rfl|he
          · exact ha
          rcases List.mem_cons.mp he with rfl|he
          · exact hb
          exact h.known e he
      · exact ih ok.2 p hp ha hb

abbrev Group := List ℕ × List (List ℕ)
noncomputable def actual (G : SimpleGraph V) (f : ℕ → V) (l : List ℕ) :=
  l.toFinset.filter (hit G f)

lemma actual_le (h : Avoid G f t c base) {gs : List Group}
    (ok : gs.all fun g => verify t c base (pairs g.1) g.2) :
    (actual G f (gs.flatMap Prod.fst)).card ≤ gs.length := by
  induction gs with
  | nil => simp [actual]
  | cons g gs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have h1 : (actual G f g.1).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [actual, Finset.mem_filter, List.mem_toFinset] at ha hb
      by_contra hn
      rcases pair_mem ha.1 hb.1 hn with hab|hab
      · exact verify_sound h ok.1 _ hab ha.2 hb.2
      · exact verify_sound h ok.1 _ hab hb.2 ha.2
    have hu : actual G f ((g::gs).flatMap Prod.fst) =
        actual G f g.1 ∪ actual G f (gs.flatMap Prod.fst) := by
      simp [actual, Finset.filter_union]
    rw [hu, List.length_cons]
    exact (Finset.card_union_le _ _).trans (by have := ih ok.2; omega)

inductive Cert where
  | fork (e : ℕ) (yes no : Cert)
  | leaf (excluded : List (ℕ × List ℕ)) (gs : List Group)

def check (t : Pattern) (c n k : ℕ) (base absent : List ℕ) : Cert → Bool
  | .fork e y z => check t c n k (e::base) absent y && check t c n k base (e::absent) z
  | .leaf xs gs =>
    decide (gs.length < k) &&
    (xs.all fun p => fits t (p.1::base) p.2) &&
    (gs.all fun g => verify t c base (pairs g.1) g.2) &&
    (pool n).all fun e => (absent ++ xs.map Prod.fst ++ gs.flatMap Prod.fst).contains e

lemma check_sound {n k : ℕ} (h : Avoid G f t c base) {absent : List ℕ}
    (ha : ∀ a ∈ absent, ¬hit G f a) {cert : Cert} (ok : check t c n k base absent cert) :
    (actual G f (pool n)).card < k := by
  induction cert generalizing base absent with
  | fork e y z iy iz =>
    rw [check, Bool.and_eq_true] at ok
    by_cases he : hit G f e
    · exact iy {h with known := by simp [Inside, he]; exact h.known} ha ok.1
    · exact iz h (by simp [he]; exact ha) ok.2
  | leaf xs gs =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (lt_of_le_of_lt (actual_le h ok.1.2) ok.1.1.1)
    intro e he
    simp only [actual, Finset.mem_filter, List.mem_toFinset] at he ⊢
    refine ⟨?_, he.2⟩
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 e he.1)
    rcases List.mem_append.mp hm with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · exact (ha _ hx he.2).elim
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exfalso
      apply h.free (fits_sound h.inj _ (List.all_eq_true.mp ok.1.1.2 p hp))
      intro a ha'
      rcases List.mem_cons.mp ha' with rfl|hm'
      · exact he.2
      · exact h.known a hm'
    · exact hx

variable {V W : Type*} [Fintype W]

lemma edge_bound {G : SimpleGraph V} (H : SimpleGraph W) (g : W → V)
    (hg : Function.Injective g) (hadj : ∀ a b, H.Adj a b → G.Adj (g a) (g b))
    {n : ℕ} (hn : n ≤ 14) (f : ℕ → V)
    (hcover : ∀ x, ∃ i < n, f i = g x) :
    H.edgeSet.ncard ≤ (actual G f (pool n)).card := by
  let q : ℕ → Sym2 V := fun e => s(f (e / 14), f (e % 14))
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
        rw [show (14 * min i j + max i j) / 14 = min i j by omega,
            show (14 * min i j + max i j) % 14 = max i j by omega]
        rcases le_total i j with h|h
        · rw [min_eq_left h, max_eq_right h, hia, hjb]
        · rw [min_eq_right h, max_eq_left h, hia, hjb, Sym2.eq_swap]
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (Sym2.map.injective hg)] at h
  have heq : H.edgeFinset.card = H.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  exact heq ▸ h

lemma extend_order [Fintype V] (hv : Fintype.card V = 14) {c : ℕ} (hc : 0 < c)
    (C : Fin c → V) (hinj : Function.Injective C) :
    ∃ f : ℕ → V, Distinct f ∧ (∀ i : Fin c, f i = C i) ∧ ∀ x, ∃ i < 14, f i = x := by
  have hcl : c ≤ 14 := by
    have := Fintype.card_le_of_injective C hinj
    rwa [Fintype.card_fin, hv] at this
  have aux : ∀ n : ℕ, c ≤ n → n ≤ 14 → ∃ f : ℕ → V,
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
  obtain ⟨f,hf,he⟩ := aux 14 hcl le_rfl
  refine ⟨f,hf,he,?_⟩
  have hu : (Finset.range 14).image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_univ, hv]
    intro i hi j hj
    exact hf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  intro x
  simpa using (show x ∈ (Finset.range 14).image f by rw [hu]; simp)

lemma ring_inside {G : SimpleGraph V} {c : ℕ} {C : Fin c → V}
    (hC : Cycles.IsSimpleCycle G c C) (hc : c ≤ 14)
    {f : ℕ → V} (he : ∀ i : Fin c, f i = C i) : Inside G f (ring c) := by
  intro e h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  have hm := Nat.mod_lt (i+1) (show 0 < c by omega)
  rw [hit_code (by omega) (by omega), he ⟨i,hi'⟩, he ⟨_,hm⟩]
  exact hC.2.2 ⟨i,hi'⟩

lemma cycle_maximal {G : SimpleGraph V} {c : ℕ} {C : Fin c → V}
    (hC : Cycles.IsSimpleCycle G c C) (hc : c ≤ 14)
    (hmax : ∀ d > c, ∀ D : Fin d → V, ¬ Cycles.IsSimpleCycle G d D)
    {f : ℕ → V} (hf : Distinct f) (he : ∀ i : Fin c, f i = C i) : Maximal G f c := by
  intro a b hab ha hb
  rw [blocked, decide_eq_true_eq] at hab
  obtain ⟨heq,hout,hac,hbc,hor⟩ := hab
  let z := f (a%14)
  have hz : ∀ i : Fin c, C i ≠ z := by
    intro i hi
    rw [← he] at hi
    have := hf i (a%14) (by omega) (by omega) hi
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
  · apply hno_consec ⟨a/14,hac⟩
    rw [← he, ← he]; dsimp; rw [h]; exact ⟨ha.symm,hb.symm⟩
  · apply hno_consec ⟨b/14,hbc⟩
    rw [← he, ← he]; dsimp; rw [h]; exact ⟨hb.symm,ha.symm⟩


theorem pattern_of_covers {a k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hv : Fintype.card V = 14) (he : k ≤ G.edgeSet.ncard)
    (hex : ∃ c ≥ a, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f)
    (t : Pattern) (hcert : ∀ c, a ≤ c → c ≤ 14 → ∃ cert, check t c 14 k (ring c) [] cert) :
    t.graph.IsContained G := by
  let lengths := (Finset.range 15).filter fun c => a ≤ c ∧ ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f
  have hle {c : ℕ} {C : Fin c → V} (h : Cycles.IsSimpleCycle G c C) : c ≤ 14 := by
    have := Fintype.card_le_of_injective C h.2.1
    rwa [Fintype.card_fin, hv] at this
  have hne : lengths.Nonempty := by
    obtain ⟨c,hc,C,hC⟩ := hex
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle hC)),hc,C,hC⟩⟩
  let c := lengths.max' hne
  obtain ⟨_,lo,C,hC⟩ := Finset.mem_filter.mp (Finset.max'_mem lengths hne)
  have hmax : ∀ d > c, ∀ D : Fin d → V, ¬ Cycles.IsSimpleCycle G d D := by
    intro d hd D hD
    exact (Nat.not_le.mpr hd) (Finset.le_max' lengths d (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle hD)), le_trans lo hd.le,D,hD⟩))
  obtain ⟨f,hf,hfc,hs⟩ := extend_order hv (by have := hC.1; omega) C hC.2.1
  have hb := edge_bound (G := G) G id Function.injective_id (fun _ _ h => h) le_rfl f hs
  obtain ⟨cert,ok⟩ := hcert c lo (hle hC)
  by_contra hn
  have avoid : Avoid G f t c (ring c) :=
    ⟨hf, cycle_maximal hC (hle hC) hmax hf hfc, ring_inside hC (hle hC) hfc, hn⟩
  exact (Nat.not_lt.mpr (he.trans hb)) (check_sound avoid (by simp) ok)

end Erdos580.Order28Cover
