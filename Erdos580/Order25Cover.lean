import Erdos580.Order25Class

/-! A certificate bounds the edges of a graph avoiding a specified tree.
A group is a list of edge codes. Each pair in a group has a witness
embedding using just that pair and known edges, so at most one can occur.
A singleton exclusion has a witness using one edge. -/

open SimpleGraph Erdos580.Order25Class
open scoped Classical
namespace Erdos580.Order25Cover

def code (i j : ℕ) := 12 * min i j + max i j

def pool (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (code i)

def ring (c : ℕ) : List ℕ := (List.range c).map fun i => code i ((i+1)%c)

def atV (w : List ℕ) (i : ℕ) := w[i]?.getD 0

def fits (t : Order8Tag) (b w : List ℕ) : Bool :=
  decide (w.length = 8) && decide w.Nodup && w.all (· < 12) &&
  t.edges.all fun p => b.contains (code (atV w p.1) (atV w p.2))

variable {V : Type*} {G : SimpleGraph V} {f : ℕ → V} {t : Order8Tag}

def hit (G : SimpleGraph V) (f : ℕ → V) (e : ℕ) := G.Adj (f (e/12)) (f (e%12))

lemma hit_code {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    hit G f (code i j) ↔ G.Adj (f i) (f j) := by
  unfold hit code
  rw [show (12 * min i j + max i j) / 12 = min i j by omega,
      show (12 * min i j + max i j) % 12 = max i j by omega]
  rcases le_total i j with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, adj_comm]

def Inside (G : SimpleGraph V) (f : ℕ → V) (b : List ℕ) := ∀ e ∈ b, hit G f e

def Distinct (f : ℕ → V) := ∀ i j : ℕ, i < 12 → j < 12 → f i = f j → i = j

lemma fits_sound {b w : List ℕ} (hf : Distinct f) (hb : Inside G f b)
    (h : fits t b w) : t.graph.IsContained G := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hn, hu⟩, hr⟩, he⟩ := h
  have hw (i : Fin 8) : atV w i = w[i.val]'(by omega) := by
    simp [atV, List.getElem?_eq_getElem (show i.val < w.length by omega)]
  have lt (i : Fin 8) : atV w i < 12 := by rw [hw]; exact hr _ (List.getElem_mem _)
  refine embed_graphOfEdges (fun i => f (atV w i)) ?_ ?_
  · intro i j hij
    have h' := hf _ _ (lt i) (lt j) hij
    rw [hw, hw] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hu).mp h')
  · intro p hp
    exact (hit_code (lt p.1) (lt p.2)).mp (hb _ (he p hp))

def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a::l => l.map (fun b => (a,b)) ++ pairs l

lemma pair_mem {a b : ℕ} {l : List ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (a,b) ∈ pairs l ∨ (b,a) ∈ pairs l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [pairs]
    rcases List.mem_cons.mp ha with rfl|ha'
    · left; exact List.mem_append_left _ (List.mem_map.mpr ⟨b, (List.mem_cons.mp hb).resolve_left hne.symm, rfl⟩)
    rcases List.mem_cons.mp hb with rfl|hb
    · right; exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha', rfl⟩)
    exact (ih ha' hb).imp (List.mem_append_right _) (List.mem_append_right _)

-- An empty witness uses maximality of the cycle. The two edges insert
-- the same outside vertex between two consecutive cycle vertices.
def blocked (c a b : ℕ) : Bool :=
  decide (a%12 = b%12 ∧ c ≤ a%12 ∧ a/12 < c ∧ b/12 < c ∧
    ((a/12+1)%c = b/12 ∨ (b/12+1)%c = a/12))

def Maximal (G : SimpleGraph V) (f : ℕ → V) (c : ℕ) :=
  ∀ a b, blocked c a b → hit G f a → hit G f b → False

def verify (t : Order8Tag) (c : ℕ) (base : List ℕ) :
    List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | (a,b)::ps, w::ws =>
    (if w.isEmpty then blocked c a b else fits t (a::b::base) w) && verify t c base ps ws

structure Avoid (G : SimpleGraph V) (f : ℕ → V) (t : Order8Tag) (c : ℕ) (base : List ℕ) : Prop where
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

def check (t : Order8Tag) (c n k : ℕ) (base absent : List ℕ) : Cert → Bool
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

end Erdos580.Order25Cover

