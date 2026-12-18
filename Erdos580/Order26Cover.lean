import Erdos580.Order28Cover
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! A longest path on c vertices supplies the known edges. A witness either
embeds the target or exhibits a longer path. All labels are below 13. -/
open SimpleGraph Erdos580.Order28Cover
open Erdos580.Order25Cover (pairs pair_mem)
open scoped Classical
namespace Erdos580.Order26Cover

def chain (n : ℕ) : Pattern :=
  ⟨n,(List.finRange (n-1)).map fun i =>
    (⟨i.val,by omega⟩,⟨i.val+1,by omega⟩)⟩

def base (c : ℕ) := (chain c).edges.map fun p => code p.1 p.2

variable {V : Type} {G : SimpleGraph V} {f : ℕ → V} {t : Pattern} {c : ℕ}

def fits13 (t : Pattern) (b w : List ℕ) : Bool :=
  decide (w.length = t.size) && decide w.Nodup && w.all (· < 13) &&
  t.edges.all fun p => b.contains (code (atV w p.1) (atV w p.2))

def Distinct13 (f : ℕ → V) := ∀ i j : ℕ, i < 13 → j < 13 → f i = f j → i = j

lemma fits13_sound {b w : List ℕ} (hf : Distinct13 f) (hb : Inside G f b)
    (h : fits13 t b w) : t.graph.IsContained G := by
  simp only [fits13, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hn, hu⟩, hr⟩, he⟩ := h
  have hw (i : Fin t.size) : atV w i = w[i.val]'(by omega) := by
    simp [atV, List.getElem?_eq_getElem (show i.val < w.length by omega)]
  have lt (i : Fin t.size) : atV w i < 13 := by rw [hw]; exact hr _ (List.getElem_mem _)
  refine embed_graphOfEdges (fun i => f (atV w i)) ?_ ?_
  · intro i j hij
    have h' := hf _ _ (lt i) (lt j) hij
    rw [hw, hw] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hu).mp h')
  · intro p hp
    exact (hit_code (Nat.lt_succ_of_lt (lt p.1)) (Nat.lt_succ_of_lt (lt p.2))).mp (hb _ (he p hp))


structure Missing (G : SimpleGraph V) (f : ℕ → V) (t : Pattern) (c : ℕ) (B : List ℕ) : Prop where
  inj : Distinct13 f
  known : Inside G f B
  free : ¬t.graph.IsContained G
  longest : ¬(chain (c+1)).graph.IsContained G

def witness (t : Pattern) (c : ℕ) (b w : List ℕ) :=
  fits13 t b w || fits13 (chain (c+1)) b w

variable {B : List ℕ}

lemma reject (h : Missing G f t c B) {b w : List ℕ} (hb : Inside G f b)
    (ok : witness t c b w) : False := by
  rcases Bool.or_eq_true_iff.mp ok with ht|hp
  · exact h.free (fits13_sound h.inj hb ht)
  · exact h.longest (fits13_sound h.inj hb hp)

def verifyPairs (t : Pattern) (c : ℕ) (B : List ℕ) : List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | (a,b)::ps, w::ws => witness t c (a::b::B) w && verifyPairs t c B ps ws

lemma pairs_sound (h : Missing G f t c B) {ps : List (ℕ × ℕ)} {ws : List (List ℕ)}
    (ok : verifyPairs t c B ps ws) : ∀ p ∈ ps, hit G f p.1 → hit G f p.2 → False := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    cases ws with
    | nil => simp [verifyPairs] at ok
    | cons w ws =>
      rw [verifyPairs,Bool.and_eq_true] at ok
      intro p hp ha hb
      rcases List.mem_cons.mp hp with rfl|hp
      · apply reject h _ ok.1
        intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact ha
        rcases List.mem_cons.mp he with rfl|he
        · exact hb
        exact h.known e he
      · exact ih ok.2 p hp ha hb

lemma group_bound (h : Missing G f t c B) {gs : List Group}
    (ok : gs.all fun g => verifyPairs t c B (pairs g.1) g.2) :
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
      · exact pairs_sound h ok.1 _ hab ha.2 hb.2
      · exact pairs_sound h ok.1 _ hab hb.2 ha.2
    have hu : actual G f ((g::gs).flatMap Prod.fst) =
        actual G f g.1 ∪ actual G f (gs.flatMap Prod.fst) := by
      simp [actual, Finset.filter_union]
    rw [hu, List.length_cons]
    exact (Finset.card_union_le _ _).trans (by have := ih ok.2; omega)

def check13 (t : Pattern) (c k : ℕ) (base absent : List ℕ) : Cert → Bool
  | .fork e y z => check13 t c k (e::base) absent y && check13 t c k base (e::absent) z
  | .leaf xs gs =>
    decide (gs.length < k) &&
    (xs.all fun p => witness t c (p.1::base) p.2) &&
    (gs.all fun g => verifyPairs t c base (pairs g.1) g.2) &&
    (pool 13).all fun e => (absent ++ xs.map Prod.fst ++ gs.flatMap Prod.fst).contains e

lemma check13_sound {k : ℕ} {base : List ℕ} (h : Missing G f t c base) {absent : List ℕ}
    (ha : ∀ a ∈ absent, ¬hit G f a) {cert : Cert} (ok : check13 t c k base absent cert) :
    (actual G f (pool 13)).card < k := by
  induction cert generalizing base absent with
  | fork e y z iy iz =>
    rw [check13, Bool.and_eq_true] at ok
    by_cases he : hit G f e
    · exact iy {h with known := by simp [Inside, he]; exact h.known} ha ok.1
    · exact iz h (by simp [he]; exact ha) ok.2
  | leaf xs gs =>
    simp only [check13, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (lt_of_le_of_lt (group_bound h ok.1.2) ok.1.1.1)
    intro e he
    simp only [actual, Finset.mem_filter, List.mem_toFinset] at he ⊢
    refine ⟨?_, he.2⟩
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 e he.1)
    rcases List.mem_append.mp hm with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · exact (ha _ hx he.2).elim
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exfalso
      apply reject h _ (List.all_eq_true.mp ok.1.1.2 p hp)
      intro a ha'
      rcases List.mem_cons.mp ha' with rfl|hm'
      · exact he.2
      · exact h.known a hm'
    · exact hx

def Covered (t : Pattern) (c : ℕ) (k : ℕ := 39) : Prop := ∃ cert, check13 t c k (base c) [] cert = true

lemma extend13 [Fintype V] (hv : Fintype.card V = 13) {c : ℕ} (hc : 0 < c)
    (C : Fin c → V) (hinj : Function.Injective C) :
    ∃ f : ℕ → V, Distinct13 f ∧ (∀ i : Fin c, f i = C i) ∧ ∀ x, ∃ i < 13, f i = x := by
  have hcl : c ≤ 13 := by
    have := Fintype.card_le_of_injective C hinj
    rwa [Fintype.card_fin, hv] at this
  have aux : ∀ n : ℕ, c ≤ n → n ≤ 13 → ∃ f : ℕ → V,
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
  obtain ⟨f,hf,he⟩ := aux 13 hcl le_rfl
  refine ⟨f,hf,he,?_⟩
  have hu : (Finset.range 13).image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_univ, hv]
    intro i hi j hj
    exact hf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  intro x
  simpa using (show x ∈ (Finset.range 13).image f by rw [hu]; simp)


theorem embed {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 13) (he : k ≤ G.edgeSet.ncard)
    (hp : (pathGraph 9).IsContained G)
    (t : Pattern) (cert : ∀ c, 9 ≤ c → c ≤ 13 → Covered t c k) : t.graph.IsContained G := by
  let lengths := (Finset.range 14).filter fun c => (chain c).graph.IsContained G
  have h9 : 9 ∈ lengths := by
    refine Finset.mem_filter.mpr ⟨by decide,IsContained.trans ?_ hp⟩
    apply embed_graphOfEdges id Function.injective_id
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact pathGraph_adj.mpr (.inl rfl)
  let c := lengths.max' ⟨9,h9⟩
  have lo : 9 ≤ c := Finset.le_max' _ _ h9
  obtain ⟨hc,⟨φ⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem lengths ⟨9,h9⟩)
  have hi : c ≤ 13 := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
  have hmax : ¬(chain (c+1)).graph.IsContained G := by
    rintro ⟨ψ⟩
    have hh : Fintype.card (Fin (c+1)) ≤ Fintype.card V := Fintype.card_le_of_injective ψ ψ.injective
    rw [Fintype.card_fin,hv] at hh
    have : c+1 ≤ c := Finset.le_max' lengths _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega : c+1 < 14),⟨ψ⟩⟩)
    omega
  obtain ⟨f,hi',heq,hs⟩ := extend13 hv (c := c) (by omega) φ φ.injective
  have known : Inside G f (base c) := by
    intro e hm
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp'
    change hit G f (code i.val (i.val+1))
    rw [hit_code (by omega) (by omega)]
    have size : (chain c).size = c := rfl
    have had : (chain c).graph.Adj ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩ :=
      ⟨by intro h; have := congrArg Fin.val h; simp at this,
       Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)⟩
    change G.Adj (f (⟨i.val,by omega⟩ : Fin c).val) (f (⟨i.val+1,by omega⟩ : Fin c).val)
    rw [heq,heq]
    exact φ.toHom.map_adj had
  have bound := edge_bound (G := G) G id Function.injective_id (fun _ _ h => h)
    (by decide : 13 ≤ 14) f hs
  by_contra hn
  obtain ⟨data,ok⟩ := cert c lo hi
  exact Nat.not_lt_of_le (he.trans bound) (check13_sound ⟨hi',known,hn,hmax⟩ (by simp) ok)

end Erdos580.Order26Cover
