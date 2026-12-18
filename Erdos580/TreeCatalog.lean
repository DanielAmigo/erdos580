import Erdos580.Order28Cover

/-! A certificate for leaf insertion records a new representative, an
embedding of the old one and an unused neighbor of the attachment point. -/
open SimpleGraph Erdos580.Order28Cover Erdos580.Bipartite
namespace Erdos580.TreeCatalog

def containsEdge (q : Pattern) (i j : ℕ) : Bool :=
  q.edges.any fun e => (e.1.val == i && e.2.val == j) || (e.1.val == j && e.2.val == i)

def valid (p q : Pattern) (i : Fin p.size) (w : List ℕ) : Bool :=
  decide (w.length = p.size+1) && decide w.Nodup && w.all (· < q.size) &&
  (p.edges.all fun e => containsEdge q (atV w e.1) (atV w e.2)) &&
  containsEdge q (atV w i) (atV w p.size)

def Extends (p q : Pattern) (i : Fin p.size) : Prop :=
  ∃ (g : Fin p.size → Fin q.size) (z : Fin q.size),
    Function.Injective g ∧ (∀ j, g j ≠ z) ∧
    (∀ u v, p.graph.Adj u v → q.graph.Adj (g u) (g v)) ∧ q.graph.Adj (g i) z

private lemma edge_sound {q : Pattern} {i j : Fin q.size} (hne : i ≠ j)
    (h : containsEdge q i.val j.val) : q.graph.Adj i j := by
  simp only [containsEdge,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,hm,h⟩ := h
  refine ⟨hne,?_⟩
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl (show (i,j) ∈ q.edges by rw [← Fin.ext h1,← Fin.ext h2]; exact hm)
  · exact Or.inr (show (j,i) ∈ q.edges by rw [← Fin.ext h1,← Fin.ext h2]; exact hm)

lemma valid_sound {p q : Pattern} {i : Fin p.size} {w : List ℕ}
    (h : valid p q i w) : Extends p q i := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hn⟩,hb⟩,he⟩,hi⟩ := h
  have lab (j : ℕ) (hj : j ≤ p.size) : atV w j = w[j]'(by omega) := by
    simp [atV,List.getElem?_eq_getElem (show j < w.length by omega)]
  have lt (j : ℕ) (hj : j ≤ p.size) : atV w j < q.size := by
    rw [lab j hj]; exact hb _ (List.getElem_mem _)
  have inj (j k : ℕ) (hj : j ≤ p.size) (hk : k ≤ p.size) (eq : atV w j = atV w k) : j = k := by
    rw [lab j hj,lab k hk] at eq
    exact (List.Nodup.getElem_inj_iff hn).mp eq
  let g (j : Fin p.size) : Fin q.size := ⟨atV w j,lt j j.isLt.le⟩
  let z : Fin q.size := ⟨atV w p.size,lt _ le_rfl⟩
  have hg : Function.Injective g := fun j k eq =>
    Fin.ext (inj j k j.isLt.le k.isLt.le (congrArg Fin.val eq))
  have hz (j : Fin p.size) : g j ≠ z := fun eq =>
    Nat.ne_of_lt j.isLt (inj j _ j.isLt.le le_rfl (congrArg Fin.val eq))
  refine ⟨g,z,hg,hz,?_,edge_sound (hz i) hi⟩
  intro u v huv
  obtain ⟨hne,ha⟩ := huv
  rcases ha with ha|ha
  · exact edge_sound (hg.ne hne) (he (u,v) ha)
  · exact (edge_sound (hg.ne hne.symm) (he (v,u) ha)).symm

abbrev Row := List (ℕ × List ℕ)

def testRow (p : Pattern) (next : List Pattern) (row : Row) : Bool :=
  (List.finRange p.size).all fun i =>
    match row[i.val]? with
    | none => false
    | some (j,w) =>
      match next[j]? with
      | none => false
      | some q => valid p q i w

def check (next : List Pattern) : List Pattern → List Row → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, r::rs => testRow p next r && check next ps rs

theorem transitions {xs ys : List Pattern} {data : List Row} (h : check ys xs data) :
    ∀ p ∈ xs, ∀ i : Fin p.size, ∃ q ∈ ys, Extends p q i := by
  induction xs generalizing data with
  | nil => simp
  | cons p ps ih =>
    cases data with
    | nil => simp [check] at h
    | cons r rs =>
      rw [check,Bool.and_eq_true] at h
      intro t ht i
      rcases List.mem_cons.mp ht with rfl|ht
      · have ho := List.all_eq_true.mp h.1 i (List.mem_finRange i)
        split at ho
        · contradiction
        · split at ho
          · contradiction
          · exact ⟨_,List.mem_of_getElem? (by assumption),valid_sound ho⟩
      · exact ih h.2 t ht i

def Complete (n : ℕ) (xs : List Pattern) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (C : SimpleGraph V), C.IsTree →
    Fintype.card V = n → ∃ p ∈ xs, C.IsContained p.graph

theorem start : Complete 1 [⟨1,[]⟩] := by
  intro V _ _ C _ hv
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hv.le
  refine ⟨⟨1,[]⟩,by simp,⟨⟨⟨fun _ => (0 : Fin 1),?_⟩,?_⟩⟩⟩
  · exact fun {u v} h => False.elim (h.ne (Subsingleton.elim u v))
  · exact fun _ _ _ => Subsingleton.elim _ _

open scoped Classical in
theorem grow {n : ℕ} (hn : 1 ≤ n) {xs ys : List Pattern} (prev : Complete n xs)
    (step : ∀ p ∈ xs, ∀ i : Fin p.size, ∃ q ∈ ys, Extends p q i) : Complete (n+1) ys := by
  intro V _ _ C hC hv
  obtain ⟨x,y,hx,hxy,hy⟩ := exists_tree_leaf C hC (by omega)
  let S := ({x} : Finset V)ᶜ
  have hs : S.card = n := by
    have := Finset.card_compl_add_card ({x} : Finset V)
    rw [Finset.card_singleton,hv] at this
    unfold S
    omega
  have ht : (C.induce (S : Set V)).IsTree := by
    apply induce_compl_indep_leaves_isTree C hC {x}
    · simpa using hx
    · simp
    · exact Finset.card_pos.mp (by change 0 < S.card; omega)
  obtain ⟨p,hp,⟨φ⟩⟩ := prev _ ht (by simp [hs])
  have hyS : y ∈ S := by simp [S,hxy.ne.symm]
  obtain ⟨q,hq,g,z,gi,gz,ge,ga⟩ := step p hp (φ ⟨y,hyS⟩)
  let f (v : V) := if h : v ∈ S then g (φ ⟨v,h⟩) else z
  have out (v : V) (h : v ∉ S) : v = x := by simpa [S] using h
  have atx (v : V) (h : C.Adj x v) : q.graph.Adj (f x) (f v) := by
    rw [hy v h]
    have hnx : x ∉ S := by simp [S]
    simp only [f,dif_neg hnx,dif_pos hyS]
    exact ga.symm
  refine ⟨q,hq,⟨⟨⟨f,?_⟩,?_⟩⟩⟩
  · intro u v huv
    by_cases hu : u ∈ S
    · by_cases hw : v ∈ S
      · simp only [f,dif_pos hu,dif_pos hw]
        exact ge _ _ (φ.toHom.map_adj (show (C.induce (S : Set V)).Adj ⟨u,hu⟩ ⟨v,hw⟩ from huv))
      · rw [out v hw] at huv ⊢
        exact (atx _ huv.symm).symm
    · rw [out u hu] at huv ⊢
      exact atx _ huv
  · intro u v he
    change f u = f v at he
    unfold f at he
    split at he <;> split at he
    · exact congrArg Subtype.val (φ.injective (gi he))
    · exact False.elim (gz _ he)
    · exact False.elim (gz _ he.symm)
    · exact (out u (by assumption)).trans (out v (by assumption)).symm

def ends (p : Pattern) : Finset (Fin p.size) :=
  Finset.univ.filter fun i =>
    (Finset.univ.filter fun j : Fin p.size => containsEdge p i.val j.val).card ≤ 1

open scoped Classical in
lemma degree_le {V : Type} [Fintype V] {C : SimpleGraph V} {p : Pattern}
    (φ : C.Copy p.graph) {v : V} (hv : φ v ∈ ends p) : C.degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card_of_injOn φ ?_ φ.injective.injOn)
    (Finset.mem_filter.mp hv).2
  intro u hu
  have he := φ.toHom.map_adj ((mem_neighborFinset C v u).mp hu)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [containsEdge,List.any_eq_true]
  rcases he.2 with he | he
  · exact ⟨_,he,by simp⟩
  · exact ⟨_,he,by simp⟩

end Erdos580.TreeCatalog
