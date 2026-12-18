import Erdos580.Order28Check

open SimpleGraph Erdos580.Order28Cover
open scoped Classical
namespace Erdos580.Order28.Label

variable {V : Type} [Fintype V] [DecidableEq V]
  {C : SimpleGraph V} {A B : Finset V} {r : Fin 5 → List (Fin 4)}
  {L : Fin 4 → V} {R : Fin 5 → V}

lemma edge_cases (hc : C.IsBipartiteWith (A : Set V) (B : Set V))
    (h : Realizes C A B r L R) (P : V → V → Prop)
    (sym : ∀ u v, P u v → P v u)
    (he : ∀ j i, i ∈ r j → P (L i) (R j)) :
    ∀ u v, C.Adj u v → P u v := by
  have aux (u v : V) (had : C.Adj u v) (hv : v ∈ B) : P u v := by
    obtain ⟨j,rfl⟩ := (h.right v).mp hv
    have hu := (mem_neighborFinset C (R j) u).mpr had.symm
    rw [h.row] at hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact he j i (List.mem_toFinset.mp hi)
  intro u v had
  rcases hc.mem_of_adj had with ha|hb
  · exact aux u v had ha.2
  · exact sym _ _ (aux v u had.symm hb.1)

private lemma lift_parts (hc : C.IsBipartiteWith (A : Set V) (B : Set V))
    (h : Realizes C A B r L R) {W : Type} (l : Fin 4 → W) (f : Fin 5 → W) :
    ∃ g : V → W, (∀ i, g (L i) = l i) ∧ (∀ j, g (R j) = f j) := by
  refine ⟨fun v => if v ∈ A then l (Function.invFun L v) else f (Function.invFun R v),?_,?_⟩
  · intro i
    simp [(h.left _).mpr ⟨i,rfl⟩,Function.leftInverse_invFun h.li i]
  · intro j
    have hn : R j ∉ A := fun ha => Set.disjoint_left.mp hc.disjoint ha ((h.right _).mpr ⟨j,rfl⟩)
    simp [hn,Function.leftInverse_invFun h.ri j]

lemma low_bound (hc : C.IsBipartiteWith (A : Set V) (B : Set V))
    (h : Realizes C A B r L R)
    (hl : (A.filter (fun v => C.degree v ≤ 1)).card ≤ 2) : (low r).card ≤ 2 := by
  refine le_trans (Finset.card_le_card_of_injOn L ?_ (h.li.injOn)) hl
  intro i hi
  refine Finset.mem_filter.mpr ⟨(h.left _).mpr ⟨i,rfl⟩,?_⟩
  rw [← card_neighborFinset_eq_degree]
  have hsub : C.neighborFinset (L i) ⊆
      (Finset.univ.filter (fun j : Fin 5 => i ∈ r j)).image R := by
    intro v hv
    have ha := (mem_neighborFinset C _ _).mp hv
    have hb : v ∈ B := (hc.mem_of_adj ha).resolve_right (fun k =>
      Set.disjoint_left.mp hc.disjoint ((h.left _).mpr ⟨i,rfl⟩) k.1) |>.2
    obtain ⟨j,rfl⟩ := (h.right v).mp hb
    have hm := (mem_neighborFinset C _ _).mpr ha.symm
    rw [h.row] at hm
    obtain ⟨k,hk,hki⟩ := Finset.mem_image.mp hm
    obtain rfl := h.li hki
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,List.mem_toFinset.mp hk⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.mem_filter.mp hi).2)

omit [Fintype V] [DecidableEq V] in
lemma constant_on_walk (g : V → Bool) (hc : ∀ u v, C.Adj u v → g u = g v)
    {u v : V} (p : C.Walk u v) : g u = g v := by
  induction p with
  | nil => rfl
  | cons he _ ih => exact (hc _ _ he).trans ih

theorem sound (ht : C.IsTree) (hc : C.IsBipartiteWith (A : Set V) (B : Set V))
    (hu : ∀ v, v ∈ A ∨ v ∈ B) (h : Realizes C A B r L R)
    (hl : (A.filter (fun v => C.degree v ≤ 1)).card ≤ 2)
    (w : Witness) (hw : test r w = true) :
    ∃ t, C.IsContained (graphOfEdges (target t)) := by
  cases w with
  | leaves =>
    simp only [test,decide_eq_true_eq] at hw
    exact False.elim (Nat.not_lt_of_le (low_bound hc h hl) hw)
  | cut l f k =>
    simp only [test,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.mem_finRange,
      forall_const,beq_iff_eq] at hw
    obtain ⟨g,gl,gr⟩ := lift_parts hc h l f
    have he := edge_cases hc h (fun u v => g u = g v) (fun _ _ => Eq.symm)
      (fun j i hi => by rw [gl,gr]; exact hw.2 j i hi)
    obtain ⟨p⟩ := ht.1 (L 0) (L k)
    have heq := constant_on_walk g he p
    rw [gl,gl] at heq
    exact False.elim (hw.1 heq)
  | embed t w =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
      forall_const,Bool.or_eq_true,List.contains_iff_mem] at hw
    obtain ⟨⟨hlen,hn⟩,ha⟩ := hw
    have hinj : Function.Injective (atLabel w) := by
      intro i j hij
      have step (k : Fin 9) : atLabel w k = w[k.val]'(by omega) := by
        simp [atLabel,List.getElem?_eq_getElem (show k.val < w.length by omega)]
      rw [step,step] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp hij)
    obtain ⟨g,gl,gr⟩ := lift_parts hc h toL toR
    have all (v : V) : (∃ i, L i = v) ∨ ∃ j, R j = v :=
      (hu v).imp (h.left v).mp (h.right v).mp
    have gi : Function.Injective g := by
      intro u v he
      rcases all u with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases all v with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
        simp only [gl,gr,toL,toR,Fin.mk.injEq] at he
      · exact congrArg L (Fin.ext he)
      · omega
      · omega
      · exact congrArg R (Fin.ext (by omega))
    refine ⟨t,⟨⟨⟨atLabel w ∘ g,?_⟩,hinj.comp gi⟩⟩⟩
    have he := edge_cases hc h
      (fun u v => (graphOfEdges (target t)).Adj (atLabel w (g u)) (atLabel w (g v)))
      (fun _ _ he => he.symm) (by
        intro j i hi
        rw [gl,gr]
        exact ⟨fun eq => by have hval : i.val = 4+j.val := congrArg Fin.val (hinj eq); omega,ha j i hi⟩)
    exact fun {u v} => he u v

end Erdos580.Order28.Label
