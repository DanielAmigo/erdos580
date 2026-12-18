import Erdos580.Order28Three
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph Erdos580.Bipartite
open scoped Classical
namespace Erdos580.Order28

private lemma from_steps {V : Type} (G : SimpleGraph V) (p : Fin 9 → V)
    (hi : Function.Injective p)
    (ha : ∀ i j : Fin 9, i.val + 1 = j.val → G.Adj (p i) (p j)) :
    (pathGraph 9).IsContained G := by
  refine ⟨⟨⟨p,?_⟩,hi⟩⟩
  intro i j h
  rcases pathGraph_adj.mp h with h | h
  · exact ha i j h
  · exact (ha j i h).symm

lemma exit_eight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 14) (he : 45 ≤ G.edgeSet.ncard)
    (C : Fin 8 → V) (hC : Cycles.IsSimpleCycle G 8 C) :
    ∃ i y, y ∉ Finset.univ.image C ∧ G.Adj y (C i) := by
  let I := Finset.univ.image C
  have hi : I.card = 8 := by simp [I,Finset.card_image_of_injective _ hC.2.1]
  have ho : Iᶜ.card = 6 := by
    have hh := Finset.card_compl_add_card I
    rw [hv] at hh
    omega
  have hex : ∃ i y, y ∉ I ∧ G.Adj y (C i) := by
    by_contra! hn
    have h1 : cutEdges G I Finset.univ = Kopylov.inducedDoubleEdges G I := by
      apply Finset.sum_congr rfl
      intro v hv'
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
      have hsub : G.neighborFinset (C i) ⊆ I := by
        intro y hy
        by_contra hny
        exact hn i y hny ((mem_neighborFinset G _ _).mp hy).symm
      rw [Finset.inter_univ,Finset.inter_eq_left.mpr hsub]
    have h2 : cutEdges G Iᶜ Finset.univ = Kopylov.inducedDoubleEdges G Iᶜ := by
      apply Finset.sum_congr rfl
      intro y hy
      have hsub : G.neighborFinset y ⊆ Iᶜ := by
        intro v hv'
        apply Finset.mem_compl.mpr
        intro hvi
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvi
        exact hn i y (Finset.mem_compl.mp hy) ((mem_neighborFinset G _ _).mp hv')
      rw [Finset.inter_univ,Finset.inter_eq_left.mpr hsub]
    have hs : cutEdges G I Finset.univ + cutEdges G Iᶜ Finset.univ =
        Kopylov.inducedDoubleEdges G Finset.univ := Finset.sum_add_sum_compl I _
    rw [h1,h2,Kopylov.inducedDoubleEdges_univ] at hs
    have ha := Kopylov.inducedDoubleEdges_le_clique G I
    have hb := Kopylov.inducedDoubleEdges_le_clique G Iᶜ
    rw [hi] at ha
    rw [ho] at hb
    omega
  exact hex

/-- An 8-cycle without an exit would give at most 28 + 15 edges. -/
theorem path_nine {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 14) (he : 45 ≤ G.edgeSet.ncard) :
    (pathGraph 9).IsContained G := by
  obtain ⟨c,hc,C,hC⟩ := cycle_eight G hv he
  by_cases h : 9 ≤ c
  · apply from_steps G (fun i => C ⟨i.val,by omega⟩)
    · intro i j hij
      exact Fin.ext (congrArg (fun x : Fin c => x.val) (hC.2.1 hij))
    intro i j hij
    have hh := hC.2.2 ⟨i.val,by omega⟩
    simp only [hij,Nat.mod_eq_of_lt (show j.val < c by omega)] at hh
    exact hh
  have hc8 : c = 8 := by omega
  subst c
  let I := Finset.univ.image C
  have hex := exit_eight G hv he C hC
  obtain ⟨i,y,hy,hadj⟩ := hex
  let rot : Fin 9 → Fin 8 := fun j => ⟨(i.val+(j.val-1))%8,by omega⟩
  let p : Fin 9 → V := fun j => if j.val = 0 then y else C (rot j)
  have hn : ∀ j, y ≠ C j := fun j hj => hy (hj.symm ▸ Finset.mem_image_of_mem C (Finset.mem_univ j))
  apply from_steps G p
  · intro j l
    unfold p
    split_ifs with hj hl hl
    · intro; exact Fin.ext (by omega)
    · exact fun heq => (hn _ heq).elim
    · exact fun heq => (hn _ heq.symm).elim
    · intro heq
      have := congrArg Fin.val (hC.2.1 heq)
      dsimp [rot] at this
      exact Fin.ext (by omega)
  intro j l hjl
  unfold p
  rw [if_neg (show l.val ≠ 0 by omega)]
  by_cases hj : j.val = 0
  · have hl : rot l = i := by apply Fin.ext; dsimp [rot]; omega
    rw [if_pos hj,hl]
    exact hadj
  have hh := hC.2.2 (rot j)
  have heq : (⟨((rot j).val+1)%8,by omega⟩ : Fin 8) = rot l := by
    apply Fin.ext; dsimp [rot]; omega
  rw [if_neg hj,← heq]
  exact hh

/-- Every caterpillar of order 13 with a nine-vertex internal path. -/
theorem erdos_580_fc_path_core {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hp : (T.induce (Order13.internal T : Set _)).IsContained (pathGraph 9)) :
    T.IsContained G := by
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨_,H,L,_,hL,_,_,_,hnK,hr⟩ := hh
  have he : 45 ≤ (H.induce (L : Set _)).edgeSet.ncard := by
    rcases hr with ⟨hk,_⟩ | ⟨_,hr⟩ | ⟨hk,_⟩
    · omega
    · rcases hr with h | h | h <;> omega
    · omega
  exact hnK (hp.trans (path_nine _ (by simp [hL]) he))

end Erdos580.Order28
