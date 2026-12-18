import Erdos580.Order28Partition

open SimpleGraph
namespace Erdos580.Order28.Label

def pair (a : Fin 6) : List (Fin 4) :=
  ![[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]] a

def rows (a b : Fin 6) (x y : Fin 4) : Fin 5 → List (Fin 4) :=
  ![[0,1],pair a,pair b,[x],[y]]

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
structure Realizes (C : SimpleGraph V) (A B : Finset V) (r : Fin 5 → List (Fin 4))
    (L : Fin 4 → V) (R : Fin 5 → V) : Prop where
  left : ∀ v, v ∈ A ↔ ∃ i, L i = v
  right : ∀ v, v ∈ B ↔ ∃ j, R j = v
  li : Function.Injective L
  ri : Function.Injective R
  row : ∀ j, C.neighborFinset (R j) = (r j).toFinset.image L

omit [Fintype V] in
private lemma covers {n : ℕ} (f : Fin n → V) (S : Finset V)
    (h : Finset.univ.image f = S) (hc : S.card = n) :
    (∀ v, v ∈ S ↔ ∃ i, f i = v) ∧ Function.Injective f := by
  refine ⟨by simp [← h], ?_⟩
  have hi := Finset.card_image_iff.mp (show (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card by
    rw [h,hc,Finset.card_univ,Fintype.card_fin])
  exact fun _ _ he => hi (Finset.mem_univ _) (Finset.mem_univ _) he

private lemma pair_full (i j : Fin 4) (h : i ≠ j) :
    ∃ a : Fin 6, (pair a).toFinset = {i,j} := by
  revert i j
  decide +kernel

open scoped Classical
set_option maxHeartbeats 1600000 in
theorem label (C : SimpleGraph V) (A B : Finset V)
    (hc : C.IsBipartiteWith (A : Set V) (B : Set V))
    (ha : A.card = 4) (hb : B.card = 5)
    (hl : (B.filter (fun v => C.degree v ≤ 1)).card = 2)
    (hd : ∀ v ∈ B, C.degree v = 1 ∨ C.degree v = 2) :
    ∃ a b x y L R, Realizes C A B (rows a b x y) L R := by
  let D := B.filter (fun v => C.degree v ≤ 1)
  have he : (B \ D).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),hb,hl]
  obtain ⟨u,v,_,huv⟩ := Finset.card_eq_two.mp hl
  change D = _ at huv
  obtain ⟨p,q,t,_,_,_,hpqt⟩ := Finset.card_eq_three.mp he
  have memD : u ∈ D ∧ v ∈ D := by simp [huv]
  have memE : p ∈ B \ D ∧ q ∈ B \ D ∧ t ∈ B \ D := by simp [hpqt]
  have two (w : V) (hw : w ∈ B \ D) :
      ∃ i j, i ≠ j ∧ C.neighborFinset w = {i,j} := by
    apply Finset.card_eq_two.mp
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hw
    rw [card_neighborFinset_eq_degree]
    exact (hd w h).resolve_left (fun h1 => h' (Finset.mem_filter.mpr ⟨h,h1.le⟩))
  have sub (w : V) (hw : w ∈ B) : C.neighborFinset w ⊆ A := by
    intro z hz
    rcases hc.mem_of_adj ((mem_neighborFinset C w z).mp hz) with h|h
    · exact False.elim (Set.disjoint_left.mp hc.disjoint h.1 hw)
    · exact h.2
  obtain ⟨i,j,hij,hij'⟩ := two p memE.1
  have hs : ({i,j} : Finset V) ⊆ A := hij' ▸ sub p (Finset.mem_sdiff.mp memE.1).1
  obtain ⟨k,l,_,hkl⟩ := Finset.card_eq_two.mp
    (show (A \ {i,j}).card = 2 by rw [Finset.card_sdiff_of_subset hs,ha]; simp [hij])
  let L : Fin 4 → V := ![i,j,k,l]
  let R : Fin 5 → V := ![p,q,t,u,v]
  have hL : Finset.univ.image L = A := by
    have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
    rw [hu]
    have eq := Finset.union_sdiff_of_subset hs
    rw [hkl] at eq
    refine Eq.trans ?_ eq
    ext z
    simp [L, or_left_comm]
  have hR : Finset.univ.image R = B := by
    have hu : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
    rw [hu]
    have eq := Finset.sdiff_union_of_subset (show D ⊆ B from Finset.filter_subset _ _)
    rw [hpqt,huv] at eq
    refine Eq.trans ?_ eq
    ext z
    simp [R, or_left_comm, or_comm]
  obtain ⟨left,li⟩ := covers L A hL ha
  obtain ⟨right,ri⟩ := covers R B hR hb
  have enc (w : V) (hw : w ∈ B \ D) : ∃ a, C.neighborFinset w = (pair a).toFinset.image L := by
    obtain ⟨z,z',hne,hz⟩ := two w hw
    have hh := sub w (Finset.mem_sdiff.mp hw).1
    rw [hz] at hh
    obtain ⟨m,rfl⟩ := (left z).mp (hh (by simp))
    obtain ⟨n,rfl⟩ := (left z').mp (hh (by simp))
    obtain ⟨a,ha'⟩ := pair_full m n (fun he => hne (congrArg L he))
    exact ⟨a,by simp [ha',hz]⟩
  have one (w : V) (hw : w ∈ D) : ∃ a, C.neighborFinset w = {L a} := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (C.neighborFinset w).card = 1 by
      rw [card_neighborFinset_eq_degree]; have := hd w h; omega)
    obtain ⟨m,rfl⟩ := (left z).mp (sub w h (by simp [hz]))
    exact ⟨m,hz⟩
  obtain ⟨a,ha'⟩ := enc q memE.2.1
  obtain ⟨b,hb'⟩ := enc t memE.2.2
  obtain ⟨x,hx⟩ := one u memD.1
  obtain ⟨y,hy⟩ := one v memD.2
  refine ⟨a,b,x,y,L,R,left,right,li,ri,?_⟩
  intro z
  fin_cases z
  · simpa [rows,R,L] using! hij'
  · exact ha'
  · exact hb'
  · simpa [rows,R] using! hx
  · simpa [rows,R] using! hy

end Erdos580.Order28.Label
