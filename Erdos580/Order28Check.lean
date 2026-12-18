import Erdos580.Order28Label
import Erdos580.Order28Cores

open SimpleGraph Erdos580.Order28Cover
namespace Erdos580.Order28.Label

def line : List (Fin 9 × Fin 9) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8)]

def target : Fin 9 → List (Fin 9 × Fin 9) :=
  ![line,S125.edges,S134.edges,S116.edges,S233.edges,S1124.edges,D1.edges,D2.edges,S1223.edges]

inductive Witness
  | cut (l : Fin 4 → Bool) (r : Fin 5 → Bool) (i : Fin 4)
  | leaves
  | embed (t : Fin 9) (w : List (Fin 9))

def low (r : Fin 5 → List (Fin 4)) :=
  Finset.univ.filter fun i : Fin 4 =>
    (Finset.univ.filter fun j : Fin 5 => i ∈ r j).card ≤ 1

def toL (i : Fin 4) : Fin 9 := ⟨i.val,by omega⟩
def toR (j : Fin 5) : Fin 9 := ⟨4+j.val,by omega⟩
def atLabel (w : List (Fin 9)) (i : Fin 9) := w[i.val]?.getD 0

def test (r : Fin 5 → List (Fin 4)) : Witness → Bool
  | .cut l f k => (l 0 != l k) && (List.finRange 5).all fun j =>
      (r j).all fun i => l i == f j
  | .leaves => decide (2 < (low r).card)
  | .embed t w =>
      decide (w.length = 9) && decide w.Nodup && (List.finRange 5).all fun j =>
        (r j).all fun i =>
          let u := atLabel w (toL i)
          let v := atLabel w (toR j)
          (target t).contains (u,v) || (target t).contains (v,u)

end Erdos580.Order28.Label
