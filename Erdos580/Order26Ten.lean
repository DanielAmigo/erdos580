import Erdos580.Order26Cover

open SimpleGraph Erdos580.Order28Cover Erdos580.Order26Cover
open Erdos580.Order25Structure Erdos580.KopylovGeneral
open scoped Classical
namespace Erdos580.Order26

def tenBound (n : ℕ) : ℕ :=
  if n ≤ 9 then n*(n-1)/2 else 36 + (n-9)*(n-10)/2

private lemma split10 : ∀ i j : Fin 14, i.val + j.val ≤ 13 →
    tenBound i.val + tenBound j.val ≤ tenBound (i.val+j.val) := by
  decide +kernel

/-- Through order 13, forbidding a ten-vertex path gives the same
edge bound as packing disjoint cliques of size nine and a remainder. -/
theorem no_path_ten (n : ℕ) (hn : n ≤ 13) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hv : Fintype.card V = n)
    (hno : ¬(pathGraph 10).IsContained G) : G.edgeSet.ncard ≤ tenBound n := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h : n ≤ 9
    · have hh := edgeSet_ncard_le_clique G
      rw [hv] at hh
      rw [tenBound,if_pos h]
      omega
    by_cases hc : G.Connected
    · have h2 := coneGraph_twoConnected (by omega) hc
      have hv' : Fintype.card (Option V) = n+1 := by rw [Fintype.card_option,hv]
      have hno' : ∀ len (f : Fin len → Option V), 11 ≤ len →
          ¬ Cycles.IsSimpleCycle (coneGraph G) len f := by
        intro len f hl hf
        obtain ⟨P,hi,ha⟩ := path_of_cone_cycle (c := 10) (by decide) hl hf
        have step (i j : Fin 10) (hij : i.val+1 = j.val) : G.Adj (P i) (P j) := by
          have hh := ha ⟨i.val,by omega⟩
          simpa only [hij] using hh
        apply hno
        refine ⟨⟨⟨P,?_⟩,hi⟩⟩
        intro i j he
        rcases pathGraph_adj.mp he with he|he
        · exact step i j he
        · exact (step j i he).symm
      have hle := kopylov_2connected_edges (by decide : 5 ≤ 11) (by omega) _ h2 hno'
      rw [coneGraph_edges,hv,hv'] at hle
      have hb : max (kopylovEdgeBound (n+1) 11 2)
          (kopylovEdgeBound (n+1) 11 ((11-1)/2)) ≤ tenBound n + n := by
        have : 10 ≤ n := by omega
        interval_cases n <;> decide
      omega
    obtain ⟨A,B,hd,hu,ha,hb,_,he⟩ := disconnected_split (by omega) hc
    have hs : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_univ,hv]
    have piece (S : Finset V) (hlt : S.card < n) :
        (G.induce (S : Set V)).edgeSet.ncard ≤ tenBound S.card := by
      apply ih _ hlt (by omega) _ (by simp)
      rintro ⟨φ⟩
      exact hno ⟨⟨⟨Subtype.val ∘ φ,fun h => φ.toHom.map_adj h⟩,
        Subtype.val_injective.comp φ.injective⟩⟩
    have h1 := piece A (by omega)
    have h2 := piece B (by omega)
    have h3 : tenBound A.card + tenBound B.card ≤ tenBound n := by
      rw [← hs]
      exact split10 ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by dsimp;omega)
    omega

theorem path_ten_of_43 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 13) (he : 43 ≤ G.edgeSet.ncard) : (pathGraph 10).IsContained G := by
  by_contra hn
  exact (by decide : ¬43 ≤ tenBound 13) (he.trans (no_path_ten 13 le_rfl G hv hn))

theorem embed_ten {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 13) (he : 43 ≤ G.edgeSet.ncard)
    (t : Pattern) (cert : ∀ c, 10 ≤ c → c ≤ 13 → Covered t c 43) : t.graph.IsContained G := by
  have hp := path_ten_of_43 G hv he
  let lengths := (Finset.range 14).filter fun c => (chain c).graph.IsContained G
  have h10 : 10 ∈ lengths := by
    refine Finset.mem_filter.mpr ⟨by decide,IsContained.trans ?_ hp⟩
    apply embed_graphOfEdges id Function.injective_id
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact pathGraph_adj.mpr (.inl rfl)
  let c := lengths.max' ⟨10,h10⟩
  have lo : 10 ≤ c := Finset.le_max' _ _ h10
  obtain ⟨hc,⟨φ⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem lengths ⟨10,h10⟩)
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

end Erdos580.Order26
