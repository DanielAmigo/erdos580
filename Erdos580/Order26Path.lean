import Erdos580.Order26Five

open SimpleGraph Erdos580.Bipartite Erdos580.Order13 Erdos580.Order28
open Erdos580.Order25Structure Erdos580.KopylovGeneral
open scoped Classical
namespace Erdos580.Order26

def pathBound (n : ℕ) : ℕ :=
  if n ≤ 8 then n*(n-1)/2 else 28 + (n-8)*(n-9)/2

private lemma split9 : ∀ i j : Fin 14, i.val + j.val ≤ 13 →
    pathBound i.val + pathBound j.val ≤ pathBound (i.val+j.val) := by
  decide +kernel

/-- Through order 13, forbidding a nine-vertex path gives the same
edge bound as packing disjoint cliques of size eight and a remainder. -/
theorem no_path_nine (n : ℕ) (hn : n ≤ 13) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hv : Fintype.card V = n)
    (hno : ¬(pathGraph 9).IsContained G) : G.edgeSet.ncard ≤ pathBound n := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h : n ≤ 8
    · have hh := edgeSet_ncard_le_clique G
      rw [hv] at hh
      rw [pathBound,if_pos h]
      omega
    by_cases hc : G.Connected
    · have h2 := coneGraph_twoConnected (by omega) hc
      have hv' : Fintype.card (Option V) = n+1 := by rw [Fintype.card_option,hv]
      have hno' : ∀ len (f : Fin len → Option V), 10 ≤ len →
          ¬ Cycles.IsSimpleCycle (coneGraph G) len f := by
        intro len f hl hf
        obtain ⟨P,hi,ha⟩ := path_of_cone_cycle (c := 9) (by decide) hl hf
        have step (i j : Fin 9) (hij : i.val+1 = j.val) : G.Adj (P i) (P j) := by
          have hh := ha ⟨i.val,by omega⟩
          simpa only [hij] using hh
        apply hno
        refine ⟨⟨⟨P,?_⟩,hi⟩⟩
        intro i j he
        rcases pathGraph_adj.mp he with he|he
        · exact step i j he
        · exact (step j i he).symm
      have hle := kopylov_2connected_edges (by decide : 5 ≤ 10) (by omega) _ h2 hno'
      rw [coneGraph_edges,hv,hv'] at hle
      have hb : max (kopylovEdgeBound (n+1) 10 2)
          (kopylovEdgeBound (n+1) 10 ((10-1)/2)) ≤ pathBound n + n := by
        have : 9 ≤ n := by omega
        interval_cases n <;> decide
      omega
    obtain ⟨A,B,hd,hu,ha,hb,_,he⟩ := disconnected_split (by omega) hc
    have hs : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_univ,hv]
    have piece (S : Finset V) (hlt : S.card < n) :
        (G.induce (S : Set V)).edgeSet.ncard ≤ pathBound S.card := by
      apply ih _ hlt (by omega) _ (by simp)
      rintro ⟨φ⟩
      exact hno ⟨⟨⟨Subtype.val ∘ φ,fun h => φ.toHom.map_adj h⟩,
        Subtype.val_injective.comp φ.injective⟩⟩
    have h1 := piece A (by omega)
    have h2 := piece B (by omega)
    have h3 : pathBound A.card + pathBound B.card ≤ pathBound n := by
      rw [← hs]
      exact split9 ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by dsimp;omega)
    omega

theorem path_nine_of_39 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hv : Fintype.card V = 13) (he : 39 ≤ G.edgeSet.ncard) : (pathGraph 9).IsContained G := by
  by_contra hn
  exact (by decide : ¬39 ≤ pathBound 13) (he.trans (no_path_nine 13 le_rfl G hv hn))

/-- If three original leaves have the same color, every proper coloring
has a color containing at least three leaves. -/
private lemma transfer (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (s t : Fin 13 → Bool) (hs : ∀ u v, T.Adj u v → s u ≠ s v)
    (ht : ∀ u v, T.Adj u v → t u ≠ t v)
    (hr : 3 ≤ ((internal T)ᶜ.filter (fun v => t v = false)).card) :
    ∃ b, 3 ≤ ((internal T)ᶜ.filter (fun v => s v = b)).card := by
  let f (v : Fin 13) := s v == t v
  have he (u v) (huv : T.Adj u v) : f u = f v := by
    have h1 := hs u v huv
    have h2 := ht u v huv
    exact (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a == c) = (b == d)) _ _ _ _ h1 h2
  refine ⟨!(f 0),hr.trans (Finset.card_le_card ?_)⟩
  intro v hv
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
  obtain ⟨p⟩ := hT.1 0 v
  refine Finset.mem_filter.mpr ⟨h,?_⟩
  rw [Label.constant_on_walk f he p]
  simp [f,h']

theorem erdos_580_fc_path_three {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hp : (core T).IsContained (pathGraph 9))
    (t : Fin 13 → Bool) (ht : ∀ u v, T.Adj u v → t u ≠ t v)
    (hr : 3 ≤ ((internal T)ᶜ.filter (fun v => t v = false)).card) :
    T.IsContained G := by
  by_cases h28 : 28 ≤ n
  · exact Order28.erdos_580_fc_tree_le_13 G hG h28 (by decide) T hT
  have hk : n/2 = 13 := by omega
  by_contra hf
  have hh := residual_of_missing G hG hn T hT hf
  rw [hk] at hh
  obtain ⟨s,H,U,hs,hU,_,_,_,hc,h⟩ := hh
  have he : 39 ≤ (H.induce (U : Set _)).edgeSet.ncard := by
    obtain ⟨b,hb⟩ := transfer T hT s t hs ht hr
    have hcol := Quadratic.color_partition (internal T)ᶜ s
    unfold Residual at h
    cases b <;> omega
  exact hc (hp.trans (path_nine_of_39 _ (by simp [hU]) he))

end Erdos580.Order26
