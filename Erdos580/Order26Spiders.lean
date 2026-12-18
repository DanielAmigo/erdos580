import Erdos580.Order25
open SimpleGraph Erdos580.Order25Spiders Erdos580.Order25Trees
open scoped Classical
namespace Erdos580.Quadratic

/-- A 13-vertex high-degree set with 39 to 45 internal edges contains
a 12-vertex subset with at least 32 edges. -/
private lemma dense_twelve {k : ℕ} (H : SimpleGraph (Fin (2*k))) (L : Finset (Fin (2*k)))
    (hL : L.card = 13)
    (lo : 78 ≤ 2*(H.induce (L : Set _)).edgeSet.ncard)
    (hi : 2*(H.induce (L : Set _)).edgeSet.ncard ≤ 91) :
    ∃ S ⊆ L, S.card = 12 ∧ 32 ≤ (H.induce (S : Set _)).edgeSet.ncard := by
  have he : Kopylov.inducedDoubleEdges H L = 2*(H.induce (L : Set _)).edgeSet.ncard :=
    Bipartite.sum_internal_deg_eq_twice_edges H L
  have hv : ∃ v ∈ L, (H.neighborFinset v ∩ L).card ≤ 7 := by
    by_contra! h
    have hh : ∑ _v ∈ L, 8 ≤ Kopylov.inducedDoubleEdges H L :=
      Finset.sum_le_sum (fun v hv => h v hv)
    rw [Finset.sum_const, smul_eq_mul,hL] at hh
    omega
  obtain ⟨v,hv,hd⟩ := hv
  refine ⟨L.erase v,Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem hv,hL],?_⟩
  have hs : Kopylov.inducedDoubleEdges H (L.erase v) =
      2*(H.induce ((L.erase v : Finset _) : Set _)).edgeSet.ncard :=
    Bipartite.sum_internal_deg_eq_twice_edges H _
  rw [Kopylov.inducedDoubleEdges_erase H L hv, hs] at he
  omega

/-- For a short arm of length 3, a cycle of length 8 to 11 leaves at
most 65 crossing edges. Normalization requires at least 78. -/
lemma spider_thirteen {k m a b d : ℕ} (hk : k = 13)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hsum11 : a+b+d = 11)
    (hmk : m ≤ k) (H : SimpleGraph (Fin (2*k))) (L : Finset (Fin (2*k)))
    (hL : L.card = k) (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ H.Adj x y)
    (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = k)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (D : Spiders.SpiderDecomp T a b d)
    (lo : 78 ≤ 2*(H.induce (L : Set _)).edgeSet.ncard)
    (hi : 2*(H.induce (L : Set _)).edgeSet.ncard ≤ 91) :
    T.IsContained H := by
  subst k
  obtain ⟨S,hSL,hS,he⟩ := dense_twelve H L hL lo hi
  have hd : ∀ v ∈ S, (H.neighborFinset v).card = 13 := fun v hv => hdeg v (hSL hv)
  have hc : Fintype.card (S : Set (Fin (2*13))) = 12 := by simp [hS]
  by_cases hex : ∃ c ≥ 8, ∃ f : Fin c → (S : Set (Fin (2*13))),
      Cycles.IsSimpleCycle (H.induce (S : Set _)) c f
  · have hproper : ∃ c, 8 ≤ c ∧ c ≤ 11 ∧ ∃ f : Fin c → (S : Set (Fin (2*13))),
        Cycles.IsSimpleCycle (H.induce (S : Set _)) c f := by
      obtain ⟨c,hl,C,hC⟩ := hex
      by_cases h : c ≤ 11
      · exact ⟨c,hl,h,C,hC⟩
      have hle := Fintype.card_le_of_injective C hC.2.1
      rw [Fintype.card_fin,hc] at hle
      have h12 : c = 12 := by omega
      subst c
      obtain ⟨i,j,hij,h3,h5⟩ := chord_3_to_5_of_C12 hc C hC (by omega)
      obtain ⟨C',hC'⟩ := cycle_of_chord_arc C hC i j hij (by omega) (by omega)
      exact ⟨12 - (j.1 + 12 - i.1) % 12 + 1,by omega,by omega,C',hC'⟩
    obtain ⟨c,hl,hu,C,hC⟩ := hproper
    have hcyc : Cycles.IsSimpleCycle H c (Subtype.val ∘ C) :=
      Cycles.isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC
    have hin : ∀ i, (Subtype.val ∘ C) i ∈ L := fun i => hSL (C i).2
    by_cases h2 : a = 2
    · subst a
      exact Spiders.spider_two_of_proper_cycle (by omega) (by omega) hmk (by omega) (by omega)
        H L hL hind hdeg T hT D _ hcyc hin
    have h3 : a = 3 := by omega
    subst a
    by_contra hn
    have hcut := Spiders.spider_three_of_cycle (by omega) (by omega) hmk (by omega) (by omega)
      H L hL hdeg T hT D hn _ hcyc hin
    have hh := Bipartite.normalized_handshake H L hL hdeg
    have : max (c/2) (13-c) ≤ 5 := by omega
    omega
  rcases twelve_vertex_no_C8_refined hc _ he hex with
    ⟨v,A,B,P,C,hvA,hvB,hdisj,_,hB,hp,hp0,hpm,hpa,hC,hC0,hcm,_,hb,_⟩ |
    ⟨w,K5,K7,hw5,hw7,hinter,h5,h7,hk5,hk7⟩
  · exact embed_m12_spider_of_P6_C7 ha2 hab hbd hsum11 hmk (by decide)
      H S hd T hT D v A B P C hvA hvB hdisj hB hp hp0 hpm hpa hC hC0 hcm hb
  · exact embed_m12_spider_of_K5_K7 ha2 hab hbd hsum11 hmk (by decide)
      H S hd T hT D w K5 K7 hw5 hw7 hinter h5 h7 hk5 hk7

end Erdos580.Quadratic

