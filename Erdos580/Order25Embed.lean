import Erdos580.Order25Bridge
import Erdos580.Order25Data

/-!
For a core on eight vertices we use a longest cycle of length 8 through 12,
or the two-block decomposition from Order25Trees. In the path and cycle
case the six-vertex block contributes at most 15 edges. We therefore only
need to count edges of the seven-vertex block. The certificates use indices
0 through 6 on its cycle and 7 through 11 on the path away from the cut.
-/

open SimpleGraph Erdos580.Order25Class Erdos580.Order25Cover Erdos580.Order25Trees
open scoped Classical
namespace Erdos580.Order25Embed

private lemma cycle_certificate (t : Order8Tag) (ht : t ≠ .T13)
    (c : ℕ) (lo : 8 ≤ c) (hi : c ≤ 12) :
    ∃ cert, check t c 12 t.minEdges (ring c) [] cert := by
  rcases (by omega : c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12) with rfl|rfl|rfl|rfl|rfl
  · cases t with
    | S115 => exact cover_S115_8
    | S124 => exact cover_S124_8
    | S133 => exact cover_S133_8
    | S223 => exact cover_S223_8
    | S1114 => exact cover_S1114_8
    | S1123 => exact cover_S1123_8
    | S1222 => exact cover_S1222_8
    | D12 => exact cover_D12_8
    | D23 => exact cover_D23_8
    | D13 => exact cover_D13_8
    | D14 => exact cover_D14_8
    | T13 => contradiction
  · cases t with
    | S115 => exact cover_S115_9
    | S124 => exact cover_S124_9
    | S133 => exact cover_S133_9
    | S223 => exact cover_S223_9
    | S1114 => exact cover_S1114_9
    | S1123 => exact cover_S1123_9
    | S1222 => exact cover_S1222_9
    | D12 => exact cover_D12_9
    | D23 => exact cover_D23_9
    | D13 => exact cover_D13_9
    | D14 => exact cover_D14_9
    | T13 => contradiction
  · cases t with
    | S115 => exact cover_S115_10
    | S124 => exact cover_S124_10
    | S133 => exact cover_S133_10
    | S223 => exact cover_S223_10
    | S1114 => exact cover_S1114_10
    | S1123 => exact cover_S1123_10
    | S1222 => exact cover_S1222_10
    | D12 => exact cover_D12_10
    | D23 => exact cover_D23_10
    | D13 => exact cover_D13_10
    | D14 => exact cover_D14_10
    | T13 => contradiction
  · cases t with
    | S115 => exact cover_S115_11
    | S124 => exact cover_S124_11
    | S133 => exact cover_S133_11
    | S223 => exact cover_S223_11
    | S1114 => exact cover_S1114_11
    | S1123 => exact cover_S1123_11
    | S1222 => exact cover_S1222_11
    | D12 => exact cover_D12_11
    | D23 => exact cover_D23_11
    | D13 => exact cover_D13_11
    | D14 => exact cover_D14_11
    | T13 => contradiction
  · cases t with
    | S115 => exact cover_S115_12
    | S124 => exact cover_S124_12
    | S133 => exact cover_S133_12
    | S223 => exact cover_S223_12
    | S1114 => exact cover_S1114_12
    | S1123 => exact cover_S1123_12
    | S1222 => exact cover_S1222_12
    | D12 => exact cover_D12_12
    | D23 => exact cover_D23_12
    | D13 => exact cover_D13_12
    | D14 => exact cover_D14_12
    | T13 => contradiction

private lemma block_certificate (t : Order8Tag) (ht : t ≠ .T13) :
    ∃ cert, check t 0 7 (t.minEdges - 15) (ring 7 ++ [7,92,105,118,131]) [] cert := by
  cases t with
  | S115 => exact cover_S115_7
  | S124 => exact cover_S124_7
  | S133 => exact cover_S133_7
  | S223 => exact cover_S223_7
  | S1114 => exact cover_S1114_7
  | S1123 => exact cover_S1123_7
  | S1222 => exact cover_S1222_7
  | D12 => exact cover_D12_7
  | D23 => exact cover_D23_7
  | D13 => exact cover_D13_7
  | D14 => exact cover_D14_7
  | T13 => contradiction

private lemma block_embed {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : Order8Tag) (ht : t ≠ .T13)
    (v : V) (A B : Finset V) (P : Fin 6 → V) (C : Fin 7 → V)
    (hvB : v ∉ B) (hd : Disjoint A B) (hB : B.card = 6)
    (hp : Function.Injective P) (hp0 : P 0 = v)
    (hm : ∀ i, P i ∈ insert v A)
    (ha : ∀ i : Fin 5, G.Adj (P ⟨i.val, by omega⟩) (P ⟨i.val+1, by omega⟩))
    (hc : Cycles.IsSimpleCycle G 7 C) (hc0 : C 0 = v) (hcm : ∀ i, C i ∈ insert v B)
    (he : t.minEdges - 15 ≤ (G.induce (insert v B : Set V)).edgeSet.ncard) :
    t.graph.IsContained G := by
  let f : ℕ → V := fun i => if h : i < 7 then C ⟨i,h⟩ else P ⟨(i-6)%6, by omega⟩
  have hfc (i : Fin 7) : f i = C i := by simp [f]
  have hfp (i : ℕ) (hi : 7 ≤ i) (hi' : i < 12) :
      f i = P ⟨i-6,by omega⟩ := by simp [f, Nat.not_lt.mpr hi, Nat.mod_eq_of_lt (show i-6 < 6 by omega)]
  have hout (i : ℕ) (hi : 7 ≤ i) (hi' : i < 12) : f i ∉ insert v B := by
    rw [hfp i hi hi']
    have hv : P ⟨i-6,by omega⟩ ≠ v := fun h => by
      have hh := congrArg Fin.val (hp (h.trans hp0.symm))
      change i - 6 = 0 at hh
      omega
    intro hx
    exact Finset.disjoint_left.mp hd ((Finset.mem_insert.mp (hm _)).resolve_left hv)
      ((Finset.mem_insert.mp hx).resolve_left hv)
  have hin (i : ℕ) (hi : i < 7) : f i ∈ insert v B := by
    rw [hfc ⟨i,hi⟩]; exact hcm _
  have hf : Distinct f := by
    intro i j hi hj hij
    by_cases a : i < 7 <;> by_cases b : j < 7
    · rw [hfc ⟨i,a⟩, hfc ⟨j,b⟩] at hij
      exact congrArg Fin.val (hc.2.1 hij)
    · exact (hout j (by omega) hj (hij ▸ hin i a)).elim
    · exact (hout i (by omega) hi (hij ▸ hin j b)).elim
    · rw [hfp i (by omega) hi, hfp j (by omega) hj] at hij
      have hh := congrArg Fin.val (hp hij)
      change i-6 = j-6 at hh
      omega
  have hcover : ∀ x : (insert v B : Set V), ∃ i < 7, f i = x.val := by
    have hu : Finset.univ.image C = insert v B := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hcm i
      · rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_fin, Finset.card_insert_of_notMem hvB,hB]
    intro x
    have hx : x.val ∈ insert v B := Finset.mem_insert.mpr (Set.mem_insert_iff.mp x.property)
    rw [← hu] at hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,i.isLt,(hfc i).trans hi⟩
  have hbound := edge_bound (G := G) (G.induce (insert v B : Set V)) Subtype.val
    Subtype.val_injective (fun _ _ h => h) (by decide : 7 ≤ 12) f hcover
  have inside : Inside G f (ring 7 ++ [7,92,105,118,131]) := by
    intro e he'
    rcases List.mem_append.mp he' with h|h
    · exact ring_inside hc (by decide) hfc e h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · change G.Adj (C 0) (P 1)
      rw [hc0, ← hp0]; exact ha 0
    · exact ha 1
    · exact ha 2
    · exact ha 3
    · exact ha 4
  by_contra hn
  obtain ⟨cert,ok⟩ := block_certificate t ht
  have hmax : Maximal G f 0 := by intro a b h; simp [blocked] at h
  exact (Nat.not_lt.mpr (he.trans hbound)) (check_sound ⟨hf,hmax,inside,hn⟩ (by simp) ok)

theorem embed_order8_tag {V : Type} [Fintype V] [DecidableEq V]
    (hV12 : Fintype.card V = 12) (G : SimpleGraph V)
    (tag : Order8Tag) (htree : tag.graph.IsTree)
    (he : tag.minEdges ≤ G.edgeSet.ncard) :
    tag.graph.IsContained G := by
  by_cases ht : tag = .T13
  · subst tag
    by_contra hn
    have hb := Erdos548.tree_free_edge_bound _ htree (by simp) G (by omega) hn
    rw [Fintype.card_fin, hV12] at hb
    change 37 ≤ G.edgeSet.ncard at he
    omega
  have he32 : 32 ≤ G.edgeSet.ncard :=
    le_trans (show 32 ≤ tag.minEdges by cases tag <;> decide) he
  by_cases hcyc : ∃ c ≥ 8, ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f
  · let lengths := (Finset.range 13).filter fun c => 8 ≤ c ∧ ∃ f : Fin c → V, Cycles.IsSimpleCycle G c f
    have hle {c : ℕ} {C : Fin c → V} (h : Cycles.IsSimpleCycle G c C) : c ≤ 12 := by
      have := Fintype.card_le_of_injective C h.2.1
      rwa [Fintype.card_fin,hV12] at this
    have hne : lengths.Nonempty := by
      obtain ⟨c,hc,C,hC⟩ := hcyc
      exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle hC)),hc,C,hC⟩⟩
    let c := lengths.max' hne
    obtain ⟨_,lo,C,hC⟩ := Finset.mem_filter.mp (Finset.max'_mem lengths hne)
    have hmax : ∀ d > c, ∀ D : Fin d → V, ¬ Cycles.IsSimpleCycle G d D := by
      intro d hd D hD
      exact (Nat.not_le.mpr hd) (Finset.le_max' lengths d (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle hD)), le_trans lo hd.le,D,hD⟩))
    obtain ⟨f,hf,hfc,hs⟩ := extend_order hV12 (by have := hC.1; omega) C hC.2.1
    have hb := edge_bound (G := G) G id Function.injective_id (fun _ _ h => h) le_rfl f hs
    obtain ⟨cert,ok⟩ := cycle_certificate tag ht c lo (hle hC)
    by_contra hn
    have avoid : Avoid G f tag c (ring c) :=
      ⟨hf, cycle_maximal hC (hle hC) hmax hf hfc, ring_inside hC (hle hC) hfc, hn⟩
    exact (Nat.not_lt.mpr (he.trans hb)) (check_sound avoid (by simp) ok)
  rcases twelve_vertex_no_C8_refined hV12 G he32 hcyc with
    ⟨v,A,B,P,C,ha,hb,hd,hA,hB,hp,hp0,hm,hadj,hc,hc0,hcm,_,_,hsum⟩ |
    ⟨w,K5,K7,hw5,hw7,hinter,h5,h7,hk5,hk7⟩
  · apply block_embed G tag ht v A B P C hb hd hB hp hp0 hm hadj hc hc0 hcm
    let H := G.induce (insert v A : Set V)
    have hcard : Fintype.card (insert v A : Set V) = 6 := by
      have heq : Fintype.card (insert v (A : Set V) : Set V) = Fintype.card ((insert v A : Finset V) : Set V) :=
        Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, show Fintype.card ((insert v A : Finset V) : Set V) = (insert v A).card from Fintype.card_coe (insert v A),
          Finset.card_insert_of_notMem ha, hA]
    have hle : H.edgeFinset.card ≤ (⊤ : SimpleGraph (insert v A : Set V)).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,hcard] at hle
    have heq : H.edgeFinset.card = H.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp [edgeFinset]
    have ha15 : (G.induce (insert v A : Set V)).edgeSet.ncard ≤ 15 := by
      change H.edgeSet.ncard ≤ 15
      rw [← heq]; exact hle.trans (by decide)
    omega
  · exact embed_any_order8_of_K5_K7 (Fintype.card_fin 8) tag.graph htree G w K5 K7 hw5 hw7 hinter h5 h7 hk5 hk7

end Erdos580.Order25Embed

