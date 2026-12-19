import Erdos580.Order26ArmsA
import Erdos580.Order26ArmsB
import Erdos580.Order26Ten
import Erdos580.Order26Class

open SimpleGraph Erdos580.Order28Cover Erdos580.Order26Cover Erdos580.Spiders
open scoped Classical
namespace Erdos580.Order26

private def arm (offset : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  if i.val = 0 then 0 else offset + i.val

private lemma index_lt {n : ℕ} (i : Fin (n-1)) : i.val < n := by omega
private lemma next_lt {n : ℕ} (i : Fin (n-1)) : i.val+1 < n := by omega

private def steps (p : Pattern) (offset n : ℕ) : Prop :=
  ∀ i : Fin (n-1), ∃ e ∈ p.edges,
    e.1.val = arm offset (n := n) ⟨i.val,index_lt i⟩ ∧
    e.2.val = arm offset (n := n) ⟨i.val+1,next_lt i⟩

private instance (p : Pattern) (o n : ℕ) : Decidable (steps p o n) := by
  unfold steps
  infer_instance

set_option maxHeartbeats 800000 in
private lemma dense_copy {a b d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hs : a+b+d = 12) (H : SimpleGraph Host) (L : Finset Host)
    (hL : L.card = 13) (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (he : 43 ≤ (H.induce (L : Set _)).edgeSet.ncard)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T a b d)
    (p : Pattern) (hp : p.size = 10)
    (cert : ∀ c, 10 ≤ c → c ≤ 13 → Covered p c 43)
    (s1 : steps p 0 a) (s2 : steps p (a-1) b) (s3 : steps p (a+b-2) d) :
    T.IsContained H := by
  obtain ⟨φ⟩ := embed_ten _ (by simp [hL]) he p cert
  let g : Fin p.size → Host := Subtype.val ∘ φ
  have gi : Function.Injective g := Subtype.val_injective.comp φ.injective
  let q (o n : ℕ) (h : o+n ≤ 10) (i : Fin n) : Fin p.size :=
    ⟨arm o i,by unfold arm; split <;> omega⟩
  have qi (o n : ℕ) (h : o+n ≤ 10) : Function.Injective (q o n h) := by
    intro i j eq
    have := congrArg Fin.val eq
    simp only [q,arm] at this
    split_ifs at this <;> exact Fin.ext (by omega)
  have dis (o n r m : ℕ) (h : o+n ≤ 10) (k : r+m ≤ 10) (sep : o+n ≤ r+1)
      (i : Fin n) (j : Fin m) (hi : 0 < i.val) (hj : 0 < j.val) :
      g (q o n h i) ≠ g (q r m k j) := by
    intro eq
    have := congrArg Fin.val (gi eq)
    simp only [q,arm,if_neg (Nat.ne_of_gt hi),if_neg (Nat.ne_of_gt hj)] at this
    omega
  have adj (o n : ℕ) (h : o+n ≤ 10) (st : steps p o n) (i : Fin (n-1)) :
      H.Adj (g (q o n h ⟨i.val,index_lt i⟩)) (g (q o n h ⟨i.val+1,next_lt i⟩)) := by
    obtain ⟨⟨u,v⟩,hm,hu,hv⟩ := st i
    have h1 : u = q o n h ⟨i.val,index_lt i⟩ := Fin.ext hu
    have h2 : v = q o n h ⟨i.val+1,next_lt i⟩ := Fin.ext hv
    rw [h1,h2] at hm
    exact φ.toHom.map_adj (show p.graph.Adj (q o n h ⟨i.val,index_lt i⟩)
      (q o n h ⟨i.val+1,next_lt i⟩) from
        ⟨(qi o n h).ne (by intro eq; have := congrArg Fin.val eq; simp at this),Or.inl hm⟩)
  have k1 : 0+a ≤ 10 := by omega
  have k2 : a-1+b ≤ 10 := by omega
  have k3 : a+b-2+d ≤ 10 := by omega
  exact Order25Spiders.embed_spider_of_internal_in_L (k := 13)
    ha hb hd (by decide) (by decide) H L hdeg T hT D
    (g ∘ q 0 a k1) (g ∘ q (a-1) b k2) (g ∘ q (a+b-2) d k3)
    (fun _ => (φ _).2) (fun _ => (φ _).2) (fun _ => (φ _).2)
    (gi.comp (qi _ _ k1)) (gi.comp (qi _ _ k2)) (gi.comp (qi _ _ k3)) rfl rfl
    (dis _ _ _ _ k1 k2 (by omega)) (dis _ _ _ _ k1 k3 (by omega))
    (dis _ _ _ _ k2 k3 (by omega)) (adj _ _ k1 s1) (adj _ _ k2 s2) (adj _ _ k3 s3)

/-- All seven remaining spiders occur if at least 43 edges lie inside L. -/
theorem dense_spiders {a b d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hs : a+b+d = 12) (H : SimpleGraph Host) (L : Finset Host)
    (hL : L.card = 13) (hdeg : ∀ v ∈ L, (H.neighborFinset v).card = 13)
    (he : 43 ≤ (H.induce (L : Set _)).edgeSet.ncard)
    (T : SimpleGraph (Fin 13)) (hT : T.IsTree) (D : SpiderDecomp T a b d) :
    T.IsContained H := by
  have cases : (a = 2 ∧ b = 2 ∧ d = 8) ∨
      (a = 2 ∧ b = 3 ∧ d = 7) ∨
      (a = 2 ∧ b = 4 ∧ d = 6) ∨
      (a = 2 ∧ b = 5 ∧ d = 5) ∨
      (a = 3 ∧ b = 3 ∧ d = 6) ∨
      (a = 3 ∧ b = 4 ∧ d = 5) ∨
      (a = 4 ∧ b = 4 ∧ d = 4) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P228 rfl cert_P228
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P237 rfl cert_P237
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P246 rfl cert_P246
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P255 rfl cert_P255
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P336 rfl cert_P336
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P345 rfl cert_P345
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact dense_copy ha (by decide) (by decide) hs H L hL hdeg he T hT D P444 rfl cert_P444
      (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- A missing spider forces a sparse induced graph on the normalized high vertices. -/
theorem sparse_of_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : 26 ≤ n) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (hf : ¬T.IsContained G) :
    n / 2 = 13 ∧ ∃ (a b d : ℕ) (H : SimpleGraph Host) (U : Finset Host),
      2 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ a+b+d = 12 ∧ Nonempty (SpiderDecomp T a b d) ∧
      U.card = 13 ∧ (∀ v ∈ U, (H.neighborFinset v).card = 13) ∧
      (∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ¬ H.Adj x y) ∧ ¬T.IsContained H ∧
      36 ≤ (H.induce (U : Set _)).edgeSet.ncard ∧
      (H.induce (U : Set _)).edgeSet.ncard ≤ 42 ∧
      (Even a → Even b → Even d → 40 ≤ (H.induce (U : Set _)).edgeSet.ncard) := by
  obtain ⟨hk,_,a,b,d,ha,hab,hbd,hs,⟨D⟩⟩ := remaining_spiders G hG hn (by decide) T hT hf
  have hh := Order13.residual_of_missing G hG hn T hT hf
  rw [hk] at hh
  obtain ⟨s,H,U,hbip,hU,hu,hi,hfree,_,hr⟩ := hh
  refine ⟨hk,a,b,d,H,U,ha,hab,hbd,hs,⟨D⟩,hU,hu,hi,hfree,?_,?_,?_⟩
  · unfold Order13.Residual at hr
    omega
  · by_contra! h
    exact hfree (dense_spiders ha hab hbd hs H U hU hu h T hT D)
  intro ea eb ed
  let R := (Order13.internal T)ᶜ
  have hmem : ∀ x, T.degree x = 1 → x ∈ R := by
    intro x hx
    simp [R,hx]
  obtain ⟨c,hc⟩ := Order28.even_leaves T hT D ea eb ed s hbip R hmem
  have hp := Quadratic.color_partition R s
  have h5 : R.card < 5 := by
    by_contra! h
    apply hf
    apply erdos_580_fc_five_leaves G hG hn T hT
    simpa [R,Order13.internal] using h
  change Order13.Residual 13 R.card (R.filter (fun x => s x = false)).card _ _ at hr
  rcases hr with ⟨_,hr⟩ | ⟨hk',_⟩ | ⟨hk',_⟩
  · rcases hr with h | h | h | h | h | h | h <;> cases c <;> omega
  · omega
  · omega

end Erdos580.Order26
