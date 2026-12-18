import Erdos580.Order28Data
open SimpleGraph Erdos580.Order28Cover
open scoped Classical
namespace Erdos580.Order28

private def arm (j : Fin 3) (i : Fin 4) : Fin S333.size :=
  ⟨if i.val = 0 then 0 else 3*j.val + i.val,by change _ < 10; split <;> omega⟩

private lemma arm_edges (j : Fin 3) (i : Fin 3) :
    S333.graph.Adj (arm j ⟨i.val,by omega⟩) (arm j ⟨i.val+1,by omega⟩) := by
  have hh : ∀ j : Fin 3, ∀ i : Fin 3,
      arm j ⟨i.val,by omega⟩ ≠ arm j ⟨i.val+1,by omega⟩ ∧
      (arm j ⟨i.val,by omega⟩,arm j ⟨i.val+1,by omega⟩) ∈ S333.edges := by decide +kernel
  exact ⟨(hh j i).1,Or.inl (hh j i).2⟩

/-- All three leaves have the same color, forcing at least 50 internal edges. -/
theorem erdos_580_fc_balanced {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : n ≤ 2*(Finset.univ.filter (fun v => n ≤ 2*G.degree v)).card)
    (hn : n/2 = 14) (T : SimpleGraph (Fin 13)) (hT : T.IsTree)
    (D : Spiders.SpiderDecomp T 4 4 4) : T.IsContained G := by
  by_contra hf
  have hh := Order13.residual_of_missing G hG (by omega) T hT hf
  rw [hn] at hh
  obtain ⟨s,H,L,hs,hL,hdeg,_,hnH,_,hr⟩ := hh
  let R := (Order13.internal T)ᶜ
  have hmem : ∀ x, T.degree x = 1 → x ∈ R := by
    intro x hx
    simp [R,hx]
  obtain ⟨c,hc⟩ := even_leaves T hT D ⟨2,rfl⟩ ⟨2,rfl⟩ ⟨2,rfl⟩ s hs R hmem
  have hp := Quadratic.color_partition R s
  change Order13.Residual 14 R.card (R.filter (fun x => s x = false)).card _ _ at hr
  have he : 50 ≤ (H.induce (L : Set _)).edgeSet.ncard := by
    rcases hr with ⟨hk,_⟩ | ⟨_,hr⟩ | ⟨hk,_⟩
    · omega
    · rcases hr with h | h | h <;> cases c <;> omega
    · omega
  have hv : Fintype.card (L : Set (Fin 28)) = 14 := by simp [hL]
  have hex : ∃ c ≥ 9, ∃ f : Fin c → (L : Set (Fin 28)),
      Cycles.IsSimpleCycle (H.induce (L : Set _)) c f := by
    by_contra! h
    have hu := circumference_eight 14 (by decide) (H.induce (L : Set _)) hv (fun c f hl => h c hl f)
    change _ ≤ 49 at hu
    omega
  obtain ⟨f⟩ := pattern_of_covers _ hv he hex S333 cert_S333
  let g : Fin S333.size → Fin 28 := Subtype.val ∘ f
  have gi : Function.Injective g := Subtype.val_injective.comp f.injective
  have ai : ∀ j : Fin 3, Function.Injective (arm j) := by
    intro j i l h
    have := congrArg Fin.val h
    simp only [arm] at this
    split_ifs at this <;> exact Fin.ext (by omega)
  have dis : ∀ j k : Fin 3, j ≠ k → ∀ i l : Fin 4, 0 < i.val → 0 < l.val →
      g (arm j i) ≠ g (arm k l) := by
    intro j k hjk i l hi hl heq
    have := congrArg Fin.val (gi heq)
    simp only [arm,if_neg (Nat.ne_of_gt hi),if_neg (Nat.ne_of_gt hl)] at this
    exact hjk (Fin.ext (by omega))
  have adj : ∀ j : Fin 3, ∀ i : Fin 3,
      H.Adj (g (arm j ⟨i.val,by omega⟩)) (g (arm j ⟨i.val+1,by omega⟩)) :=
    fun j i => f.toHom.map_adj (arm_edges j i)
  apply hnH
  exact Order25Spiders.embed_spider_of_internal_in_L (k := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) H L hdeg T hT D
    (g ∘ arm 0) (g ∘ arm 1) (g ∘ arm 2)
    (fun i => (f _).2) (fun i => (f _).2) (fun i => (f _).2)
    (gi.comp (ai 0)) (gi.comp (ai 1)) (gi.comp (ai 2)) rfl rfl
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 1 2 (by decide)) (adj 0) (adj 1) (adj 2)

end Erdos580.Order28
