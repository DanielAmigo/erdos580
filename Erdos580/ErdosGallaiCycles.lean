import Erdos580.Bipartite

/-!
# Teorema de Erdős–Gallai para ciclos (1959) y lema de división por cuerda

Demostración elemental, autocontenida y **100 % verificada por el kernel de Lean** (prueba de
Woodall 1972 vía rotaciones de Pósa) de:

1. **`erdos_gallai_cycles`**: Todo grafo simple `G` en `N` vértices sin ciclos de longitud `> r`
   (`r ≥ 2`) tiene a lo sumo `r * (N - 1) / 2` aristas (`2 * e(G) ≤ r * (N - 1)`).
2. **`proper_cycle_of_cycle_chord`**: Toda cuerda de un ciclo `C` de longitud `c ≥ 4` produce un
   ciclo propio de longitud `c'` con `(c + 3) / 2 ≤ c' < c`.
3. **`proper_cycle_of_hamiltonian_edges`**: Si `G` tiene un ciclo hamiltoniano de longitud `c ≥ 4`
   y `c < e(G)`, entonces `G` posee un ciclo propio de longitud `(c + 3) / 2 ≤ c' < c`.
-/

open SimpleGraph
open scoped BigOperators Classical

namespace Erdos580.Cycles

/-! ### Parte 1: Definiciones de caminos y ciclos sobre un tipo finito `V` -/

/-- Un camino simple de `t` vértices (`t ≥ 1`) en `G`. -/
def IsPathSeq {V : Type*} (G : SimpleGraph V) (t : ℕ) (p : Fin t → V) : Prop :=
  Function.Injective p ∧ ∀ i : Fin (t - 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)

/-- Un ciclo simple de longitud `c ≥ 3` en `G`. -/
def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (c : ℕ) (C : Fin c → V) : Prop :=
  3 ≤ c ∧ Function.Injective C ∧
    ∀ i : Fin c, G.Adj (C i) (C ⟨(i.1 + 1) % c, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

/-- Transferencia de ciclos simples hacia un supergrafo o a través de una inyección que conserva aristas. -/
lemma isSimpleCycle_map {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (f : U → V) (hf_inj : Function.Injective f) (hf_adj : ∀ u v, G₁.Adj u v → G₂.Adj (f u) (f v))
    {c : ℕ} {C : Fin c → U} (hC : IsSimpleCycle G₁ c C) :
    IsSimpleCycle G₂ c (f ∘ C) :=
  ⟨hC.1, hf_inj.comp hC.2.1, fun i => hf_adj _ _ (hC.2.2 i)⟩

/-! ### Parte 2: Rotación de Woodall/Pósa preservando el último vértice -/

/-- Invierte el prefijo `0 .. i` en `Fin t`, dejando fijos los índices `> i`. -/
def woodallFlip {t : ℕ} (i j : Fin t) : Fin t :=
  ⟨if j.1 ≤ i.1 then i.1 - j.1 else j.1, by split_ifs <;> omega⟩

lemma woodallFlip_involutive {t : ℕ} (i : Fin t) :
    Function.Involutive (woodallFlip i) := by
  intro j
  apply Fin.ext
  dsimp only [woodallFlip]
  by_cases hj : j.1 ≤ i.1
  · simp only [hj, ↓reduceIte]
    have h2 : i.1 - j.1 ≤ i.1 := by omega
    simp only [h2, ↓reduceIte]
    omega
  · simp only [hj, ↓reduceIte]

lemma woodallFlip_injective {t : ℕ} (i : Fin t) : Function.Injective (woodallFlip i) :=
  (woodallFlip_involutive i).injective

lemma woodallFlip_surjective {t : ℕ} (i : Fin t) : Function.Surjective (woodallFlip i) :=
  (woodallFlip_involutive i).surjective

/-- Rotación de un camino simple `p` usando la arista `p 0 ~ p (i + 1)`:
    el nuevo camino empieza en `p i`, tiene el mismo conjunto de vértices y el mismo último vértice
    (siempre que `i + 1 < t`). -/
lemma woodall_rotate_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    {p : Fin t → V} (hp : IsPathSeq G t p)
    (i : Fin t) (hi : i.1 + 1 < t)
    (hadj : G.Adj (p ⟨0, by omega⟩) (p ⟨i.1 + 1, hi⟩)) :
    IsPathSeq G t (p ∘ woodallFlip i) ∧
      Finset.univ.image (p ∘ woodallFlip i) = Finset.univ.image p ∧
      (p ∘ woodallFlip i) ⟨t - 1, by omega⟩ = p ⟨t - 1, by omega⟩ ∧
      (p ∘ woodallFlip i) ⟨0, by omega⟩ = p i := by
  refine ⟨⟨hp.1.comp (woodallFlip_injective i), ?_⟩, ?_, ?_, ?_⟩
  · intro x
    dsimp only [Function.comp_apply, woodallFlip]
    by_cases hx : x.1 < i.1
    · have h1 : x.1 ≤ i.1 := by omega
      have h2 : x.1 + 1 ≤ i.1 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hstep := (hp.2 ⟨i.1 - (x.1 + 1), by omega⟩).symm
      convert hstep using 2
      ext; dsimp; omega
    · by_cases hxeq : x.1 = i.1
      · have h1 : x.1 ≤ i.1 := by omega
        have h2 : ¬ (x.1 + 1 ≤ i.1) := by omega
        simp only [h1, h2, ↓reduceIte]
        convert hadj using 2 <;> (ext; dsimp; omega)
      · have h1 : ¬ (x.1 ≤ i.1) := by omega
        have h2 : ¬ (x.1 + 1 ≤ i.1) := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hp.2 x
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨woodallFlip i x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := woodallFlip_surjective i x
      exact ⟨y, rfl⟩
  · dsimp only [Function.comp_apply, woodallFlip]
    have hnot : ¬ (t - 1 ≤ i.1) := by omega
    simp only [hnot, ↓reduceIte]
  · dsimp only [Function.comp_apply, woodallFlip]
    have h0 : 0 ≤ i.1 := Nat.zero_le _
    simp only [h0, ↓reduceIte, Nat.sub_zero]

/-! ### Parte 3: Teorema de Erdős–Gallai para ciclos (`2 * e(G) ≤ r * (N - 1)`) -/

/-- En un camino simple `p` de `t` vértices, si `p 0 ~ p j` con `2 ≤ j`, se forma un ciclo simple
    de longitud `j + 1`. -/
lemma cycle_of_path_chord_zero {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {p : Fin t → V} (hp : IsPathSeq G t p)
    (j : Fin t) (hj2 : 2 ≤ j.1) (hadj : G.Adj (p ⟨0, by omega⟩) (p j)) :
    IsSimpleCycle G (j.1 + 1) (fun x => p ⟨x.1, by omega⟩) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a b hab
    have := congrArg Fin.val (hp.1 hab)
    exact Fin.ext (by simpa using this)
  · intro x
    by_cases hx : x.1 < j.1
    · have hmod : (x.1 + 1) % (j.1 + 1) = x.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hstep := hp.2 ⟨x.1, by omega⟩
      convert hstep using 2
      ext; exact hmod
    · have hxeq : x.1 = j.1 := by omega
      have hmod : (x.1 + 1) % (j.1 + 1) = 0 := by rw [hxeq, Nat.mod_self]
      convert hadj.symm using 2 <;> (ext; simp [hxeq])

/-- **Teorema de Erdős–Gallai para ciclos (1959, prueba de Woodall 1972):**
    Si un grafo finito `G` sobre `V` no contiene ningún ciclo simple de longitud `> r` (`r ≥ 2`),
    entonces `2 * e(G) ≤ r * (|V| - 1)`. -/
theorem erdos_gallai_cycles {r : ℕ} (hr : 2 ≤ r) :
    ∀ (N : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (_hN : Fintype.card V = N),
      (∀ (c : ℕ) (C : Fin c → V), r < c → ¬ IsSimpleCycle G c C) →
      2 * G.edgeSet.ncard ≤ r * (N - 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G hN hno_cyc
    -- Caso base `N ≤ 1`: no hay aristas.
    by_cases hN1 : N ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hempty : G.edgeSet = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]
        induction e using Sym2.ind with
        | _ u v => exact fun h => h.ne (Subsingleton.elim u v)
      rw [hempty, Set.ncard_empty]; simp
    -- Si `G` no tiene aristas, es trivial.
    by_cases hE0 : G.edgeSet.ncard = 0
    · rw [hE0]; simp
    -- Tomamos un camino simple de longitud máxima `t` (`2 ≤ t ≤ N`).
    let validT : Finset ℕ := (Finset.range (N + 1)).filter (fun t => ∃ p : Fin t → V, IsPathSeq G t p)
    have h2_mem : 2 ∈ validT := by
      have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero hE0
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          ⟨fun i => if i.1 = 0 then u else v, ?_, ?_⟩⟩
        · intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab huv.ne
          · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab huv.ne.symm
          · exact Fin.ext (by omega)
        · intro i
          simp [huv]
    obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image validT id ⟨2, h2_mem⟩
    have ht_ge2 : 2 ≤ t := ht_max 2 h2_mem
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp ht_mem).2
    have hno_succ : ∀ p' : Fin (t + 1) → V, ¬ IsPathSeq G (t + 1) p' := by
      intro p' hp'
      have hleN : t + 1 ≤ N := by
        have := Fintype.card_le_of_injective p' hp'.1
        rw [Fintype.card_fin, hN] at this; exact this
      have hmem : t + 1 ∈ validT :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨p', hp'⟩⟩
      have := ht_max (t + 1) hmem
      simp at this
    -- Conjunto `S` de vértices iniciales de caminos de `t` vértices en `im(z)` terminando en `z (t - 1)`.
    let imgZ : Finset V := Finset.univ.image z
    let zEnd : V := z ⟨t - 1, by omega⟩
    let S : Finset V := Finset.univ.filter (fun u : V =>
      ∃ p : Fin t → V, IsPathSeq G t p ∧ Finset.univ.image p = imgZ ∧
        p ⟨t - 1, by omega⟩ = zEnd ∧ p ⟨0, by omega⟩ = u)
    have hS_ne : S.Nonempty := ⟨z ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, rfl, rfl, rfl⟩⟩⟩
    have hzEnd_notS : zEnd ∉ S := by
      intro hmem
      obtain ⟨p, hp, _, hpend, hp0⟩ := (Finset.mem_filter.mp hmem).2
      have := congrArg Fin.val (hp.1 (hp0.trans hpend.symm))
      dsimp at this; omega
    have hSc_ne : Sᶜ.Nonempty := ⟨zEnd, Finset.mem_compl.mpr hzEnd_notS⟩
    -- Paso clave de Woodall: para cada `u ∈ S`, `|N(u) ∩ S| + 2 * |N(u) \ S| ≤ r`.
    have hwoodall : ∀ u ∈ S,
        (G.neighborFinset u ∩ S).card + 2 * (G.neighborFinset u \ S).card ≤ r := by
      intro u hu
      obtain ⟨p, hp, himg, hpend, hp0⟩ := (Finset.mem_filter.mp hu).2
      -- Todo vecino `w` de `u = p 0` pertenece a `im(p)` (por maximalidad de `t`).
      have hnbr_in_p : ∀ w ∈ G.neighborFinset u, ∃ j : Fin t, p j = w := by
        intro w hw
        by_contra hnot
        push Not at hnot
        have hwu : G.Adj w (p ⟨0, by omega⟩) := hp0.symm ▸ ((mem_neighborFinset G u w).mp hw).symm
        let p' : Fin (t + 1) → V := fun i => if h : i.1 = 0 then w else p ⟨i.1 - 1, by omega⟩
        refine hno_succ p' ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [p', dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hnot _)
          · simp only [p', dif_neg ha, dif_pos hb] at hab; exact absurd hab (hnot _)
          · simp only [p', dif_neg ha, dif_neg hb] at hab
            have := congrArg Fin.val (hp.1 hab); dsimp at this; exact Fin.ext (by omega)
        · intro i
          by_cases hi : i.1 = 0
          · simp only [p', hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
            exact hwu
          · have h1 : ¬ (i.1 + 1 = 0) := by omega
            simp only [p', dif_neg hi, dif_neg h1]
            have hstep := hp.2 ⟨i.1 - 1, by omega⟩
            convert hstep using 2
            ext; dsimp; omega
      -- Todo vecino `p j` de `u = p 0` cumple `1 ≤ j < min r t` y `p (j - 1) ∈ S`.
      set m₀ : ℕ := min r t
      have hnbr_props : ∀ w ∈ G.neighborFinset u,
          ∃ j : Fin t, p j = w ∧ 1 ≤ j.1 ∧ j.1 < m₀ ∧ p ⟨j.1 - 1, by omega⟩ ∈ S := by
        intro w hw
        obtain ⟨j, hjp⟩ := hnbr_in_p w hw
        have hadj : G.Adj (p ⟨0, by omega⟩) (p j) := by
          rw [hp0, hjp]; exact (mem_neighborFinset G u w).mp hw
        have hj_pos : 1 ≤ j.1 := by
          by_contra h0
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj0] at hadj; exact hadj.ne rfl
        have hj_lt_r : j.1 < r := by
          by_cases hj2 : 2 ≤ j.1
          · by_contra hge
            have hgt : r < j.1 + 1 := by omega
            exact hno_cyc (j.1 + 1) _ hgt (cycle_of_path_chord_zero hp j hj2 hadj)
          · omega
        have hj_lt_m₀ : j.1 < m₀ := lt_min hj_lt_r j.2
        -- Rotamos `p` en `i = j - 1` para probar `p (j - 1) ∈ S`!
        let i : Fin t := ⟨j.1 - 1, by omega⟩
        have hi_lt : i.1 + 1 < t := by dsimp [i]; omega
        have hadj' : G.Adj (p ⟨0, by omega⟩) (p ⟨i.1 + 1, hi_lt⟩) := by
          convert hadj using 2; ext; dsimp [i]; omega
        obtain ⟨hrot_path, hrot_img, hrot_end, hrot_0⟩ := woodall_rotate_path ht_ge2 hp i hi_lt hadj'
        have hpi_inS : p i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨p ∘ woodallFlip i, hrot_path, hrot_img.trans himg, hrot_end.trans hpend, hrot_0⟩⟩
        exact ⟨j, hjp, hj_pos, hj_lt_m₀, hpi_inS⟩
      -- Contamos mediante `I_S := {x : Fin m₀ | p x ∈ S}`.
      let I_S : Finset (Fin m₀) := Finset.univ.filter (fun x : Fin m₀ => p ⟨x.1, by omega⟩ ∈ S)
      have hcard_all : (G.neighborFinset u).card ≤ I_S.card := by
        let idxPrev : V → Fin m₀ := fun w =>
          if hw : w ∈ G.neighborFinset u then
            ⟨(hnbr_props w hw).choose.1 - 1, by have := (hnbr_props w hw).choose_spec.2.2.1; omega⟩
          else ⟨0, by omega⟩
        have himg_sub : (G.neighborFinset u).image idxPrev ⊆ I_S := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          simp only [idxPrev, dif_pos hw]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnbr_props w hw).choose_spec.2.2.2⟩
        have hinj : Set.InjOn idxPrev (G.neighborFinset u : Set V) := by
          intro w1 hw1 w2 hw2 heq
          have hw1' : w1 ∈ G.neighborFinset u := Finset.mem_coe.mp hw1
          have hw2' : w2 ∈ G.neighborFinset u := Finset.mem_coe.mp hw2
          simp only [idxPrev, dif_pos hw1', dif_pos hw2'] at heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have h1 := (hnbr_props w1 hw1').choose_spec
          have h2 := (hnbr_props w2 hw2').choose_spec
          have hj_eq : (hnbr_props w1 hw1').choose = (hnbr_props w2 hw2').choose := Fin.ext (by omega)
          rw [← h1.1, ← h2.1, hj_eq]
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg_sub
      have hcard_out : (G.neighborFinset u \ S).card ≤ m₀ - I_S.card := by
        let idxCur : V → Fin m₀ := fun w =>
          if hw : w ∈ G.neighborFinset u then
            ⟨(hnbr_props w hw).choose.1, (hnbr_props w hw).choose_spec.2.2.1⟩
          else ⟨0, by omega⟩
        have himg_sub : (G.neighborFinset u \ S).image idxCur ⊆ I_Sᶜ := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          have hwN : w ∈ G.neighborFinset u := (Finset.mem_sdiff.mp hw).1
          have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
          simp only [idxCur, dif_pos hwN]
          refine Finset.mem_compl.mpr (fun hmem => hwS ?_)
          have hp_inS := (Finset.mem_filter.mp hmem).2
          have heq_w := (hnbr_props w hwN).choose_spec.1
          rwa [← heq_w]
        have hinj : Set.InjOn idxCur ((G.neighborFinset u \ S : Finset V) : Set V) := by
          intro w1 hw1 w2 hw2 heq
          have hw1N := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw1)).1
          have hw2N := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw2)).1
          simp only [idxCur, dif_pos hw1N, dif_pos hw2N] at heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have h1 := (hnbr_props w1 hw1N).choose_spec
          have h2 := (hnbr_props w2 hw2N).choose_spec
          have hj_eq : (hnbr_props w1 hw1N).choose = (hnbr_props w2 hw2N).choose := Fin.ext hv
          rw [← h1.1, ← h2.1, hj_eq]
        have hle := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injOn hinj] at hle
        have hcompl := Finset.card_compl_add_card I_S
        rw [Fintype.card_fin] at hcompl
        omega
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u) S
      have hIS_le : I_S.card ≤ m₀ := by simpa [Fintype.card_fin] using Finset.card_le_univ I_S
      have hm₀_le_r : m₀ ≤ r := min_le_left r t
      omega
    -- Descomponemos `2 * e(G)` en `2 * e(G[Sᶜ])` + suma sobre `u ∈ S` y aplicamos inducción a `G[Sᶜ]`.
    have hdecomp : 2 * G.edgeSet.ncard =
        2 * (G.induce ((Sᶜ : Finset V) : Set V)).edgeSet.ncard +
        ∑ u ∈ S, ((G.neighborFinset u ∩ S).card + 2 * (G.neighborFinset u \ S).card) := by
      have hsum_all := G.sum_degrees_eq_twice_card_edges
      have hedge : G.edgeFinset.card = G.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset]; simp [edgeFinset]
      rw [hedge] at hsum_all
      rw [← hsum_all]
      have hsplit_V : ∑ v : V, G.degree v =
          (∑ u ∈ S, (G.neighborFinset u).card) + (∑ w ∈ Sᶜ, (G.neighborFinset w).card) := by
        simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.sum_add_sum_compl S _).symm
      have hsplit_S : ∑ u ∈ S, (G.neighborFinset u).card =
          (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + (∑ u ∈ S, (G.neighborFinset u \ S).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset u) S; omega
      have hsplit_Sc : ∑ w ∈ Sᶜ, (G.neighborFinset w).card =
          (∑ w ∈ Sᶜ, (G.neighborFinset w ∩ Sᶜ).card) + (∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hdisj : Disjoint (G.neighborFinset w ∩ Sᶜ) (G.neighborFinset w ∩ S) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_left
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
          Finset.union_comm Sᶜ S, Finset.union_compl, Finset.inter_univ]
      have hSc_edges : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ Sᶜ).card =
          2 * (G.induce ((Sᶜ : Finset V) : Set V)).edgeSet.ncard :=
        Bipartite.sum_internal_deg_eq_twice_edges G Sᶜ
      have hcut_eq : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card =
          ∑ u ∈ S, (G.neighborFinset u \ S).card := by
        have h1 : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card = Bipartite.cutEdges G Sᶜ S := rfl
        rw [h1, Bipartite.cutEdges_symm]
        unfold Bipartite.cutEdges
        refine Finset.sum_congr rfl (fun u _ => ?_)
        apply congrArg Finset.card
        ext x; simp [Finset.sdiff_eq_inter_compl]
      have hsum_2 : ∑ u ∈ S, ((G.neighborFinset u ∩ S).card + 2 * (G.neighborFinset u \ S).card) =
          (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + 2 * (∑ u ∈ S, (G.neighborFinset u \ S).card) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      omega
    have hS_sum_le : ∑ u ∈ S, ((G.neighborFinset u ∩ S).card + 2 * (G.neighborFinset u \ S).card) ≤
        r * S.card := by
      calc ∑ u ∈ S, ((G.neighborFinset u ∩ S).card + 2 * (G.neighborFinset u \ S).card)
          ≤ ∑ _u ∈ S, r := Finset.sum_le_sum hwoodall
        _ = r * S.card := by simp [mul_comm]
    have hcard_Sc : Fintype.card ((Sᶜ : Finset V) : Set V) = Sᶜ.card := by
      simp only [Finset.mem_coe, Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    have hSc_pos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc_ne
    have hS_add_Sc : Sᶜ.card + S.card = N := by
      have := Finset.card_compl_add_card S; rwa [hN] at this
    have hno_cyc_Sc : ∀ (c : ℕ) (C : Fin c → ((Sᶜ : Finset V) : Set V)),
        r < c → ¬ IsSimpleCycle (G.induce ((Sᶜ : Finset V) : Set V)) c C :=
      fun c C hc hC => hno_cyc c (Subtype.val ∘ C) hc
        (isSimpleCycle_map Subtype.val Subtype.val_injective (fun _ _ h => h) hC)
    have hih := ih Sᶜ.card (by omega) ((Sᶜ : Finset V) : Set V)
      (G.induce ((Sᶜ : Finset V) : Set V)) hcard_Sc hno_cyc_Sc
    have hmul : r * (Sᶜ.card - 1) + r * S.card = r * (N - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

/-! ### Parte 4: División de un ciclo por una cuerda (`proper_cycle_of_cycle_chord`) -/

/-- Dada una cuerda `(C i, C j)` de un ciclo `C` de longitud `c ≥ 4`, se obtiene un ciclo simple
    propio de longitud `c'` con `(c + 3) / 2 ≤ c' < c`. -/
lemma proper_cycle_of_cycle_chord {V : Type*} {G : SimpleGraph V} {c : ℕ} (hc4 : 4 ≤ c)
    {C : Fin c → V} (hC : IsSimpleCycle G c C)
    (i j : Fin c) (hadj : G.Adj (C i) (C j))
    (hnot_next : (i.1 + 1) % c ≠ j.1) (hnot_prev : (j.1 + 1) % c ≠ i.1) :
    ∃ (c' : ℕ) (C' : Fin c' → V), (c + 3) / 2 ≤ c' ∧ c' < c ∧ IsSimpleCycle G c' C' := by
  -- Distancia cíclica `d` de `i` a `j` (`2 ≤ d ≤ c - 2`).
  let d : ℕ := if i.1 ≤ j.1 then j.1 - i.1 else c + j.1 - i.1
  have hd_ge2 : 2 ≤ d := by
    dsimp only [d]
    have hne : i.1 ≠ j.1 := fun h => hadj.ne (congrArg C (Fin.ext h))
    by_cases hle : i.1 ≤ j.1
    · simp only [hle, ↓reduceIte]
      have : i.1 + 1 ≠ j.1 := fun h => hnot_next (by rw [h, Nat.mod_eq_of_lt j.2])
      omega
    · simp only [hle, ↓reduceIte]
      have : ¬ (i.1 + 1 = c ∧ j.1 = 0) := by
        rintro ⟨h1, h2⟩; apply hnot_next; rw [h1, h2, Nat.mod_self]
      omega
  have hd_le : d ≤ c - 2 := by
    dsimp only [d]
    by_cases hle : i.1 ≤ j.1
    · simp only [hle, ↓reduceIte]
      have : ¬ (j.1 + 1 = c ∧ i.1 = 0) := by
        rintro ⟨h1, h2⟩; apply hnot_prev; rw [h1, h2, Nat.mod_self]
      omega
    · simp only [hle, ↓reduceIte]
      have : j.1 + 1 ≠ i.1 := fun h => hnot_prev (by rw [h, Nat.mod_eq_of_lt i.2])
      omega
  -- Helper: si `a, b : Fin c` con `G.Adj (C a) (C b)` y distancia cíclica `δ` (`2 ≤ δ ≤ c - 2`),
  -- el arco `a, a+1, ..., a+δ = b` más la cuerda `b ~ a` es un ciclo de longitud `δ + 1`.
  have mk_arc_cycle : ∀ (a b : Fin c) (δ : ℕ), 2 ≤ δ → δ ≤ c - 2 →
      (a.1 + δ) % c = b.1 → G.Adj (C a) (C b) →
      IsSimpleCycle G (δ + 1) (fun x => C ⟨(a.1 + x.1) % c, Nat.mod_lt _ (by omega)⟩) := by
    intro a b δ hδ2 hδle hmod hab
    refine ⟨by omega, ?_, ?_⟩
    · intro x y hxy
      have hv := congrArg Fin.val (hC.2.1 hxy); dsimp at hv
      have hx_lt : x.1 < c := by omega
      have hy_lt : y.1 < c := by omega
      by_cases hx1 : a.1 + x.1 < c <;> by_cases hy1 : a.1 + y.1 < c
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hy1] at hv
        exact Fin.ext (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
    · intro x
      by_cases hx : x.1 < δ
      · have hxm : (x.1 + 1) % (δ + 1) = x.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hC.2.2 ⟨(a.1 + x.1) % c, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2
        ext; dsimp
        rw [hxm, Nat.mod_add_mod, Nat.add_assoc]
      · have hxeq : x.1 = δ := by omega
        have hxm : (x.1 + 1) % (δ + 1) = 0 := by rw [hxeq, Nat.mod_self]
        convert hab.symm using 2
        · ext; dsimp; rw [hxeq, hmod]
        · ext; dsimp; rw [hxm, Nat.add_zero, Nat.mod_eq_of_lt a.2]
  have hmod_ij : (i.1 + d) % c = j.1 := by
    dsimp only [d]
    by_cases hle : i.1 ≤ j.1
    · simp only [hle, ↓reduceIte]
      have : i.1 + (j.1 - i.1) = j.1 := by omega
      rw [this, Nat.mod_eq_of_lt j.2]
    · simp only [hle, ↓reduceIte]
      have : i.1 + (c + j.1 - i.1) = c + j.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
  have hmod_ji : (j.1 + (c - d)) % c = i.1 := by
    dsimp only [d]
    by_cases hle : i.1 ≤ j.1
    · simp only [hle, ↓reduceIte]
      have : j.1 + (c - (j.1 - i.1)) = c + i.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    · simp only [hle, ↓reduceIte]
      have : j.1 + (c - (c + j.1 - i.1)) = i.1 := by omega
      rw [this, Nat.mod_eq_of_lt i.2]
  by_cases hbig : (c + 3) / 2 ≤ d + 1
  · exact ⟨d + 1, _, hbig, by omega, mk_arc_cycle i j d hd_ge2 hd_le hmod_ij hadj⟩
  · exact ⟨c - d + 1, _, by omega, by omega,
      mk_arc_cycle j i (c - d) (by omega) (by omega) hmod_ji hadj.symm⟩

/-- Si `G` tiene `c ≥ 4` vértices, un ciclo hamiltoniano `C : Fin c → V` y más de `c` aristas,
    entonces `G` contiene un ciclo simple propio de longitud `(c + 3) / 2 ≤ c' < c`. -/
lemma proper_cycle_of_hamiltonian_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : ℕ} (hc4 : 4 ≤ c) (hcard : Fintype.card V = c)
    {C : Fin c → V} (hC : IsSimpleCycle G c C)
    (hedges : c < G.edgeSet.ncard) :
    ∃ (c' : ℕ) (C' : Fin c' → V), (c + 3) / 2 ≤ c' ∧ c' < c ∧ IsSimpleCycle G c' C' := by
  -- Las `c` aristas del ciclo no cubren todo `G.edgeFinset`.
  let cycEdges : Finset (Sym2 V) :=
    Finset.univ.image (fun i : Fin c => s(C i, C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩))
  have hcyc_le : cycEdges.card ≤ c :=
    (Finset.card_image_le).trans (by simp)
  have hedge_card : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  have hpos : 0 < (G.edgeFinset \ cycEdges).card := by
    have := Finset.card_sdiff_add_card_inter G.edgeFinset cycEdges
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.edgeFinset) (s₂ := cycEdges))
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heG : e ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset).mp (Finset.mem_sdiff.mp he).1
  have he_notC : e ∉ cycEdges := (Finset.mem_sdiff.mp he).2
  -- Como `C` es inyectiva entre tipos de cardinal `c`, es biyectiva (`Surjective`).
  have hC_surj : Function.Surjective C := by
    have himg : Finset.univ.image C = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hC.2.1, Finset.card_fin, hcard])
    intro u
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ u)
    exact ⟨i, hi⟩
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨i, rfl⟩ := hC_surj u
    obtain ⟨j, rfl⟩ := hC_surj v
    have hadj : G.Adj (C i) (C j) := heG
    have hnot_next : (i.1 + 1) % c ≠ j.1 := by
      intro h
      apply he_notC
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      congr 2; exact Fin.ext h
    have hnot_prev : (j.1 + 1) % c ≠ i.1 := by
      intro h
      apply he_notC
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      rw [Sym2.eq_swap]; congr 2; exact Fin.ext h
    exact proper_cycle_of_cycle_chord hc4 hC i j hadj hnot_next hnot_prev

/-- Si `G` tiene `c ≥ 6` vértices (`c` par), un ciclo hamiltoniano `C : Fin c → V` y
    más de `c + c / 2` aristas, entonces `C` posee una cuerda no diagonal, que produce un ciclo
    simple propio de longitud `c / 2 + 2 ≤ c' < c`. -/
lemma non_diagonal_cycle_of_even_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : ℕ} (hc6 : 6 ≤ c) (heven : c % 2 = 0) (hcard : Fintype.card V = c)
    {C : Fin c → V} (hC : IsSimpleCycle G c C)
    (hedges : c + c / 2 < G.edgeSet.ncard) :
    ∃ (c' : ℕ) (C' : Fin c' → V), c / 2 + 2 ≤ c' ∧ c' < c ∧ IsSimpleCycle G c' C' := by
  let cycEdges : Finset (Sym2 V) :=
    Finset.univ.image (fun i : Fin c => s(C i, C ⟨(i.1 + 1) % c, Nat.mod_lt _ (by omega)⟩))
  let diagEdges : Finset (Sym2 V) :=
    Finset.univ.image (fun i : Fin (c / 2) =>
      s(C ⟨i.1, by omega⟩, C ⟨i.1 + c / 2, by omega⟩))
  have hcyc_le : cycEdges.card ≤ c := (Finset.card_image_le).trans (by simp)
  have hdiag_le : diagEdges.card ≤ c / 2 := (Finset.card_image_le).trans (by simp)
  have hforb_le : (cycEdges ∪ diagEdges).card ≤ c + c / 2 :=
    (Finset.card_union_le _ _).trans (by omega)
  have hedge_card : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp [edgeFinset]
  have hpos : 0 < (G.edgeFinset \ (cycEdges ∪ diagEdges)).card := by
    have := Finset.card_sdiff_add_card_inter G.edgeFinset (cycEdges ∪ diagEdges)
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.edgeFinset) (s₂ := cycEdges ∪ diagEdges))
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heG : e ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset).mp (Finset.mem_sdiff.mp he).1
  have he_not : e ∉ cycEdges ∪ diagEdges := (Finset.mem_sdiff.mp he).2
  have he_notC : e ∉ cycEdges := fun h => he_not (Finset.mem_union_left _ h)
  have he_notD : e ∉ diagEdges := fun h => he_not (Finset.mem_union_right _ h)
  have hC_surj : Function.Surjective C := by
    have himg : Finset.univ.image C = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hC.2.1, Finset.card_fin, hcard])
    intro u
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ u)
    exact ⟨i, hi⟩
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨i, rfl⟩ := hC_surj u
    obtain ⟨j, rfl⟩ := hC_surj v
    have hadj : G.Adj (C i) (C j) := heG
    have hnot_next : (i.1 + 1) % c ≠ j.1 := by
      intro h; apply he_notC
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      congr 2; exact Fin.ext h
    have hnot_prev : (j.1 + 1) % c ≠ i.1 := by
      intro h; apply he_notC
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      rw [Sym2.eq_swap]; congr 2; exact Fin.ext h
    let d : ℕ := if i.1 ≤ j.1 then j.1 - i.1 else c + j.1 - i.1
    have hd_ge2 : 2 ≤ d := by
      dsimp only [d]
      have hne : i.1 ≠ j.1 := fun h => hadj.ne (congrArg C (Fin.ext h))
      by_cases hle : i.1 ≤ j.1
      · simp only [hle, ↓reduceIte]
        have : i.1 + 1 ≠ j.1 := fun h => hnot_next (by rw [h, Nat.mod_eq_of_lt j.2])
        omega
      · simp only [hle, ↓reduceIte]
        have : ¬ (i.1 + 1 = c ∧ j.1 = 0) := by
          rintro ⟨h1, h2⟩; apply hnot_next; rw [h1, h2, Nat.mod_self]
        omega
    have hd_le : d ≤ c - 2 := by
      dsimp only [d]
      by_cases hle : i.1 ≤ j.1
      · simp only [hle, ↓reduceIte]
        have : ¬ (j.1 + 1 = c ∧ i.1 = 0) := by
          rintro ⟨h1, h2⟩; apply hnot_prev; rw [h1, h2, Nat.mod_self]
        omega
      · simp only [hle, ↓reduceIte]
        have : j.1 + 1 ≠ i.1 := fun h => hnot_prev (by rw [h, Nat.mod_eq_of_lt i.2])
        omega
    have hd_ne_half : d ≠ c / 2 := by
      intro hdh
      apply he_notD
      dsimp only [d] at hdh
      by_cases hle : i.1 ≤ j.1
      · simp only [hle, ↓reduceIte] at hdh
        refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 2; exact Fin.ext (by dsimp; omega)
      · simp only [hle, ↓reduceIte] at hdh
        refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]; congr 2; exact Fin.ext (by dsimp; omega)
    have mk_arc_cycle : ∀ (a b : Fin c) (δ : ℕ), 2 ≤ δ → δ ≤ c - 2 →
        (a.1 + δ) % c = b.1 → G.Adj (C a) (C b) →
        IsSimpleCycle G (δ + 1) (fun x => C ⟨(a.1 + x.1) % c, Nat.mod_lt _ (by omega)⟩) := by
      intro a b δ hδ2 hδle hmod hab
      refine ⟨by omega, ?_, ?_⟩
      · intro x y hxy
        have hv := congrArg Fin.val (hC.2.1 hxy); dsimp at hv
        by_cases hx1 : a.1 + x.1 < c <;> by_cases hy1 : a.1 + y.1 < c
        · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hv; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hy1] at hv
          exact Fin.ext (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext (by omega)
      · intro x
        by_cases hx : x.1 < δ
        · have hxm : (x.1 + 1) % (δ + 1) = x.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep := hC.2.2 ⟨(a.1 + x.1) % c, Nat.mod_lt _ (by omega)⟩
          convert hstep using 2; ext; dsimp; rw [hxm, Nat.mod_add_mod, Nat.add_assoc]
        · have hxeq : x.1 = δ := by omega
          have hxm : (x.1 + 1) % (δ + 1) = 0 := by rw [hxeq, Nat.mod_self]
          convert hab.symm using 2
          · ext; dsimp; rw [hxeq, hmod]
          · ext; dsimp; rw [hxm, Nat.add_zero, Nat.mod_eq_of_lt a.2]
    have hmod_ij : (i.1 + d) % c = j.1 := by
      dsimp only [d]
      by_cases hle : i.1 ≤ j.1
      · simp only [hle, ↓reduceIte]; have : i.1 + (j.1 - i.1) = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
      · simp only [hle, ↓reduceIte]; have : i.1 + (c + j.1 - i.1) = c + j.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    have hmod_ji : (j.1 + (c - d)) % c = i.1 := by
      dsimp only [d]
      by_cases hle : i.1 ≤ j.1
      · simp only [hle, ↓reduceIte]; have : j.1 + (c - (j.1 - i.1)) = c + i.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
      · simp only [hle, ↓reduceIte]; have : j.1 + (c - (c + j.1 - i.1)) = i.1 := by omega
        rw [this, Nat.mod_eq_of_lt i.2]
    by_cases hbig : c / 2 + 1 ≤ d
    · exact ⟨d + 1, _, by omega, by omega, mk_arc_cycle i j d hd_ge2 hd_le hmod_ij hadj⟩
    · exact ⟨c - d + 1, _, by omega, by omega,
        mk_arc_cycle j i (c - d) (by omega) (by omega) hmod_ji hadj.symm⟩

end Erdos580.Cycles
