module

public import OsculatingCongruences.CriticalSemisimple

/-! At the first failure budget a positive-dimensional intersection forces a shear line. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Many

variable {A B I ι D Γ : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype ι] [Fintype D] [DecidableEq D]
  {n c a b T K : ℕ} {e : A ≃ Row (n+1)}
  {mid alt : List (Multi.Height (n+1))}
  {s : ι → ℕ} {Z : ι → Mat A B}

theorem Boundary.force (h : Boundary I Z s K T)
    (hr : ∀ i, (Z i).rank = Fintype.card A) (hd : Multi.Distinct Z)
    {i j : ι} (hij : i ≠ j)
    (hp : Multi.Support I T e c
      (List.replicate a 0 ++ List.replicate b (Fin.last (n+1))) mid B)
    (hμ : Multi.Support I T e (c-1) [] alt B)
    (ha : n+1 ≤ a) (hb : 0 < b) (hc : 0 < c) (hmid : 0 < n → ∃ j ∈ mid, j.val = 1)
    (hk : a+b+mid.length = K)
    (hg : Multi.Gap (List.replicate a 0 ++ List.replicate b (Fin.last (n+1))) mid)
    (hN : K < Fintype.card I)
    (hn : Multi.space I Z s ⊓ lowSpan Orbit T ≠ ⊥) : Shear Z := by
  have hk' : (List.replicate a (0 : Multi.Height (n+1)) ++
      List.replicate b (Fin.last (n+1))).length + mid.length = K := by simpa using hk
  obtain ⟨R,z,r,_,hzi,ht,he,hs,hne⟩ := h.pencil hr hd hc hk' hg hp hn hN hij
  obtain ⟨α,hα⟩ := shift_of_no_interval (hr i) hp ha hb hmid hk hs hne
  let H := R - α • (1 : Mat A A)
  have hH : H.rank = 1 := hα
  have hdim : 1 < Fintype.card A := by rw [Fintype.card_congr e,Fintype.card_fin];omega
  obtain ⟨w,t,hw,hwi,ht',he'⟩ := rank_one_chart hdim hr hd hzi ht he
    (α := α) (H := H) rfl hH
  refine ⟨H,Z i,w,t,hH,?_,hr i,hw,ht',fun k => ?_⟩
  · by_contra hn'
    have hs' (β : ℚ) : H ≠ β • (1 : Mat A A) := by
      intro he''
      exact hs (β+α) (by rw [add_smul]; exact sub_eq_iff_eq_add.mp he'')
    apply hn
    apply h.separate hij hw hwi ht' he'
    exact semisimple_interval hp hμ hc hk' (hr i) hH hs' hn'
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  exact he' k

/-- The geometric conclusion for a fixed budget and tensor order. -/
def Classification (I : Type) [Fintype I] [DecidableEq I]
    (Z : ι → Mat (Letter D) B) (s : ι → ℕ) (K T : ℕ) : Prop :=
  let W := Multi.space I Z s
  let L := W ⊓ lowSpan Orbit T
  (¬ BoundedRatio Orbit T W ↔ Shear Z) ∧ (L ≠ ⊥ ↔ Shear Z) ∧
    (Shear Z → Module.finrank ℚ ↥L = 1 ∧
      ∀ V ∈ L, V ≠ 0 → V.rank = (term D I (K+1)).rank)

theorem Boundary.classify [Fintype Γ] {Z : ι → Mat (Letter D) B}
    (h : Boundary I Z s K T)
    (he : Expansion D I (lowSpan Orbit T) T K Γ) (hc : T < (term D I (K+1)).rank)
    (hr : ∀ i, (Z i).rank = Fintype.card (Letter D))
    {i j : ι} (hij : i ≠ j)
    (hf : Multi.space I Z s ⊓ lowSpan Orbit T ≠ ⊥ → Shear Z) :
    Classification I Z s K T := by
  have hs (hZ : Shear Z) := h.shear hZ.normal he hij (hr i) hc
  have hn (hW : ¬ BoundedRatio Orbit T (Multi.space I Z s)) :
      Multi.space I Z s ⊓ lowSpan Orbit T ≠ ⊥ := by
    intro h0
    apply hW
    apply (h.criterion i (hr i)).mpr
    intro V hv
    change V ∈ Multi.space I Z s ⊓ lowSpan Orbit T at hv
    rw [h0,Submodule.mem_bot] at hv
    rw [hv,rank_zero]
    omega
  exact ⟨⟨fun h' => hf (hn h'),fun h' => (hs h').1⟩,
    ⟨hf,fun h' => hn (hs h').1⟩,fun h' => (hs h').2⟩

end OsculatingCongruences.Critical
