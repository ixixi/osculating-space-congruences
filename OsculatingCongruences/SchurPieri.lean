module
public import OsculatingCongruences.SchurMinors

/-! Exterior Pieri inclusion by triangular elimination in rational coefficients. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Representation Witness
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n k N : ℕ} {e : A ≃ Row n} {v : ShapeIndex n} {p q : Multi.Fun A B}

namespace System
variable (s : System N (Label (n+2) N)) (a : Label (n+2) N)

theorem coordinate_away (hw : s.Weights e) (hp : Seed e B (standardFlag e) v p)
    (hn : k + ∑ i, v i = N) (hv : ¬Vertical k v a.val)
    (ρ : Fin k → A) (V : Fin k → B → ℚ) : coordinate ρ V * p ∈ s.away a A B := by
  by_cases hρ : Function.Injective ρ
  · have hl : v + mark (indices e ρ) ≠ a.val := fun h => hv (h ▸ vertical e hρ)
    refine s.translate_away a hw hl (hn ▸ (coordinate_real ρ V).mul (real_seed hp)) ?_
    intro L _ hl
    exact coordinate_step hp V hl hρ _ (fun σ hσ => coordinate_away hw hp hn hv σ V)
  · rw [repeated hρ,zero_mul]
    exact Submodule.zero_mem _
termination_by level e ρ

theorem exterior_away (hw : s.Weights e) (hp : Seed e B (standardFlag e) v p)
    (hn : k + ∑ i, v i = N) (hv : ¬Vertical k v a.val)
    (U : Fin k → A → ℚ) (V : Fin k → B → ℚ) : exterior U V * p ∈ s.away a A B := by
  rw [exterior_sum,sum_mul]
  refine Submodule.sum_mem _ fun ρ _ => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (s.coordinate_away a hw hp hn hv ρ V)

theorem seed_away (ha : s.Complete A) (hw : s.Weights e)
    {F : Flag n A} (hp : Seed e B F v p)
    (hn : k + ∑ i, v i = N) (hv : ¬Vertical k v a.val)
    (U : Fin k → A → ℚ) (V : Fin k → B → ℚ) : exterior U V * p ∈ s.away a A B := by
  by_cases hz : p = 0
  · rw [hz,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨L,hL,h⟩ := standardize (B := B) e F
  obtain ⟨q,c,hq,rfl⟩ := h hp hz
  let U' := fun i => U i ᵥ* L⁻¹
  have he : translate L 1 (exterior U' V) = exterior U V := by
    funext X
    simp only [translate,exterior,Matrix.mul_one,← mulVec_mulVec,U',dotProduct_mulVec,
      vecMul_vecMul,Matrix.nonsing_inv_mul L (Matrix.isUnit_iff_isUnit_det L |>.mp hL),
      Matrix.one_mul]
  rw [mul_smul_comm,← he]
  exact Submodule.smul_mem _ c (s.stable_away a ha L 1 hL isUnit_one _
    (s.exterior_away a hw hq hn hv U' V))

theorem minor_away (ha : s.Complete A) (hw : s.Weights e) (hp : p ∈ Columns e B v)
    (hn : k + ∑ i, v i = N) (hv : ¬Vertical k v a.val)
    (U : Fin k → A → ℚ) (V : Fin k → B → ℚ) : exterior U V * p ∈ s.away a A B := by
  induction hp using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [mul_add]; exact Submodule.add_mem _ ih jh
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | mem f h =>
    obtain ⟨_,hf⟩ := h
    exact s.seed_away a ha hw hf hn hv U V

theorem strip_away (ha : s.Complete A) (hw : s.Weights e) (hp : p ∈ Columns e B v)
    (r : Height n) (hn : r.val+1 + ∑ i, v i = N) (hv : ¬Vertical (r.val+1) v a.val)
    (hq : q ∈ Columns e B (strip r)) : q * p ∈ s.away a A B := by
  induction hq using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [add_mul]; exact Submodule.add_mem _ ih jh
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  | mem f h =>
    obtain ⟨F,hf⟩ := h
    obtain ⟨V,rfl⟩ := seed_strip hf (r := r) rfl
    exact s.minor_away a ha hw hp hn hv (F ∘ pre r) V

theorem vertical_step (ha : s.Complete A) (hw : s.Weights e)
    (hb : Fintype.card A ≤ Fintype.card B) (hp : p ∈ Columns e B v)
    (r : Height n) (hn : r.val+1 + ∑ i, v i = N) (hq : q ∈ Columns e B (strip r)) :
    q * p ∈ Submodule.span ℚ {f | ∃ w, Vertical (r.val+1) v w ∧ f ∈ Columns e B w} := by
  have hr : Realized N (q*p) := by
    rw [← hn,← strip_size]
    exact (real_columns hq).mul (real_columns hp)
  refine Submodule.span_le.mpr ?_ (s.sum_entries ha (fun b => Vertical (r.val+1) v b.val)
    hr (fun b hv => s.strip_away b ha hw hp r hn hv hq))
  rintro f ⟨b,hb',hf⟩
  rw [← s.columns_eq b ha hw hb] at hf
  exact Submodule.subset_span ⟨b.val,hb',hf⟩

end System

theorem one_box {w : ShapeIndex n} (h : Vertical 1 v w) :
    ∃ j, w = plusBox v j := by
  obtain ⟨I,hI,rfl⟩ := h
  obtain ⟨j,rfl⟩ := card_eq_one.mp hI
  exact ⟨j, funext fun i => by simp [mark,plusBox]⟩

theorem one_omitted {w : ShapeIndex n} (h : Vertical (n+1) v w) :
    ∃ j, w = plusStrip v j := by
  obtain ⟨I,hI,rfl⟩ := h
  have hc : #(Iᶜ) = 1 := by simp [card_compl,hI,Row]
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  have he := congrArg (fun S : Finset (Row n) => Sᶜ) hj
  rw [compl_compl] at he
  refine ⟨j,funext fun i => ?_⟩
  by_cases hi : i = j <;> simp [he,mark,plusStrip,hi]

theorem pieri (s : ∀ N, System N (Label (n+2) N)) (ha : ∀ N, (s N).Complete A)
    (hw : ∀ N, (s N).Weights e) (hb : Fintype.card A ≤ Fintype.card B) :
    PieriSteps e B where
  box v q hq p hp := by
    refine Submodule.span_le.mpr ?_ ((s _).vertical_step (ha _) (hw _) hb hp 0 rfl hq)
    rintro f ⟨w,hw,hf⟩
    obtain ⟨j,rfl⟩ := one_box hw
    exact Submodule.subset_span ⟨j,hf⟩
  stripStep v q hq p hp := by
    refine Submodule.span_le.mpr ?_ ((s _).vertical_step (ha _) (hw _) hb hp (Fin.last n) rfl hq)
    rintro f ⟨w,hw,hf⟩
    obtain ⟨j,rfl⟩ := one_omitted hw
    exact Submodule.subset_span ⟨j,hf⟩

end OsculatingCongruences.Schur
