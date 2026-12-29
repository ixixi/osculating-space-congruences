module
public import OsculatingCongruences.JetBridge
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Independent column coordinates at each full-row-rank centre. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Module Rect Chart Witness MvPolynomial

variable {n : ℕ} {A B E I : Type} [Fintype B] [DecidableEq B]

abbrev Extra (n : ℕ) (B : Type) [Fintype B] := Fin (Fintype.card B - (n+2))
abbrev Col (n : ℕ) (E : Type) := Row n ⊕ E

variable [Fintype E] [DecidableEq E]

/-- An actual change of basis, allowing the local coordinates to be independent. -/
structure Change (e : A ≃ Row n) (M : Matrix A B ℚ) (E : Type) [Fintype E] [DecidableEq E] where
  U : Matrix B (Col n E) ℚ
  V : Matrix (Col n E) B ℚ
  uv : U * V = 1
  vu : V * U = 1
  norm : M * U = (center n E).submatrix e id

theorem change_exists [Fintype A] (e : A ≃ Row n) {M : Matrix A B ℚ}
    (hr : M.rank = Fintype.card A) : Nonempty (Change e M (Extra n B)) := by
  classical
  let v := M.row ∘ e.symm
  have hl : LinearIndependent ℚ M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (hr.symm.trans M.rank_eq_finrank_span_row)
  have h : LinearIndependent ℚ v := hl.comp _ e.symm.injective
  let b := Basis.sumExtend h
  let D := ↥(Basis.sumExtendIndex h)
  have he (i : Row n) : b (.inl i) = v i := by
    simp [b,Basis.sumExtend,Basis.reindex_apply,Basis.extend_apply_self]
    rfl
  have : Finite (Row n ⊕ D) := Module.Finite.finite_basis b
  have : Finite D := Finite.of_injective (Sum.inr : D → Row n ⊕ D) Sum.inr_injective
  let : Fintype D := Fintype.ofFinite D
  have hc := finrank_eq_card_basis b
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at hc
  change Fintype.card B = n + 2 + Fintype.card D at hc
  let f := Equiv.sumCongr (Equiv.refl (Row n)) (Fintype.equivFinOfCardEq
    (show Fintype.card D = Fintype.card B - (n+2) by omega))
  let V : Matrix (Col n (Extra n B)) B ℚ := of (b.reindex f)
  have hv : LinearIndependent ℚ V.row := (b.reindex f).linearIndependent
  obtain ⟨U,hu⟩ := mulVec_surjective_iff_exists_right_inverse.mp hv.mulVec_surjective
  have hk : Fintype.card (Col n (Extra n B)) = Fintype.card B := by
    rw [← Fintype.card_congr f,Fintype.card_sum,Fintype.card_fin]
    exact hc.symm
  refine ⟨U,V,(mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hk)).mp hu, hu, ?_⟩
  have hm (i : A) : V (.inl (e i)) = M i := by
    change (b.reindex f) (.inl (e i)) = _
    rw [Basis.reindex_apply, show f.symm (.inl (e i)) = .inl (e i) by rfl,he]
    simp [v]
    rfl
  ext i j
  have hi := congrArg (fun Q : Matrix _ _ ℚ => Q (.inl (e i)) j) hu
  simp only [mul_apply,hm,Matrix.one_apply] at hi
  cases j <;> simpa [mul_apply,center,eq_comm] using hi

variable {e : A ≃ Row n} {M : Matrix A B ℚ} (C' : Change e M E)

def Change.chart : Matrix A B (P n E) :=
  ((standard n E).submatrix e id) * C'.V.map MvPolynomial.C

theorem Change.origin : C'.chart.map constantCoeff = M := by
  have h : ((standard n E).submatrix e id).map constantCoeff =
      (center n E).submatrix e id := by
    ext i j
    cases j <;> simp [standard,center,at_center]
  rw [chart,Matrix.map_mul,h,← C'.norm,Matrix.mul_assoc]
  have he : (C'.V.map MvPolynomial.C).map (constantCoeff (σ := Letter n E)) = C'.V := by
    ext i j
    simp
  rw [he,C'.uv,Matrix.mul_one]

theorem Change.standard_at :
    (C'.chart * C'.U.map MvPolynomial.C).submatrix e.symm id = standard n E := by
  rw [chart,Matrix.mul_assoc,← Matrix.map_mul,C'.vu,Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
  ext i j : 1
  simp

variable [Fintype I] [DecidableEq I]

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem represented_mul (Z : Matrix A (Col n E) (P n E)) (y : Functional (Letter n E))
    (V : Matrix (Col n E) B ℚ) :
    represent I (Z * V.map MvPolynomial.C) y = represent I Z y * power I V := by
  ext i j
  change y (power I (Z * V.map MvPolynomial.C) i j) = _
  rw [power_mul,mul_apply,map_sum,mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [power,of_apply,map_apply,← map_prod,mul_comm _ (MvPolynomial.C _),
    ← smul_eq_C_mul,map_smul,smul_eq_mul,represent]
  exact mul_comm _ _

include C' in
theorem Change.represented {k : ℕ} {Y : Matrix (I → A) (I → B) ℚ}
    (hy : Y ∈ jet I M k) :
    ∃ y : Functional (Letter n E), OrderLE k y ∧ Y = represent I C'.chart y := by
  have h := jet_mul C'.U hy
  rw [C'.norm] at h
  obtain ⟨y,ho,he⟩ := Jet.represented (reindexed_model e E) h
  refine ⟨y,ho,?_⟩
  rw [chart,represented_mul,← he,Matrix.mul_assoc,← power_mul,C'.uv,power_one,Matrix.mul_one]

end OsculatingCongruences.Jet.Multi
