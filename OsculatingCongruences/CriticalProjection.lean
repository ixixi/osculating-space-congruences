module

public import OsculatingCongruences.CriticalShear
public import Mathlib.LinearAlgebra.Projection

/-! Removing all transverse directions by contraction in a single position. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset Matrix Witness

abbrev Mat (A B : Type) := Matrix A B ℚ
abbrev Tensor (I A B : Type) := Mat (I → A) (I → B)
abbrev Form (A B : Type) := Mat A B →ₗ[ℚ] ℚ

variable {A B I : Type} {k : ℕ}

section Evaluations

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem form_apply (φ : Form A B) (V : Mat A B) :
    φ V = ∑ a, ∑ b, φ (single a b 1) * V a b := by
  conv => lhs; rw [matrix_eq_sum_single V, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def formPoly (φ : Form A B) (W : Matrix A B ℚ[X]) : ℚ[X] :=
  ∑ a, ∑ b, C (φ (single a b 1)) * W a b

theorem formPoly_eval (φ : Form A B) (W : Matrix A B ℚ[X]) (z : ℚ) :
    eval z (formPoly φ W) = φ (W.map (eval z)) := by
  rw [form_apply]
  simp only [formPoly, eval_finsetSum, eval_mul, eval_C, Matrix.map_apply]

theorem formPoly_coeff (φ : Form A B) (W : Matrix A B ℚ[X]) (n : ℕ) :
    (formPoly φ W).coeff n = φ (W.map (fun p => p.coeff n)) := by
  rw [form_apply]
  simp only [formPoly, finsetSum_coeff, coeff_C_mul, Matrix.map_apply]

variable [Fintype I] [DecidableEq I]

/-- A linear extension to word matrices of a product of N linear forms. -/
def productForm (f : I → Form A B) : Form (I → A) (I → B) :=
  ∑ w : I → A × B, (∏ i, f i (single (w i).1 (w i).2 1)) •
    Matrix.entryLinearMap ℚ ℚ (fun i => (w i).1) (fun i => (w i).2)

theorem productForm_power (f : I → Form A B) (M : Mat A B) :
    productForm f (power I M) = ∏ i, f i M := by
  have hm (i : I) : f i M = ∑ p : A × B, f i (single p.1 p.2 1) * M p.1 p.2 := by
    rw [form_apply, Fintype.sum_prod_type]
  simp only [hm, Fintype.prod_sum, productForm, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Matrix.entryLinearMap_apply, power, of_apply,
    Finset.prod_mul_distrib]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq I] in
theorem eval_pencil (M E : Mat A B) (z : ℚ) :
    (power I (pencil M E)).map (eval z) = power I (M + z • E) := by
  ext x y
  simp only [power, pencil, of_apply, Matrix.map_apply, eval_prod, eval_add, eval_mul, eval_C,
    eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact prod_congr rfl (fun _ _ => by ring)

/-- Restrict any test to any affine pencil before evaluating a jet. -/
theorem test_layer {φ : Form (I → A) (I → B)} {M E : Mat A B} {p : ℚ[X]}
    (h : ∀ z : ℚ, φ (power I (M + z • E)) = p.eval z) (n : ℕ) :
    φ (layer I M E n) = p.coeff n := by
  have he : formPoly φ (power I (pencil M E)) = p := by
    apply Polynomial.funext
    intro z
    rw [formPoly_eval, eval_pencil, h]
  rw [← he, formPoly_coeff]
  rfl

theorem jet_ext {M : Mat A B} {Y : Tensor I A B} (hy : Y ∈ jet I M k)
    {φ ψ : Form (I → A) (I → B)} (h : ∀ Z, φ (power I Z) = ψ (power I Z)) :
    φ Y = ψ Y := by
  induction hy using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨l,_,E,rfl⟩ := hy
    apply test_layer (p := formPoly ψ (power I (pencil M E))) (n := l) (φ := φ) (M := M) (E := E)
      (fun z => by rw [formPoly_eval, eval_pencil, h]) |>.trans
    exact formPoly_coeff _ _ _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

/-- Contractions vanishing in any one matrix position. -/
def Supported (U : Submodule ℚ (Mat A B)) (Y : Tensor I A B) : Prop :=
  ∀ (f : I → Form A B) (φ : Form (I → A) (I → B)),
    (∀ M, φ (power I M) = ∏ j, f j M) → (∃ j, ∀ M ∈ U, f j M = 0) → φ Y = 0

def induce (I : Type) [Fintype I] [DecidableEq I] (P : Mat A B →ₗ[ℚ] Mat A B) :
    Tensor I A B →ₗ[ℚ] Tensor I A B where
  toFun Y := of fun x y =>
    productForm (fun j => (Matrix.entryLinearMap ℚ ℚ (x j) (y j)).comp P) Y
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem induce_power (P : Mat A B →ₗ[ℚ] Mat A B) (M : Mat A B) :
    induce I P (power I M) = power I (P M) := by
  ext x y
  simp only [induce, LinearMap.coe_mk, AddHom.coe_mk, of_apply, productForm_power]
  rfl

theorem induce_layer (P : Mat A B →ₗ[ℚ] Mat A B) (M E : Mat A B) (n : ℕ) :
    induce I P (layer I M E n) = layer I (P M) (P E) n := by
  ext x y
  let φ := (Matrix.entryLinearMap ℚ ℚ x y).comp (induce I P)
  apply test_layer (φ := φ) (p := power I (pencil (P M) (P E)) x y) (M := M) (E := E)
  intro z
  simp only [φ, LinearMap.comp_apply, induce_power, map_add, map_smul, Matrix.entryLinearMap_apply]
  exact congrArg (fun V => V x y) (eval_pencil (I := I) (P M) (P E) z).symm

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem product_update (f g : I → Form A B) (j : I) (h : ∀ i, i ≠ j → f i = g i)
    (M : Mat A B) :
    (∏ i, f i M) - ∏ i, g i M = ∏ i, (if i = j then f i - g i else f i) M := by
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ (fun i => g i M) (mem_univ j),
    ← mul_prod_erase univ (fun i => (if i = j then f i - g i else f i) M) (mem_univ j)]
  have he : ∏ i ∈ univ.erase j, g i M = ∏ i ∈ univ.erase j, f i M :=
    prod_congr rfl (fun i hi => by rw [h i (mem_erase.mp hi).1])
  rw [he, ← sub_mul, ite_eq_left rfl, LinearMap.sub_apply]
  exact congrArg ((f j M - g j M) * ·) (prod_congr rfl fun i hi => by
    rw [ite_eq_right (mem_erase.mp hi).1])

theorem Supported.same {U : Submodule ℚ (Mat A B)} {Y : Tensor I A B} (hY : Supported U Y)
    (f g : I → Form A B) (h : ∀ i, ∀ M ∈ U, f i M = g i M) :
    productForm f Y = productForm g Y := by
  suffices ∀ S : Finset I, (∀ i ∉ S, f i = g i) → productForm f Y = productForm g Y from
    this univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing g with
  | empty => intro h; rw [show f = g from funext (fun i => h i (by simp))]
  | @insert j S hj ih =>
    intro he
    let w (i : I) := if i = j then f i else g i
    have hw (i : I) : ∀ M ∈ U, f i M = w i M := by
      intro M hm
      unfold w
      split
      · rfl
      exact h i M hm
    rw [ih w hw (fun i hi => by
      by_cases hij : i = j
      · simp [w,hij]
      simp [w,hij,he i (by simp [hij,hi])])]
    apply sub_eq_zero.mp
    exact hY (fun i => if i = j then w i - g i else w i) (productForm w - productForm g)
      (fun M => by rw [LinearMap.sub_apply,productForm_power,productForm_power]
                   exact product_update w g j (fun i hij => ite_eq_right hij) M)
      ⟨j, fun M hm => by simp [w,h j M hm]⟩

theorem Supported.fixed {U : Submodule ℚ (Mat A B)} {Y : Tensor I A B} {M : Mat A B}
    (hY : Supported U Y) (hy : Y ∈ jet I M k) (P : Mat A B →ₗ[ℚ] Mat A B)
    (hP : ∀ Z ∈ U, P Z = Z) : induce I P Y = Y := by
  ext x y
  let g (j : I) : Form A B := Matrix.entryLinearMap ℚ ℚ (x j) (y j)
  exact (hY.same (fun j => (g j).comp P) g
    (fun j Z hz => by rw [LinearMap.comp_apply,hP Z hz])).trans
      (jet_ext hy (φ := productForm g) (ψ := Matrix.entryLinearMap ℚ ℚ x y)
        (fun Z => productForm_power g Z))

end Evaluations
end OsculatingCongruences.Critical
