module
public import OsculatingCongruences.MultiSupport

/-! Passing between global matrix functions and their chart polynomials. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart Witness MvPolynomial

variable {A B I α ι : Type} {n : ℕ}
variable {Z : ι → Matrix A B (Poly α)} {p q : Fun A B} {u v : ι → Poly α}

def Lift (Z : ι → Matrix A B (Poly α)) (p : Fun A B) (u : ι → Poly α) : Prop :=
  ∀ i x, eval x (u i) = p ((Z i).map (eval x))

theorem Lift.mul (hu : Lift Z p u) (hv : Lift Z q v) : Lift Z (p*q) (u*v) := by
  intro i x
  simp [hu i x,hv i x]

theorem Lift.one (Z : ι → Matrix A B (Poly α)) : Lift Z 1 1 := by intro i x; simp

theorem Lift.origin (h : Lift Z p u) (i : ι) :
    constantCoeff (u i) = p ((Z i).map constantCoeff) := by
  simpa [eval_zero] using h i 0

variable [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq I]

def applyPoly (φ : Matrix A B ℚ →ₗ[ℚ] ℚ) (P : Matrix A B (Poly α)) : Poly α :=
  ∑ i, ∑ j, φ (Matrix.single i j 1) • P i j

theorem apply_matrix (φ : Matrix A B ℚ →ₗ[ℚ] ℚ) (M : Matrix A B ℚ) :
    φ M = ∑ i, ∑ j, φ (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_single,smul_eq_mul,mul_one]

theorem Lift.apply_matrix (φ : Matrix A B ℚ →ₗ[ℚ] ℚ) :
    Lift Z φ (fun i => applyPoly φ (Z i)) := by
  intro i x
  rw [Multi.apply_matrix]
  simp [applyPoly,smul_eq_C_mul]

theorem Lift.pairing (φ : Mat I A B →ₗ[ℚ] ℚ) (hφ : ∀ X, φ (power I X) = p X)
    (hu : Lift Z p u) (y : ι → Functional α) (i : ι) :
    φ (represent I (Z i) (y i)) = y i (u i) := by
  have he : u i = applyPoly φ (power I (Z i)) := by
    apply MvPolynomial.funext
    intro x
    rw [hu i x,← hφ]
    have hx : power I ((Z i).map (eval x)) = (power I (Z i)).map (eval x) := by
      ext a b
      simp [power]
    rw [hx]
    exact (Lift.apply_matrix (Z := fun j => power I (Z j)) φ i x).symm
  rw [he,Multi.apply_matrix]
  simp [applyPoly,represent,power]

omit [DecidableEq A] [DecidableEq B] in
theorem minor_lift (Z : ι → Matrix A B (Poly α)) (F : Flag n A) (h : Height n)
    (V : Size h → B → ℚ) : ∃ u, Lift Z (minor F h V) u := by
  let Q (i : ι) (j k : Size h) : Poly α :=
    ∑ a, C (F (pre h j) a) * ∑ b, Z i a b * C (V k b)
  refine ⟨fun i => (Matrix.of (Q i)).det,fun i x => ?_⟩
  rw [RingHom.map_det,minor]
  congr 1
  ext j k
  simp [Q,mulVec,dotProduct]

omit [DecidableEq A] [DecidableEq B] in
theorem factors_lift (Z : ι → Matrix A B (Poly α)) {P : Height n → Fun A B → Prop}
    (hp : ∀ h f, P h f → independent h f) {l : List (Height n)} (h : Factors P l p) :
    ∃ u, Lift Z p u := by
  induction h with
  | one => exact ⟨1,Lift.one Z⟩
  | cons h _ ih =>
    obtain ⟨F,V,rfl⟩ := hp _ _ h
    obtain ⟨u,hu⟩ := minor_lift Z F _ V
    obtain ⟨v,hv⟩ := ih
    exact ⟨_,hu.mul hv⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem major_lift (Z : ι → Matrix A B (Poly α)) (e : A ≃ Row n) (V : Matrix B (Row n) ℚ)
    (c : ℕ) : ∃ u, Lift Z (major e V ^ c) u := by
  refine ⟨fun i => ((Z i * V.map MvPolynomial.C).submatrix e.symm id).det ^ c,fun i x => ?_⟩
  rw [map_pow,Pi.pow_apply,major,RingHom.map_det]
  congr 2
  ext a b
  simp [mul_apply]

omit [DecidableEq A] [DecidableEq B] in
theorem Test.lift (Z : ι → Matrix A B (Poly α)) {e : A ≃ Row n} {c : ℕ}
    {free mid : List (Height n)} (h : Test e c free mid p) : ∃ u, Lift Z p u := by
  obtain ⟨V,F,q,r,hq,hr,rfl⟩ := h
  obtain ⟨u,hu⟩ := major_lift Z e V c
  obtain ⟨v,hv⟩ := factors_lift Z (fun _ _ h => ⟨F,h⟩) hq
  obtain ⟨w,hw⟩ := factors_lift Z (fun _ _ h => h) hr
  exact ⟨_,hu.mul (hv.mul hw)⟩

end OsculatingCongruences.Jet.Multi
