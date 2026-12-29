module

public import OsculatingCongruences.TwoFiniteLine

/-! A rational binary nilpotent chart and its exact rank. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Many Binary
variable {B ι : Type} [Fintype B] [Fintype ι] {s : ι → ℕ} {z r : ι → ℚ}
  {m K N T : ℕ} {R : Base} {M : Mat (Fin 2) B} {Z : ι → Mat (Fin 2) B}

def J : Base := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem J_det : (pencil 1 J).det = 1 := by
  simp [det_fin_two,pencil,J]

def bij : Fin 2 ≃ Many.Letter Empty where
  toFun i := if i = 0 then none else some none
  invFun i := if i = none then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with _|(_|e) <;> simp;cases e

theorem shear_rank (e : Two.Coordinates N) (φ : ℚ[X] →ₗ[ℚ] ℚ) {u : ℕ}
    (hl : ∀ n < u, φ (X^n) = 0) (hu : φ (X^u) = 1) :
    (applyTo (power (Fin N) (pencil 1 J)) φ).rank = binaryRank N u := by
  let g := (Equiv.refl (Fin N)).arrowCongr bij
  have hh (x y : Two.Binary N) :
      curve Empty (Fin N) (g x) (g y) = power (Fin N) (pencil 1 J) x y := by
    simp only [curve,power,Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    change line (bij (x i)) (bij (y i)) = pencil 1 J (x i) (y i)
    generalize x i = a
    generalize y i = b
    fin_cases a <;> fin_cases b <;> simp [line,bij,pencil,J]
  have he : applyTo (power (Fin N) (pencil 1 J)) φ =
      (applyTo (curve Empty (Fin N)) φ).submatrix g g := by
    ext x y
    simp [applyTo_apply,hh]
  have ht : (term Empty (Fin N) u).submatrix g g = binaryLayer N u := by
    ext x y
    change (curve Empty (Fin N) (g x) (g y)).coeff u = _
    rw [hh]
    have hd := Two.directional_eq N u 0 x y
    rw [← coeff_zero_eq_eval_zero] at hd
    rw [binaryLayer,Matrix.map_apply,← hd,Two.directional,Matrix.of_apply,power,Matrix.of_apply]
    refine congrArg (fun p : ℚ[X] => p.coeff u) (prod_congr rfl fun i _ => ?_)
    have hg (a b : Fin 2) :
        pencil 1 J a b = C (if a = b then 1 else 0) + C (Two.direction 0 a b)*X := by
      fin_cases a <;> fin_cases b <;> simp [Two.direction,pencil,J]
    exact hg _ _
  rw [he,Matrix.rank_submatrix,applyTo_rank_eq φ hl hu,← Matrix.rank_submatrix _ g g,ht,
    binary_rank e]

theorem shear_relation (hz : Function.Injective z) (hs : ∑ i, s i = N-2*m+2) :
    ∃ h : Relation s z (N-2*m) ((pencil 1 J).det^m),
      h.action = leading s hz (N-2*m+1) := by
  refine ⟨⟨leading s hz _,leading_weights _ _ _,fun q hq => ?_,?_⟩,rfl⟩
  · rw [J_det,one_pow,one_mul,leading_eq hz q (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨X^(N-2*m+1),by simp,?_⟩
  rw [leading_eq hz _ (by rw [natDegree_X_pow];omega)]
  simp

theorem nilpotent_chart (hn : ∀ c : ℚ, R ≠ c • (1 : Base)) (hh : R * R = 0) :
    ∃ P : Base, IsUnit P ∧ P * R = J * P := by
  obtain ⟨x,hx⟩ := nonscalar_pair hn
  let P : Base := Matrix.of ![x,x ᵥ* R]
  have hu : IsUnit P := mulVec_surjective_iff_isUnit.mp (LinearIndependent.mulVec_surjective hx)
  refine ⟨P,hu,?_⟩
  ext i j
  fin_cases i
  · change (x ᵥ* R) j = _
    simp [Matrix.mul_apply,J,P]
  change ((x ᵥ* R) ᵥ* R) j = _
  rw [vecMul_vecMul,hh,vecMul_zero]
  simp [Matrix.mul_apply,J]

theorem shear_chart (c : Chart Z) (hh : c.R * c.R = 0)
    (hs : ∑ i, s i = N-2*m+2) (d : Data N) (hi : Two.Interval N T m) :
    ∃ V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T,
      V.rank = binaryRank N (N-2*m+1) := by
  obtain ⟨P,hu,hP⟩ := nilpotent_chart c.nonscalar hh
  obtain ⟨h,he⟩ := shear_relation c.nodes hs
  let V := applyTo (power (Fin N) (pencil 1 J)) h.action
  let Q := P*c.M
  have ht := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hq : Q.rank = Fintype.card (Fin 2) := by
    simp [Q,rank_mul_eq_right_of_isUnit_det _ _ ht,c.full]
  have hz (i) : P⁻¹ * ((1+c.z i • J)*Q) = c.M + c.z i • (c.R*c.M) := by
    have hw : (1+c.z i • J)*P = P*(1+c.z i • c.R) := by
      simp [Matrix.add_mul,Matrix.mul_add,hP]
    rw [show Q = P*c.M from rfl,← Matrix.mul_assoc (1+c.z i • J),hw,Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ht,Matrix.one_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  refine ⟨power (Fin N) P⁻¹ * (V * power (Fin N) Q),
    ⟨?_,left_low _ (low_mul _ (h.low d hi))⟩,?_⟩
  · obtain ⟨w,hw⟩ := h.weights
    dsimp only [V]
    rw [applyTo_weights 1 J _ _ hw,Matrix.sum_mul,Matrix.mul_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul]
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem t.1
    rw [c.equation]
    apply jet_scale _ _ (c.scale _)
    have ha := left_jet P⁻¹ (jet_mul Q (layer_mem (Fin N) (1+c.z t.1 • J) J
      (Nat.le_sub_one_of_lt t.2.isLt)))
    rw [hz] at ha
    exact ha
  have hU : IsUnit (power (Fin N) P⁻¹) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨power (Fin N) P,by rw [← power_mul,Matrix.nonsing_inv_mul _ ht,power_one]⟩
  rw [rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    rank_mul_power hq]
  unfold V
  rw [he]
  apply shear_rank d.toCoordinates
  · intro j hj
    rw [leading_eq c.nodes _ (by rw [natDegree_X_pow];omega),coeff_X_pow]
    simp [hj.ne']
  rw [leading_eq c.nodes _ (by rw [natDegree_X_pow];omega)]
  simp

end OsculatingCongruences.TwoFinite
