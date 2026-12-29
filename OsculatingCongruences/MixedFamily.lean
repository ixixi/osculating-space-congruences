module

public import OsculatingCongruences.CriticalRate
public import OsculatingCongruences.WitnessBounds


/-! A conjugated family of square-zero pencils over the rationals. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Mixed
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Many
variable {D I Γ : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {T K : ℕ}

def left {R : Type} [CommRing R] (v : R) : Letter D → R
  | none => 1
  | some none => v
  | some (some _) => 0

def right {R : Type} [CommRing R] (v : R) : Letter D → R
  | none => -v
  | some none => 1
  | some (some _) => 0

def turn {R : Type} [CommRing R] (D : Type) (v : R) : Matrix (Letter D) (Letter D) R :=
  vecMulVec (left v) (right v)

omit [DecidableEq D] in
theorem turn_sq (D : Type) [Fintype D] (v : ℚ) : turn D v * turn D v = 0 := by
  have h : (right v : Letter D → ℚ) ⬝ᵥ left v = 0 := by
    simp [dotProduct,Fintype.sum_option,left,right]
  rw [turn,Matrix.vecMulVec_mul_vecMulVec,h,zero_smul,vecMulVec_zero]

theorem turn_rank (v : ℚ) : (turn D v).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  change 0 < Module.finrank ℚ (LinearMap.range (turn D v).mulVecLin)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨_,Pi.single (some none) 1,rfl⟩,fun h => ?_⟩
  have he := congrArg (fun w : LinearMap.range (turn D v).mulVecLin => w.val none) h
  simp [turn,vecMulVec_apply,left,right] at he

theorem turn_low [Fintype Γ] (e : Expansion D I (lowSpan Orbit T) T K Γ) (v : ℚ) :
    layer I 1 (turn D v) (K+1) ∈ lowSpan Orbit T := by
  obtain ⟨U,hu,h⟩ := conjugate_raise (turn D v) (turn_rank v) (turn_sq D v)
  have hv := low_mul U⁻¹ (left_low U (term_quantitative e).2.1)
  rw [term_layer,← left_layer,← layer_mul,Matrix.mul_one,← h,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one] at hv
  exact hv

def entry (a b : Letter D) : ℚ[X][X] :=
  C (C ((1 : Mat (Letter D) (Letter D)) a b)) + C (turn D X a b) * X

def family (D I : Type) [DecidableEq D] [Fintype I] :
    Matrix (Words D I) (Words D I) ℚ[X][X] :=
  power I (Matrix.of entry)

def witness (D I : Type) [DecidableEq D] [Fintype I] (u : ℕ) : Tensor I (Letter D) (Letter D) :=
  (family D I).map fun p => (p.coeff u).coeff u

omit [Fintype D] [DecidableEq I] in
theorem eval_entry (v : ℚ) (a b : Letter D) :
    (entry a b).map (evalRingHom v) = pencil 1 (turn D v) a b := by
  simp only [entry,pencil,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.map_C,Matrix.of_apply,turn,vecMulVec_apply]
  rcases a with _|(_|a) <;> rcases b with _|(_|b) <;> simp [left,right]

omit [Fintype D] [DecidableEq I] in
theorem eval_family (v : ℚ) (x y : Words D I) (u : ℕ) :
    ((family D I x y).coeff u).eval v = layer I 1 (turn D v) u x y := by
  change evalRingHom v _ = _
  rw [← Polynomial.coeff_map]
  simp only [family,layer,power,Matrix.of_apply,Matrix.map_apply,Polynomial.map_prod,eval_entry]

theorem witness_mem [Fintype Γ] (e : Expansion D I (lowSpan Orbit T) T K Γ) :
    witness D I (K+1) ∈ jet I 1 (K+1) ⊓ lowSpan Orbit T := by
  let f (x y : Words D I) := ((family D I x y).coeff (K+1)).natDegree
  let n := ∑ x, ∑ y, f x y
  have hd (x y : Words D I) : ((family D I x y).coeff (K+1)).natDegree ≤ n :=
    (single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (single_le_sum (f := fun a => ∑ b, f a b) (fun _ _ => Nat.zero_le _) (mem_univ x))
  have he : witness D I (K+1) = ∑ i : Fin (n+1),
      factor (K+1) i • layer I 1 (turn D (node i)) (K+1) := by
    ext x y
    simp only [witness, Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      ← eval_family]
    exact (extract _ (hd x y) _).symm
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ⟨layer_mem _ _ _ le_rfl,turn_low e _⟩

end OsculatingCongruences.Mixed
