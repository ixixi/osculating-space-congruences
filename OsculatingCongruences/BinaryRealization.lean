module
public import OsculatingCongruences.BinaryRealizationRank

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

theorem project_eval (P : ℚ[X][X][X]) (i : ℕ) (z v : ℚ) :
    ((projectY P i).eval (C z)).eval v =
      ((P.eval (C (C z))).eval (C v)).coeff i := by
  have h (Q : ℚ[X][X]) :
      (∑ b ∈ range (Q.natDegree+1), C ((Q.coeff b).coeff i) * X^b).eval v =
        (Q.eval (C v)).coeff i := by
    conv => rhs; rw [Q.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,finsetSum_coeff,← C_pow,coeff_mul_C]
  conv => rhs; rw [P.as_sum_range_C_mul_X_pow]
  simp only [projectY,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,← C_pow,
    finsetSum_coeff,coeff_mul_C]
  refine sum_congr rfl fun a _ => ?_
  simpa [eval_finsetSum] using congrArg (· * z^a) (h (P.coeff a))

def H (z v : ℚ) : Base := (Matrix.of shear).map ((evalRingHom v).comp (evalRingHom (C z)))

theorem H_det (z v : ℚ) : (H z v).det = 1 := by
  change (((evalRingHom v).comp (evalRingHom (C z))).mapMatrix (Matrix.of shear)).det = 1
  rw [← RingHom.map_det,shear_det,map_one]

theorem column_eval (p : Shape N) (a b : Index N p) (z v : ℚ) :
    ((projectY (column X (N-2*p.val-b.val) b.val) a.val).eval (C z)).eval v =
      block (H z v) p a b := by
  rw [project_eval,block,Matrix.of_apply,H_det,one_pow,one_mul]
  congr 1
  simp [column,affine,H,shear,direction]
  ring

theorem expand (x y : Binary N) :
    family N x y = ∑ p, ∑ a, ∑ b, C (C (units N p a b x y)) *
      projectY (column X (N-2*p.val-b.val) b.val) a.val := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℚ))).mono ?_
  rintro _ ⟨z,rfl⟩
  apply Polynomial.funext
  intro v
  have he := congrArg (fun A => A x y) (powers N (H z v))
  simp only [assemble,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  simp only [eval_finsetSum,eval_mul,eval_C,column_eval]
  simpa only [family,Matrix.of_apply,eval_prod,power,H,Matrix.map_apply,RingHom.comp_apply,
    coe_evalRingHom,mul_comm] using he

end OsculatingCongruences.Binary.Construction

namespace OsculatingCongruences.Binary
open Construction Two

/-- Square two-row coordinates over ℚ at every length, including zero. -/
def realization (N : ℕ) : Data N where
  unit := units N
  unitRank := units_rank
  rankSum F := by rw [assemble_write,write_rank]
  fixed _ _ _ := write_fixed _
  powers := powers N
  expand := expand

end OsculatingCongruences.Binary
