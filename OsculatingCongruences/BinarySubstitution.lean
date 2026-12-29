module
public import OsculatingCongruences.BinaryData

/-! Change of variables in two homogeneous coordinates. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Polynomial Finset Two

variable {N : ℕ}

def substitute (s : ℕ) (P U V : ℚ[X]) :=
  ∑ i ∈ range (s+1), U^(s-i) * V^i * C (P.coeff i)

theorem substitute_step (s : ℕ) (P U V : ℚ[X]) (hp : P.natDegree ≤ s) (u v : ℚ) :
    substitute (s+1) (P*(C u + C v*X)) U V =
      substitute s P U V * (U*C u + V*C v) := by
  simp only [substitute,mul_add,← mul_assoc P,coeff_add,map_add,sum_add_distrib,
    sum_mul]
  congr 1
  · rw [sum_range_succ _ (s+1),coeff_mul_C,coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le hp)]
    simp only [zero_mul,map_zero,mul_zero,add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_mul_C,map_mul,show s+1-i=s-i+1 by have := mem_range.mp hi;omega,pow_succ]
    ring
  · rw [sum_range_succ' _ (s+1),coeff_mul_X_zero]
    simp only [map_zero,mul_zero,add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_mul_X,coeff_mul_C,map_mul,Nat.add_sub_add_right,pow_succ]
    ring

theorem substitute_affine (a b : ℕ) (U V : ℚ[X]) (x p y q : ℚ) :
    substitute (a+b) (affine x p y q a b) U V =
    (U*C x + V*C p)^a * (U*C y + V*C q)^b := by
  induction b with
  | zero =>
    induction a with
    | zero => simp [substitute,affine]
    | succ a ih =>
      simp only [Nat.add_zero,affine,pow_zero,mul_one] at ih ⊢
      have h : ((C x + C p*X)^a).natDegree ≤ a := by
        simpa [affine] using affine_degree x p y q a 0
      rw [pow_succ,substitute_step a _ _ _ h,ih,pow_succ]
  | succ b ih =>
    have h := affine_degree x p y q a b
    rw [show affine x p y q a (b+1) = affine x p y q a b * (C y + C q * X)
      by simp [affine,pow_succ,mul_assoc],← Nat.add_assoc,substitute_step _ _ _ _ h,
      ih,pow_succ _ b,mul_assoc]

def columnLinear (M : Base) (i : Fin 2) : ℚ[X] := C (M 0 i) + C (M 1 i)*X

theorem columnLinear_mul (M L : Base) (i : Fin 2) :
    columnLinear M 0 * C (L 0 i) + columnLinear M 1 * C (L 1 i) =
      columnLinear (M*L) i := by
  simp only [columnLinear,mul_apply,Fin.sum_univ_two,map_add,map_mul]
  ring

theorem substitute_column (M L : Base) (s b : ℕ) (hb : b ≤ s) :
    substitute s (columnLinear L 0 ^ (s-b) * columnLinear L 1 ^ b)
      (columnLinear M 0) (columnLinear M 1) =
      columnLinear (M*L) 0 ^ (s-b) * columnLinear (M*L) 1 ^ b := by
  have h := substitute_affine (s-b) b (columnLinear M 0) (columnLinear M 1)
    (L 0 0) (L 1 0) (L 0 1) (L 1 1)
  rw [Nat.sub_add_cancel hb,columnLinear_mul,columnLinear_mul] at h
  exact h

theorem block_mul (M L : Base) (p : Shape N) : block (M*L) p = block M p * block L p := by
  ext a b
  let s := N-2*p.val
  have h := substitute_column M L s b.val (Nat.le_of_lt_succ b.isLt)
  rw [substitute,← Fin.sum_univ_eq_sum_range] at h
  change (M*L).det^p.val *
    (columnLinear (M*L) 0 ^ (s-b.val) * columnLinear (M*L) 1 ^ b.val).coeff a.val = _
  rw [← h,finsetSum_coeff,Finset.mul_sum,mul_apply,det_mul,mul_pow]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff_mul_C,block,of_apply,columnLinear,s]
  ring

end OsculatingCongruences.Binary
