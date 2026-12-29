module
public import OsculatingCongruences.BinaryRealizationUnits

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

def write (N : ℕ) : Blocks N →ₗ[ℚ] Square N :=
  (Invariants N).subtype.comp (coordinates N).symm.toLinearMap

theorem write_read (Y : Square N) (hy : Fixed Orbit Y) : write N (read N Y) = Y :=
  congrArg Subtype.val ((coordinates N).symm_apply_apply ⟨Y,hy⟩)

theorem read_write (F : Blocks N) : read N (write N F) = F :=
  (coordinates N).apply_symm_apply F

theorem write_fixed (F : Blocks N) : Fixed Orbit (write N F) :=
  ((coordinates N).symm F).property

theorem write_mul (F G : Blocks N) : write N (F*G) = write N F * write N G := by
  have h := read_mul (write_fixed F) (write_fixed G)
  rw [read_write,read_write] at h
  rw [← h,write_read _ (fixed_mul (write_fixed F) (write_fixed G))]

theorem write_power (N : ℕ) (M : Base) : write N (block M) = power (Fin N) M := by
  rw [← read_power,write_read _ (power_fixed _ _)]

theorem unit_same (p : Shape N) (a b c : Index N p) :
    unitAt p a b * unitAt p b c = unitAt p a c := by
  funext q
  by_cases he : q = p
  · subst q; simp [unitAt,single_mul_single_same]
  simp [unitAt,he]

theorem unit_other (p : Shape N) (a b c d : Index N p) (h : b ≠ c) :
    unitAt p a b * unitAt p c d = 0 := by
  funext q
  by_cases he : q = p
  · subst q; simp [unitAt,single_mul_single_of_ne _ _ _ _ h]
  simp [unitAt,he]

theorem expand_blocks (F : Blocks N) :
    F = ∑ p, ∑ a, ∑ b, F p a b • unitAt p a b := by
  funext p
  rw [Finset.sum_apply,sum_eq_single_of_mem p (mem_univ _) (fun q _ h => ?_)]
  · simpa [unitAt,Matrix.smul_single] using matrix_eq_sum_single (F p)
  simp [unitAt,Ne.symm h]

def tr (p : Shape N) := trace (write N (unitAt p 0 0))

theorem trace_unit (p : Shape N) (a b : Index N p) :
    trace (write N (unitAt p a b)) = if a = b then tr p else 0 := by
  rw [← unit_same p a 0 b,write_mul,trace_mul_comm,← write_mul]
  by_cases h : a = b
  · subst b; simp [unit_same,tr]
  rw [unit_other _ _ _ _ _ (Ne.symm h),map_zero,trace_zero,ite_eq_right h]

theorem split_trace (F : Blocks N) :
    trace (write N F) = ∑ p, trace (F p) * tr p := by
  conv => lhs; rw [expand_blocks F]
  simp only [map_sum,trace_sum, map_smul,trace_smul,trace_unit,smul_eq_mul]
  simp [trace,Finset.sum_mul]

theorem trace_weight (k : ℕ) (_hk : 2*k ≤ N) :
    trace (write N (weight N k)) = N.choose k := by
  have ht (t : ℚ) : trace (power (Fin N) (torus t)) = (t+1)^N := by
    change (∑ x : Binary N, ∏ i, torus t (x i) (x i)) = _
    rw [← Fintype.prod_sum (fun (_ : Fin N) (a : Fin 2) => torus t a a)]
    simp [torus,Fin.sum_univ_two,add_comm]
  have h := Many.extract ((X+1)^N) (n := N)
    (by rw [natDegree_pow,← map_one (C : ℚ →+* ℚ[X]),natDegree_X_add_C,mul_one]) k
  rw [weight_eq,map_sum,Matrix.trace_sum]
  simpa [map_smul,write_power,trace_smul,ht,coeff_X_add_one_pow] using h

theorem weight_step (k : ℕ) (hk : 2*k ≤ N) (p : Shape N) :
    trace (weight N k p) = if p.val ≤ k then (1 : ℚ) else 0 := by
  simp only [weight,trace,diag_apply,diagonal_apply_eq]
  by_cases h : p.val ≤ k
  · let a : Index N p := ⟨k-p.val, by omega⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (mem_univ _) (fun b _ hb => ?_)]
    · simp [a,h]
    exact ite_eq_right (by intro he; apply hb; ext; dsimp [a]; omega)
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun a _ => ite_eq_right (by omega)

theorem trace_cut (k : ℕ) (hk : 2*k ≤ N) :
    ∑ p : Shape N, (if p.val ≤ k then (1 : ℚ) else 0) * tr p = N.choose k := by
  simp_rw [← weight_step k hk]
  rw [← split_trace,trace_weight k hk]

theorem trace_value (p : Shape N) : tr p = Two.mult N p.val := by
  have hp := p.isLt
  have hb : 2*p.val ≤ N := by omega
  have h := trace_cut p.val hb
  cases he : p.val with
  | zero =>
    rw [sum_eq_single_of_mem p (mem_univ _) (fun q _ hq => ?_)] at h
    · simpa [he,Two.mult] using h
    simp [show ¬ q.val ≤ p.val by intro hh; exact hq (Fin.ext (by omega))]
  | succ k =>
    have h' := trace_cut k (show 2*k ≤ N by omega)
    have hg := congrArg₂ (· - ·) h h'
    rw [← sum_sub_distrib,sum_eq_single_of_mem p (mem_univ _) (fun q _ hq => ?_)] at hg
    · have hm : N.choose k ≤ N.choose (k+1) := Nat.choose_le_succ_of_lt_half_left (by omega)
      simpa [he,Two.mult,Nat.cast_sub hm] using hg
    have hq' : q.val ≤ p.val ↔ q.val ≤ k := by
      have : q.val ≠ p.val := fun he => hq (Fin.ext he)
      omega
    simp [hq']

theorem trace_formula (F : Blocks N) :
    trace (write N F) = ∑ p, trace (F p) * (Two.mult N p.val : ℚ) := by
  simp only [split_trace,trace_value]

end OsculatingCongruences.Binary.Construction
