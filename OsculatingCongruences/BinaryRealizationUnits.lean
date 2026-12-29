module
public import OsculatingCongruences.BinaryRealizationRead

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

def weight (N k : ℕ) : Blocks N := fun p =>
  diagonal (fun a => if p.val + a.val = k then 1 else 0)

theorem weight_eq (N k : ℕ) : weight N k =
    ∑ t : Fin (N+1), Many.factor k t • block (torus (Many.node t)) := by
  ext p a b
  have hp := p.isLt
  have ha : a.val < N-2*p.val+1 := a.isLt
  have h := Many.extract (X^(p.val+a.val)) (n := N)
    (by rw [natDegree_X_pow];omega) k
  simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,weight,torus_weight,
    diagonal_apply]
  by_cases he : a = b
  · subst b
    simpa [eval_pow,coeff_X_pow,eq_comm] using h.symm
  simp [he]

theorem weight_mem (N k : ℕ) : weight N k ∈ LinearMap.range (restrict N) := by
  rw [weight_eq]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (block_mem N _)

theorem slice (p : Shape N) (a : Index N p) :
    weight N (p.val + a.val) p = Matrix.single a a 1 := by
  ext c d
  simp [weight,diagonal_apply,single_apply,Fin.val_inj,ite_and]
  split_ifs <;> aesop

def L : Base := !![1,0;1,1]
def R : Base := !![1,1;0,1]

theorem lower_nonzero (p : Shape N) (a : Index N p) : block L p a 0 ≠ 0 := by
  have ha : a.val ≤ N-2*p.val := Nat.le_of_lt_succ a.isLt
  simpa [block,L,det_fin_two,add_comm (1 : ℚ[X]),coeff_X_add_one_pow] using
    (Nat.cast_ne_zero (R := ℚ)).mpr (Nat.choose_pos ha).ne'

theorem upper_nonzero (p : Shape N) (b : Index N p) : block R p 0 b ≠ 0 := by
  simp [block,R,det_fin_two,coeff_zero_eq_eval_zero]

theorem lift_units (p : Shape N) (h : unitAt p 0 0 ∈ LinearMap.range (restrict N))
    (a b : Index N p) : unitAt p a b ∈ LinearMap.range (restrict N) := by
  let α := block L p a 0 * block R p 0 b
  have hα : α ≠ 0 := mul_ne_zero (lower_nonzero p a) (upper_nonzero p b)
  have he : weight N (p.val+a.val) * block L * unitAt p 0 0 * block R *
      weight N (p.val+b.val) = α • unitAt p a b := by
    funext q
    by_cases hq : q = p
    · subst q
      simp only [Pi.mul_apply,unitAt,Pi.single_eq_same,Pi.smul_apply,slice]
      ext i j
      simp [Matrix.mul_apply,single_apply,ite_and,ite_mul,mul_ite,α]
      split_ifs <;> simp_all
    simp [unitAt,hq]
  have hv := closed_mul (closed_mul (closed_mul
    (closed_mul (weight_mem N (p.val+a.val)) (block_mem N L)) h)
    (block_mem N R)) (weight_mem N (p.val+b.val))
  rw [he] at hv
  simpa [smul_smul,hα] using (LinearMap.range (restrict N)).smul_mem α⁻¹ hv

theorem isolate (p : Shape N)
    (h : ∀ q : Shape N, q < p → ∀ F : Block N q, Pi.single q F ∈ LinearMap.range (restrict N)) :
    unitAt p 0 0 ∈ LinearMap.range (restrict N) := by
  let S := univ.filter (fun q => q < p)
  have he : unitAt p 0 0 = weight N p.val - ∑ q ∈ S, Pi.single q (weight N p.val q) := by
    funext q
    rw [Pi.sub_apply,Finset.sum_apply]
    by_cases hq : q < p
    · rw [sum_eq_single_of_mem q (by simp [S,hq]) (fun i _ hi => Pi.single_eq_of_ne hi.symm _)]
      simp [unitAt,hq.ne]
    rw [sum_eq_zero (fun i hi => Pi.single_eq_of_ne
      (show q ≠ i by intro e; subst i; simp [S,hq] at hi) _),sub_zero]
    by_cases he : q = p
    · subst q
      simpa [unitAt] using (slice p 0).symm
    have hgt : p.val < q.val := show p < q from lt_of_le_of_ne (le_of_not_gt hq) (Ne.symm he)
    ext a b
    simp [unitAt,he,weight,diagonal_apply,show q.val+a.val ≠ p.val by omega]
  rw [he]
  exact Submodule.sub_mem _ (weight_mem N _) (Submodule.sum_mem _ fun q hq =>
    h q (mem_filter.mp hq).2 _)

theorem single_mem (p : Shape N) (F : Block N p) :
    Pi.single p F ∈ LinearMap.range (restrict N) := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    have he : Pi.single p F = ∑ a, ∑ b, F a b • unitAt p a b := by
      funext q
      by_cases hq : q = p
      · subst q
        simpa [unitAt,Matrix.smul_single] using matrix_eq_sum_single F
      simp [unitAt,hq]
    rw [he]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (lift_units p (isolate p ih) a b)

theorem surjective (N : ℕ) : Function.Surjective (restrict N) := by
  intro F
  have he : F = ∑ p, Pi.single p (F p) := by
    funext q
    rw [Finset.sum_apply,sum_eq_single_of_mem q (mem_univ _) (fun p _ h => Pi.single_eq_of_ne h.symm _)]
    simp
  change F ∈ LinearMap.range (restrict N)
  rw [he]
  exact Submodule.sum_mem _ fun p _ => single_mem p _

def coordinates (N : ℕ) : Invariants N ≃ₗ[ℚ] Blocks N :=
  LinearEquiv.ofBijective (restrict N)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (dimension_bound N) (LinearMap.finrank_le_finrank_of_surjective
        (surjective N)))).mpr (surjective N),surjective N⟩

end OsculatingCongruences.Binary.Construction
