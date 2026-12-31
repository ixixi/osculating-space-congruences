module
public import OsculatingCongruences.SchurAbstract
public import OsculatingCongruences.ArithmeticPrecision
public import OsculatingCongruences.CriticalProjection

/-! Triangular products span the full commutant on rational words.
A pivot is allowed to vanish, by polynomial continuation in that entry. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.Word
open Matrix Finset Witness Polynomial
variable {d N : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev W (d N : ℕ) := Fin N → Fin d
abbrev V (d N : ℕ) := W d N → ℚ
abbrev End (d N : ℕ) := Matrix (W d N) (W d N) ℚ

def Up (M : Mat d) : Prop := ∀ i j, j < i → M i j = 0

theorem up_mul {M X : Mat d} (h : Up M) (g : Up X) : Up (M * X) := by
  intro i j hij
  rw [mul_apply]
  refine sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hk|hk
  · rw [h _ _ hk,zero_mul]
  · rw [g _ _ (hij.trans_le hk),mul_zero]

theorem up_unit {M : Mat d} (h : Up M) (hu : ∀ i, M i i ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_isUpperTriangular (M := M) (fun {i j} hij => h i j hij)]
  exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => hu i)

def Cleared (k : ℕ) (M : Mat d) : Prop :=
  ∀ j : Fin d, j.val < k → M j j ≠ 0 ∧ ∀ i, j < i → M i j = 0

theorem pivot (k : Fin d) (M : Mat d) (hc : Cleared k.val M) (hm : M k k ≠ 0) :
    ∃ L U : Mat d, Up Lᵀ ∧ IsUnit L ∧ Cleared (k.val+1) U ∧ M = L * U := by
  let c (i : Fin d) : ℚ := if k < i then M i k / M k k else 0
  let Y := vecMulVec c (Pi.single k 1)
  let L : Mat d := 1 + Y
  let U := (1 - Y) * M
  have hL : Up Lᵀ := by
    intro i j h
    simp only [L,Y,transpose_apply,Matrix.add_apply,one_apply_ne h.ne,zero_add,vecMulVec_apply,
      Pi.single_apply,c]
    split <;> split <;> first | omega | simp
  have hu : IsUnit L := by
    rw [← Matrix.isUnit_transpose]
    apply up_unit hL
    intro i
    by_cases hi : i = k
    · subst i; simp [L,Y,vecMulVec_apply,c]
    simp [L,Y,vecMulVec_apply,c,hi]
  have hU (i j) : U i j = M i j - c i * M k j := by
    simp [U,Y,Matrix.sub_mul,vecMulVec_mul,vecMulVec_apply,row_def]
  refine ⟨L,U,hL,hu,?_,?_⟩
  · intro j hj
    by_cases he : j = k
    · subst j
      refine ⟨by simp [hU,c,hm],fun i hi => ?_⟩
      rw [hU,show c i = M i k / M k k from ite_eq_left hi,div_mul_cancel₀ _ hm,sub_self]
    have hl : j < k := by omega
    obtain ⟨hj,h⟩ := hc j hl
    exact ⟨by simp [hU,h _ hl,hj],fun i hi => by simp [hU,h _ hl,h _ hi]⟩
  · have hY : Y * Y = 0 := by
      ext i j
      simp [Y,vecMulVec_mul,vecMulVec_apply,row_def,c]
    unfold U
    rw [← Matrix.mul_assoc]
    simp [L,Matrix.add_mul,Matrix.mul_sub,hY]

def triangular (d N : ℕ) : Set (End d N) :=
  {Q | ∃ L U : Mat d, Up Lᵀ ∧ IsUnit L ∧ Up U ∧ IsUnit U ∧ Q = power (Fin N) (L * U)}

theorem triangular_span {Q : End d N} (hf : Fixed Orbit Q) :
    Q ∈ Submodule.span ℚ (triangular d N) := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := Submodule.span ℚ (triangular d N)),Submodule.mem_dualCoannihilator]
  intro φ hφ
  apply Arithmetic.on_invariants φ _ _ hf
  let P (k : ℕ) := ∀ L M : Mat d, Up Lᵀ → IsUnit L → Cleared k M →
    φ (power (Fin N) (L * M)) = 0
  suffices h : P 0 by
    intro M
    simpa using h 1 M (by intro i j hj; simp [hj.ne]) isUnit_one
      (by intro j hj; omega)
  apply Nat.decreasingInduction' (P := P) _ (Nat.zero_le d)
  · intro L M hL hu hc
    have hm : Up M := fun i j h => (hc j j.isLt).2 i h
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span
      ⟨L,M,hL,hu,hm,up_unit hm (fun i => (hc i i.isLt).1),rfl⟩)
  intro k hk _ ih L M hL hu hc
  let a : Fin d := ⟨k,hk⟩
  let D : Mat d := Matrix.single a a 1
  let p := Critical.formPoly φ (power (Fin N) (pencil (L*M) (L*D)))
  have he (t : ℚ) : p.eval t = φ (power (Fin N) (L * (M+t • D))) := by
    rw [Critical.formPoly_eval,Critical.eval_pencil,Matrix.mul_add,Matrix.mul_smul]
  have hz : (X + C (M a a)) * p = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_add,eval_X,eval_C,eval_zero,he]
    by_cases ht : t + M a a = 0
    · rw [ht,zero_mul]
    have hp : Cleared a.val (M + t • D) := by
      intro j hj
      have hj' : j ≠ a := (show j < a from hj).ne
      simpa [D,Matrix.single_apply,hj',Ne.symm hj'] using hc j hj
    have hne : (M + t • D) a a ≠ 0 := by simpa [D,add_comm] using ht
    obtain ⟨R,U,hR,hr,hU,heq⟩ := pivot a _ hp hne
    rw [heq,← Matrix.mul_assoc,ih (L*R) U (by rw [transpose_mul]; exact up_mul hR hL)
      (hu.mul hr) hU,mul_zero]
  have hp := (mul_eq_zero.mp hz).resolve_left (X_add_C_ne_zero _)
  simpa [hp] using (he 0).symm

end OsculatingCongruences.Schur.Word
