module

public import OsculatingCongruences.TwoFiniteShear
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Rank and Hermite functional after a characteristic-zero scalar extension. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary
variable {F A ι : Type} [Field F] [CharZero F] [Fintype A] [DecidableEq A] [Fintype ι]
  {s : ι → ℕ} {z : ι → ℚ} {m K N T : ℕ} {R : Base} {g : ℚ[X]}

omit [DecidableEq A] in
theorem rank_lift (F : Type) [Field F] [CharZero F] (Y : Mat A A) :
    (Y.map (Rat.castHom F)).rank = Y.rank := by
  refine le_antisymm ?_ (Descent.rank_extension F Y)
  obtain ⟨r,c,h⟩ := existsRankMinor (Y.map (Rat.castHom F))
  apply minorLeRank Y (r := r) (c := c)
  change ((Rat.castHom F).mapMatrix (Y.submatrix r c)).det ≠ 0 at h
  rw [← RingHom.map_det] at h
  exact fun he => h (by rw [he,map_zero])

def extend (F : Type) [Field F] [CharZero F] (h : Relation s z K g) : F[X] →ₗ[F] F :=
  ∑ t : Slot s, (h.weights.choose t : F) •
    ((lcoeff F t.2.val).comp (taylor (z t.1 : F)))

theorem extend_eq (h : Relation s z K g) (p : ℚ[X]) :
    extend F h (p.map (Rat.castHom F)) = (h.action p : F) := by
  rw [h.weights.choose_spec p]
  simp only [extend,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
    lcoeff_apply,data_apply,Rat.cast_sum,Rat.cast_mul]
  exact sum_congr rfl fun t _ => congrArg ((h.weights.choose t : F) * ·)
    (by
      have hh := Polynomial.map_taylor p (z t.1) (Rat.castHom F)
      exact (congrArg (fun q : F[X] => q.coeff t.2.val) hh.symm).trans
        (Polynomial.coeff_map _ _))

theorem extend_vanishes (h : Relation s z K g) (p : F[X]) (hp : p.natDegree ≤ K) :
    extend F h (g.map (Rat.castHom F) * p) = 0 := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),Finset.mul_sum,map_sum]
  refine sum_eq_zero fun i hi => ?_
  have hh := h.vanishes (X^i) (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi))
  have he := extend_eq (F := F) h (g*X^i)
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hh,Rat.cast_zero] at he
  rw [mul_left_comm,← Polynomial.smul_eq_C_mul,map_smul,he,smul_zero]

theorem extend_root (h : Relation s z K g) (p : F[X])
    (hp : ∀ i, (X - C (z i : F))^s i ∣ p) : extend F h p = 0 := by
  rw [extend,LinearMap.sum_apply]
  refine sum_eq_zero fun t _ => ?_
  have hh := X_pow_dvd_iff.mp (X_sub_C_pow_dvd_iff.mp (hp t.1)) _ t.2.isLt
  rw [LinearMap.smul_apply,LinearMap.comp_apply,lcoeff_apply,taylor_apply,hh,smul_zero]

omit [Fintype A] in
theorem power_one_field (F : Type) [Field F] (N : ℕ) :
    power (Fin N) (1 : Matrix A A F) = 1 := by
  ext x y
  by_cases he : x = y
  · subst y
    simp [power]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  simp only [power,Matrix.of_apply,Matrix.one_apply_ne he]
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

omit [CharZero F] in
theorem power_unit {U : Matrix A A F} (h : IsUnit U) (N : ℕ) :
    IsUnit (power (Fin N) U) := by
  obtain ⟨V,hv⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr ⟨power (Fin N) V,by rw [← power_mul,hv,power_one_field]⟩

def matAct (P : Matrix A A F[X]) (φ : F[X] →ₗ[F] F) : Matrix A A F := P.map φ

omit [DecidableEq A] [CharZero F] in
theorem mat_left (P : Matrix A A F[X]) (Q : Matrix A A F) (φ : F[X] →ₗ[F] F) :
    matAct (Q.map C * P) φ = Q * matAct P φ := by
  ext i j
  simp only [matAct,Matrix.map_apply,Matrix.mul_apply,map_sum,← Polynomial.smul_eq_C_mul,
    map_smul,smul_eq_mul]

omit [DecidableEq A] [CharZero F] in
theorem mat_right (P : Matrix A A F[X]) (Q : Matrix A A F) (φ : F[X] →ₗ[F] F) :
    matAct (P * Q.map C) φ = matAct P φ * Q := by
  ext i j
  simp only [matAct,Matrix.map_apply,Matrix.mul_apply,map_sum]
  exact sum_congr rfl fun k _ => by
    rw [mul_comm _ (C _),← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]

omit [CharZero F] in
theorem rank_switch (P D : Matrix A A F[X]) {Q : Matrix A A F}
    (hu : IsUnit Q) (he : Q.map C * P = D * Q.map C) (φ : F[X] →ₗ[F] F) (N : ℕ) :
    (matAct (power (Fin N) P) φ).rank = (matAct (power (Fin N) D) φ).rank := by
  have h := congrArg (power (Fin N)) he
  have hp : power (Fin N) (Q.map C) = (power (Fin N) Q).map C := by
    ext x y
    simp [power]
  rw [power_mul,power_mul,hp] at h
  have hh := congrArg (fun Y => (matAct Y φ).rank) h
  have hm := (Matrix.isUnit_iff_isUnit_det _).mp (power_unit hu N)
  simpa only [mat_left,mat_right,rank_mul_eq_left_of_isUnit_det _ _ hm,
    rank_mul_eq_right_of_isUnit_det _ _ hm] using hh

theorem rank_extend (F : Type) [Field F] [CharZero F] (R : Base)
    (h : Relation s z K g) (N : ℕ) :
    (applyTo (power (Fin N) (pencil 1 R)) h.action).rank =
    (matAct (power (Fin N) ((pencil 1 R).map (Polynomial.map (Rat.castHom F))))
      (extend F h)).rank := by
  rw [← rank_lift F]
  congr 1
  ext x y
  simp only [matAct,Matrix.map_apply,power,Matrix.of_apply,applyTo_apply,
    ← Polynomial.map_prod,extend_eq]
  rfl

end OsculatingCongruences.TwoFinite
