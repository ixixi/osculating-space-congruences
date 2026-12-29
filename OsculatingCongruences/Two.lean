module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Mixed coefficients on the binary symmetric-power blocks. -/

@[expose] public section

noncomputable section

namespace OsculatingCongruences.Two

open Polynomial

/-- The two-row multiplicity for the shape `(N-i,i)`. -/
def mult (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => N.choose (i+1) - N.choose i

/-- A finite bound on two adjacent multiplicities. -/
theorem mult_bound {N h : ℕ} (hm : 2*(h+1) ≤ N) :
    mult N (h+1) ≤ (N-2*h-1) * mult N h := by
  have h₁ : N.choose h ≤ (h+1) * mult N h := by
    cases h with
    | zero => simp [mult]
    | succ k =>
      have hp := Nat.choose_succ_right_eq N k
      have hq := Nat.mul_le_mul_left (N.choose k) (show k+1+1 ≤ N-k by omega)
      simp only [mult, Nat.mul_sub]
      apply Nat.le_sub_of_add_le
      nlinarith
  have h₂ := Nat.choose_succ_right_eq N h
  have he : N-h = (N-2*h-1) + (h+1) := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
  calc
    _ = (N-2*h-1) * N.choose h := by
      rw [mult, mul_comm, Nat.sub_mul, h₂, he, mul_add, Nat.add_sub_cancel, mul_comm]
    _ ≤ (N-2*h-1) * ((h+1) * mult N h) := Nat.mul_le_mul_left _ h₁
    _ = _ := by rw [mul_left_comm]

section Affine

variable {R : Type*} [CommRing R]

/-- Product of two affine powers in the auxiliary variable. -/
def affine (x p y q : R) (a b : ℕ) : R[X] :=
  (C x + C p * X)^a * (C y + C q * X)^b

theorem affine_degree (x p y q : R) (a b : ℕ) :
    (affine x p y q a b).natDegree ≤ a + b := by
  have hlin (s t : R) : (C s + C t * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le t X).trans natDegree_X_le)
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left a (hlin x p)))
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left b (hlin y q)))


theorem affine_top (x p y q : R) (a b : ℕ) :
    (affine x p y q a b).coeff (a+b) = p^a * q^b := by
  have ht (s t : R) (n : ℕ) : ((C s + C t * X)^n).natDegree ≤ n :=
    by simpa [affine] using affine_degree s t s t n 0
  have top (s t : R) (n : ℕ) : ((C s + C t * X)^n).coeff n = t^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : (C s + C t * X).natDegree ≤ 1 := by simpa using ht s t 1
      rw [pow_succ, coeff_mul_add_eq_of_natDegree_le (ht _ _ n) hh]
      simp [ih,pow_succ]
  exact (coeff_mul_add_eq_of_natDegree_le (ht x p a) (ht y q b)).trans
    (congrArg₂ _ (top x p a) (top y q b))

theorem affine_next (x p y q : R) (a b : ℕ) (h : 0 < a+b) :
    (affine x p y q a b).coeff (a+b-1) =
      a * x * p^(a-1) * q^b + b * y * p^a * q^(b-1) := by
  induction a with
  | zero =>
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero => simp [affine]
      | succ b =>
        have ht := affine_top x p y q 0 (b+1)
        specialize ih (by omega)
        simp only [affine, pow_zero, one_mul, Nat.add_sub_cancel,
          Nat.cast_zero, zero_mul, zero_add, mul_one] at ih ht ⊢
        rw [pow_succ _ (b+1), mul_add, ← mul_assoc, coeff_add, coeff_mul_C,
          coeff_mul_X, coeff_mul_C, ht, ih, pow_succ]
        push_cast
        ring
  | succ a ih =>
    by_cases hz : a+b=0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
      simp [affine]
    have hg : affine x p y q (a+1) b = affine x p y q a b * (C x + C p * X) := by
      unfold affine
      rw [pow_succ, mul_right_comm]
    rw [hg, show a+1+b-1 = a+b by omega, mul_add, ← mul_assoc, coeff_add, coeff_mul_C,
      affine_top, show a+b = a+b-1+1 by omega, coeff_mul_X, coeff_mul_C, ih (by omega)]
    cases a with
    | zero => simp; ring
    | succ a => simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring

theorem coeff_binomial (t : R) (n k : ℕ) :
    ((1 + C t * X)^n).coeff k = t^k * (n.choose k : R) := by
  rw [add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, one_pow, mul_one, mul_pow, ← C_eq_natCast, ← C_pow,
    coeff_mul_C, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  · intro _ _ h
    simp [h.symm]
  · simp only [not_lt, Finset.mem_range]
    intro h
    rw [Nat.choose_eq_zero_of_lt h]
    simp


private theorem coeff_mono (t c : R) (a b : ℕ) :
    (C c * (-X)^a * (1 + C t * X)^(a+b)).coeff (a+b) =
      c * (-1)^a * t^b * ((a+b).choose b : R) := by
  have e : C c * (-X)^a * (1 + C t * X)^(a+b) =
      C (c * (-1)^a) * (1 + C t * X)^(a+b) * X^a := by
    rw [map_mul, map_pow, map_neg, map_one, show (-X : R[X]) = (-1) * X by simp, mul_pow]
    ring
  rw [e, coeff_mul_X_pow', ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel_left, coeff_C_mul,
    coeff_binomial]
  ring

/-- The dehomogenized column of the binary symmetric power on the
    square-zero line. The outer variable is z and the inner one is v. -/
def column (t : R) (a b : ℕ) : R[X][X] :=
  affine 1 (-X * (1 + C t * X)) (C t) (1 + C t * X) a b

/-- The mixed coefficient acts on the monomial with exponents `a,b`. -/
theorem column_mixed (t : R) (a b : ℕ) (h : 0 < a+b) :
    (((column t a b).coeff (a+b-1)).coeff (a+b-1)) =
      (-1)^(a+1) * ((a : R) - b) * ((a+b).choose b : R) * t^b := by
  rw [column, affine_next _ _ _ _ _ _ h, coeff_add, mul_one, mul_pow, mul_pow]
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]
      have hc := coeff_mono t (((b: R)+1)*t) 0 b
      simp only [map_mul, map_add, map_one, map_natCast, pow_zero, mul_one,
        zero_add, Nat.choose_self, Nat.cast_one] at hc
      rw [hc, coeff_zero, Nat.choose_self, Nat.cast_one, pow_succ]
      ring
  | succ a =>
    have e : a+1+b-1 = a+b := by omega
    rw [e, Nat.add_sub_cancel, ← mul_assoc _ ((-X : R[X])^a), mul_assoc, ← pow_add]
    have hx : C ((a: R)+1) = (↑(a+1 : ℕ) : R[X]) := by simp
    have hx' := coeff_mono t ((a: R)+1) a b
    rw [hx] at hx'
    rw [hx']
    cases b with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, coeff_zero, add_zero, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, Nat.cast_add, sub_zero, pow_succ]
      ring
    | succ b =>
      have hy := coeff_mono t (((b:R)+1)*t) (a+1) b
      rw [map_mul, show C ((b: R)+1) = (↑(b+1 : ℕ) : R[X]) by simp] at hy
      rw [Nat.add_sub_cancel, ← mul_assoc _ ((-X : R[X])^(a+1)), mul_assoc _ _ ((1+C t*X)^b),
        ← pow_add, show a+(b+1) = a+1+b by omega, hy]
      have eq := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq (a+1+b) b)
      rw [Nat.add_sub_cancel] at eq
      rw [show a+1+(b+1) = a+1+b+1 by omega, Nat.choose_succ_succ]
      push_cast at eq ⊢
      simp only [pow_succ]
      linear_combination (-1:R)^a * t^b * t * eq

end Affine

/-- Extract the mixed coefficient on the binary symmetric power of order r. -/
def symMixed (r u : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℚ :=
  Matrix.of fun i j => (((column (X : ℚ[X]) (r-j) j).coeff u).coeff u).coeff i

/-- The eigenvalue on the monomial with y-exponent j. -/
def weight (r : ℕ) (j : Fin (r+1)) : ℚ :=
  (-1)^(r-j.val+1) * ((r:ℚ) - 2*j.val) * r.choose j.val

theorem symMixed_zero {r u : ℕ} (h : r < u) : symMixed r u = 0 := by
  ext i j
  have hs : r-j.val+j.val = r := Nat.sub_add_cancel (by omega)
  have ha : (column (X : ℚ[X]) (r-j.val) j.val).natDegree ≤ r-j.val+j.val :=
    affine_degree _ _ _ _ _ _
  rw [hs] at ha
  simp [symMixed, coeff_eq_zero_of_natDegree_lt (ha.trans_lt h)]

theorem symMixed_eq_diagonal {r : ℕ} (hr : 0 < r) :
    symMixed r (r-1) = Matrix.diagonal (weight r) := by
  ext i j
  have hj : j.val ≤ r := by omega
  have he := column_mixed (X : ℚ[X]) (r-j.val) j.val (by omega)
  rw [Nat.sub_add_cancel hj, Nat.cast_sub hj] at he
  have hc : (-1 : ℚ[X])^(r-j.val+1) * ((r:ℚ[X])-j.val-j.val) * r.choose j.val =
      C (weight r j) := by
    simp only [weight, map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, map_ofNat]
    ring
  rw [hc] at he
  simp only [symMixed, Matrix.of_apply, he, coeff_C_mul_X_pow, Matrix.diagonal_apply]
  by_cases hi : i = j
  · simp [hi]
  simp [hi, show i.val ≠ j.val from fun e => hi (Fin.ext e)]

theorem weight_zero_iff {r : ℕ} (j : Fin (r+1)) :
    weight r j = 0 ↔ r = 2 * j.val := by
  have hp : (r.choose j.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  simp only [weight, mul_eq_zero, hp, or_false, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
    false_and, false_or, sub_eq_zero]
  norm_cast

/-- At most one weight can vanish. -/
theorem symMixed_rank {r : ℕ} (hr : 0 < r) :
    r ≤ (symMixed r (r-1)).rank := by
  rw [symMixed_eq_diagonal hr, Matrix.rank_diagonal, Fintype.card_subtype]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (r+1) => weight r i ≠ 0)
  simp only [not_not, Finset.card_univ, Fintype.card_fin] at he
  have ho : (Finset.univ.filter fun i : Fin (r+1) => weight r i = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, weight_zero_iff] at hi hj
    exact Fin.ext (by omega)
  omega

/-- The first block below the threshold already has enough rank. -/
theorem mixed_bound {N h T : ℕ} (hm : 2*(h+1) ≤ N) (hT : T < mult N (h+1)) :
    T < (symMixed (N-2*h) (N-2*h-1)).rank * mult N h :=
  hT.trans_le ((mult_bound hm).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (symMixed_rank (by omega)))))

end OsculatingCongruences.Two
