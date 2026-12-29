module
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import OsculatingCongruences.Rate

/-! A uniform remainder bound, including rows of length zero. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate

theorem stirling (n : ℕ) (hn : 0 < n) :
    0 ≤ log n.factorial - (((n:ℝ)+1/2)*log n - n) ∧
    log n.factorial - (((n:ℝ)+1/2)*log n - n) ≤ 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq_formula (n+1)
  rw [log_mul (by norm_num) (by positivity),log_div (by positivity) (by positivity),log_exp] at h
  have hl := Stirling.log_stirlingSeq_bounded_by_constant n
  have hu : log (Stirling.stirlingSeq (n+1)) ≤ log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one,log_div (by positivity) (by positivity),log_exp,
    log_sqrt (by norm_num)] at hu
  constructor <;> linarith

def divg (x y : ℝ) := x*log (x/y)-x+y

theorem divergence {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (√x-√y)^2 ≤ divg x y ∧ divg x y ≤ (x-y)^2 / y := by
  constructor
  · have hh := log_le_sub_one_of_pos (show 0 < √y / √x by positivity)
    rw [log_div (by positivity) (by positivity), log_sqrt hy.le,log_sqrt hx.le] at hh
    have he : x*(√y/√x) = √x*√y := by
      field_simp
      nlinarith [sq_sqrt hx.le]
    unfold divg
    rw [log_div hx.ne' hy.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hh hx.le,he,sq_sqrt hx.le,sq_sqrt hy.le]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  calc
    divg x y ≤ x*(x/y-1)-x+y := by unfold divg; linarith
    _ = _ := by field_simp; ring

def residual (N n : ℕ) (s : ℝ) :=
  log n.factorial - (((n:ℝ)+1/2)*log (N*s) - N*s)

def shift (N n : ℕ) (s : ℝ) := ((n:ℝ)+1-N*s)/√N

theorem residual_est {N n : ℕ} {s : ℝ} (hN : 0 < N) (hn : n+1 ≤ 2*N)
    (hs : 0 < s) (hs' : s ≤ 1) :
    (shift N n s)^2 / 8 - 1/s ≤ residual N n s ∧
    residual N n s ≤ 2 + 2*((shift N n s)^2/s) := by
  let x := (n:ℝ)+1
  let y := (N:ℝ)*s
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have hx' : x ≤ 2*N := by unfold x; exact_mod_cast hn
  have hy' : y ≤ N := mul_le_of_le_one_right hn'.le hs'
  obtain ⟨hl,hu⟩ := stirling (n+1) (by omega)
  rw [Nat.factorial_succ,Nat.cast_mul, log_mul (by positivity) (by positivity),
    Nat.cast_add,Nat.cast_one] at hl hu
  have e : shift N n s ^ 2 = (x-y)^2 / N := by
    unfold shift
    rw [div_pow,sq_sqrt hn'.le]
  rw [e]
  have h1 : (x-y)^2 / N ≤ 8*divg x y := by
    have he : (x-y)^2 = (√x-√y)^2 * (√x+√y)^2 := by
      rw [←mul_pow,mul_comm (√x-√y), ←sq_sub_sq, sq_sqrt hx.le,sq_sqrt hy.le]
    rw [he,div_le_iff₀ hn']
    have hh : (√x+√y)^2 ≤ 8*(N:ℝ) := by
      nlinarith [sq_nonneg (√x-√y),sq_sqrt hx.le,sq_sqrt hy.le]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (√x-√y)),
      mul_le_mul_of_nonneg_right (divergence hx hy).1 hn'.le]
  have h2 : x/y ≤ 2/s := by
    rw [div_le_div_iff₀ hy hs]
    unfold y
    nlinarith
  have ll := (log_le_sub_one_of_pos (div_pos hx hy)).trans (sub_le_sub_right h2 1)
  rw [log_div hx.ne' hy.ne'] at ll
  have ld : 1 ≤ x := by unfold x; simp
  have hh : y/x ≤ 2*divg x y + 2 := by
    apply (div_le_iff₀ hx).mpr
    have h3 := (divergence hx hy).1
    have h4 : y ≤ 2*(√x-√y)^2 + 2*x := by
      nlinarith [sq_nonneg (2*√x-√y),sq_sqrt hx.le,sq_sqrt hy.le]
    nlinarith
  have hh' := (log_le_sub_one_of_pos (div_pos hy hx)).trans (sub_le_sub_right hh 1)
  rw [log_div hy.ne' hx.ne'] at hh'
  have h3 : log y - log x ≤ 2 * ((x-y)^2 / y) + 1 := by
    linarith [(divergence hx hy).2]
  have e' : (x-y)^2 / y = (x-y)^2 / N / s := by unfold y; field_simp
  have h4 := (divergence hx hy).2
  rw [e'] at h4 h3
  unfold divg at h1 h4
  rw [log_div hx.ne' hy.ne'] at h1 h4
  rw [show 2/s = 2*(1/s) by ring] at ll
  unfold residual
  unfold x y at *
  constructor <;> linarith

end OsculatingCongruences.Jet.Cost
