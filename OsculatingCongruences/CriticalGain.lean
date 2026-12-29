module

public import OsculatingCongruences.CriticalNormal
public import Mathlib.Algebra.Algebra.Operations

/-! Multiplication by spaces of univariate minors. Only jets at one point matter. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset
open scoped Pointwise

abbrev SeriesSpace := Submodule ℚ ℚ[X]

/-- A full interval of powers multiplied by a unit at the distinguished point. -/
def Interval (S : SeriesSpace) (m : ℕ) : Prop :=
  ∃ g : ℚ[X], g.coeff 0 ≠ 0 ∧ ∀ j ≤ m, g * X^j ∈ S

/-- One minor is nonzero at the point and a second has a simple zero there. -/
def Simple (S : SeriesSpace) (h : ℕ) : Prop :=
  (∃ p ∈ S, p.natDegree ≤ h ∧ p.coeff 0 ≠ 0) ∧
  (∃ q ∈ S, q.natDegree ≤ h ∧ q.coeff 0 = 0 ∧ q.coeff 1 ≠ 0)

/-- A further minor or linear combination with a double zero. -/
def Double (S : SeriesSpace) (h : ℕ) : Prop :=
  Simple S h ∧ ∃ q ∈ S, q.natDegree ≤ h ∧ q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ q.coeff 2 ≠ 0

variable {S T : SeriesSpace} {m h : ℕ} {g p q : ℚ[X]}

theorem divX_le (hp : p.natDegree ≤ h) (hm : h ≤ m+1) : p.divX.natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem interval_mem (hg : ∀ j ≤ m, g * X^j ∈ S) (hp : p.natDegree ≤ m) :
    g*p ∈ S := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  refine S.sum_mem fun i hi => ?_
  rw [mul_left_comm,← Polynomial.smul_eq_C_mul]
  exact S.smul_mem _ (hg i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem Interval.mono (hs : Interval S m) (hst : S ≤ T) : Interval T m := by
  obtain ⟨g,hg,h⟩ := hs
  exact ⟨g,hg,fun j hj => hst (h j hj)⟩

theorem Interval.unit_mul (hs : Interval S m) (hp : p ∈ T) (hp0 : p.coeff 0 ≠ 0) :
    Interval (S*T) m := by
  obtain ⟨g,hg,h⟩ := hs
  refine ⟨g*p,by rw [mul_coeff_zero]; exact mul_ne_zero hg hp0, fun j hj => ?_⟩
  rw [mul_right_comm]
  exact Submodule.mul_mem_mul (h j hj) hp

theorem simple_powers (hg' : ∀ j ≤ m, g * X^j ∈ S)
    (hp : p ∈ T) (hpd : p.natDegree ≤ h) (hp0 : p.coeff 0 ≠ 0)
    (hq : q ∈ T) (hqd : q.natDegree ≤ h) (hq0 : q.coeff 0 = 0) (hm : h ≤ m+1) :
    ∀ j ≤ m+1, g*q.divX*X^j ∈ S*T := by
  have hX : q.divX * X = q := by simpa [hq0] using divX_mul_X_add q
  rintro (_|j) hj
  · rw [pow_zero,mul_one]
    apply ((S*T).smul_mem_iff hp0).mp
    have he : p.coeff 0 • (g*q.divX) = (g*q.divX)*p - (g*p.divX)*q := by
      rw [Polynomial.smul_eq_C_mul,show C (p.coeff 0) = p-p.divX*X by
        rw [eq_sub_iff_add_eq',divX_mul_X_add]]
      conv => rhs; rhs; rhs; rw [← hX]
      ring
    rw [he]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (interval_mem hg' (divX_le hqd hm)) hp)
      (Submodule.mul_mem_mul (interval_mem hg' (divX_le hpd hm)) hq)
  · rw [pow_succ,mul_comm (X^j),← mul_assoc,mul_assoc g,hX,mul_right_comm]
    exact Submodule.mul_mem_mul (hg' _ (by omega)) hq

theorem drop_X (f : ℚ[X]) : (f*X).divX = f := by
  ext i
  simp [coeff_divX]

theorem simple_factor {r : ℚ[X]} (hg : ∀ u : ℚ[X], u.natDegree ≤ m → g*u ∈ S)
    (hp : p ∈ T) (hp0 : p.coeff 0 ≠ 0) (hr : X*r ∈ T)
    (hd : ∀ u ∈ T, u.natDegree ≤ h) (hm : h ≤ m+1)
    (u : ℚ[X]) (hu : u.natDegree ≤ m+1) : g*r*u ∈ S*T := by
  have H := simple_powers (m := m) (fun j hj => hg (X^j) (by simpa using hj))
    hp (hd p hp) hp0 hr (hd _ hr) (by simp) hm
  rw [mul_comm X r,drop_X] at H
  exact interval_mem H hu

theorem Interval.step (hs : Interval S m) (ht : Simple T h) (hm : h ≤ m+1) :
    Interval (S*T) (m+1) := by
  obtain ⟨g,hg,hg'⟩ := hs
  obtain ⟨⟨p,hp,hpd,hp0⟩,q,hq,hqd,hq0,hq1⟩ := ht
  refine ⟨g*q.divX, by rw [mul_coeff_zero, coeff_divX]; exact mul_ne_zero hg hq1,?_⟩
  exact simple_powers hg' hp hpd hp0 hq hqd hq0 hm

theorem two_coeff (p : ℚ[X]) :
    C (p.coeff 0) + C (p.coeff 1)*X = p - p.divX.divX*X^2 := by
  have he := divX_mul_X_add p.divX
  rw [coeff_divX] at he
  rw [eq_sub_iff_add_eq]
  calc
    _ = (p.divX.divX*X+C (p.coeff 1))*X+C (p.coeff 0) := by ring
    _ = p := by rw [he,divX_mul_X_add]

theorem double_powers {r : ℚ[X]} (hg' : ∀ j ≤ m, g * X^j ∈ S)
    (hp : p ∈ T) (hpd : p.natDegree ≤ h) (hp0 : p.coeff 0 ≠ 0)
    (hq : q ∈ T) (hqd : q.natDegree ≤ h) (hq0 : q.coeff 0 = 0) (hq1 : q.coeff 1 ≠ 0)
    (hr : r ∈ T) (hrd : r.natDegree ≤ h) (hr0 : r.coeff 0 = 0) (hr1 : r.coeff 1 = 0)
    (hm : h ≤ m+1) : ∀ j ≤ m+2, g*r.divX.divX*X^j ∈ S*T := by
  let t := r.divX.divX
  have ht' : t * X^2 = r := by
    have he := two_coeff r
    simp only [hr0,hr1,map_zero,zero_mul,add_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  have hbase (a : ℚ[X]) (ha : a ∈ T) (had : a.natDegree ≤ h) :
      a.coeff 0 • (g*t) + a.coeff 1 • (g*t*X) ∈ S*T := by
    have he : a.coeff 0 • (g*t) + a.coeff 1 • (g*t*X) =
        (g*t)*a - (g*a.divX.divX)*r := by
      rw [Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul,← ht']
      calc
        _ = (C (a.coeff 0)+C (a.coeff 1)*X)*(g*t) := by ring
        _ = _ := by rw [two_coeff];ring
    rw [he]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul
      (interval_mem hg' (natDegree_divX_le.trans (divX_le hrd hm))) ha)
      (Submodule.mul_mem_mul
      (interval_mem hg' (natDegree_divX_le.trans (divX_le had hm))) hr)
  have hx : g*t*X ∈ S*T := by
    have := hbase q hq hqd
    rwa [hq0,zero_smul,zero_add,Submodule.smul_mem_iff _ hq1] at this
  have h0 : g*t ∈ S*T := by
    have := hbase p hp hpd
    rwa [Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ hx),
      Submodule.smul_mem_iff _ hp0] at this
  rintro (_|_|j) hj
  · simpa using h0
  · simpa using hx
  · rw [pow_add X j 2,mul_comm (X^j),← mul_assoc,mul_assoc g,ht',mul_right_comm]
    exact Submodule.mul_mem_mul (hg' _ (by omega)) hr

theorem double_factor {r t : ℚ[X]} (hg : ∀ u : ℚ[X], u.natDegree ≤ m → g*u ∈ S)
    (hp : p ∈ T) (hp0 : p.coeff 0 ≠ 0) (hr : X*r ∈ T) (hr0 : r.coeff 0 ≠ 0)
    (ht : X^2*t ∈ T) (hd : ∀ u ∈ T, u.natDegree ≤ h) (hm : h ≤ m+1)
    (u : ℚ[X]) (hu : u.natDegree ≤ m+2) : g*t*u ∈ S*T := by
  have he : X^2*t = t*X*X := by ring
  rw [he] at ht
  have H := double_powers (m := m) (fun j hj => hg (X^j) (by simpa using hj))
    hp (hd p hp) hp0 hr (hd _ hr) (by simp) (by simpa using hr0)
    ht (hd _ ht) (by simp) (by simp) hm
  rw [drop_X,drop_X] at H
  exact interval_mem H hu

theorem Interval.double_step (hs : Interval S m) (ht : Double T h) (hm : h ≤ m+1) :
    Interval (S*T) (m+2) := by
  obtain ⟨g,hg,hg'⟩ := hs
  obtain ⟨⟨⟨p,hp,hpd,hp0⟩,q,hq,hqd,hq0,hq1⟩,r,hr,hrd,hr0,hr1,hr2⟩ := ht
  refine ⟨g*r.divX.divX, by rw [mul_coeff_zero];exact mul_ne_zero hg (by simp [coeff_divX,hr2]),?_⟩
  exact double_powers hg' hp hpd hp0 hq hqd hq0 hq1 hr hrd hr0 hr1 hm

end OsculatingCongruences.Critical
