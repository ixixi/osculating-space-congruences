module
public import OsculatingCongruences.ArithmeticSmith
public import OsculatingCongruences.ArithmeticCount

/-! The dependence on the centre can already occur at order zero. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset Descent

variable {n N T p a r : ℕ} {m : SquareModel n N} {v : ShapeIndex n}

/-- Weight zero at the first letter, a common exponent elsewhere. -/
def heightCost (n a : ℕ) : ShapeIndex n := fun i => if i = 0 then 0 else a

def heightMatrix (n p a : ℕ) : Matrix (Row n) (Row n) ℤ :=
  diagonal fun i => (p:ℤ)^heightCost n a i

theorem height_cost (a : ℕ) (hs : (∑ i, v i) = N) :
    cost (heightCost n a) v = a*(N-v 0) := by
  rw [← add_sum_erase _ _ (mem_univ 0)] at hs
  have he : N-v 0 = ∑ i ∈ univ.erase 0, v i := by omega
  rw [he,mul_sum,cost,← add_sum_erase _ _ (mem_univ 0)]
  simp only [heightCost,ite_true,zero_mul,zero_add]
  exact sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

theorem height_mass (a : ℕ) (x : Fin N → Row n) :
    mass (heightCost n a) x = a * (univ.filter fun i => x i ≠ 0).card := by
  have h : ∑ _i ∈ (univ.filter fun i => x i ≠ 0), a =
      a * (univ.filter fun i => x i ≠ 0).card := by simp [mul_comm]
  rw [← h,sum_filter]
  simp [heightCost,mass]

theorem height (p a : ℕ) [hp : Fact p.Prime]
    (hl : (∑ i ∈ range r, N.choose i * (n+1)^i) ≤ T)
    (hr : T < ∑ i ∈ range (r+1), N.choose i * (n+1)^i)
    (hv : Antitone v) (hs : (∑ i, v i) = N) (ht : T < m.size v)
    (hm : ∀ u, Antitone u → (∑ i, u i) = N → T < m.size u → N-v 0 ≤ N-u 0) :
    let Y := power (Fin N) (heightMatrix n p a)
    ratMat Y ∉ lowSpan Orbit T ∧ F Orbit T Y = p^(a*r) ∧
    G (lowSpan Orbit T) Y = p^(a*(N-v 0)) ∧
    G (lowSpan Orbit T) Y / F Orbit T Y = p^(a*((N-v 0)-r)) := by
  intro Y
  let d (i : Row n) := (p:ℤ)^heightCost n a i
  have hd (i) : d i = (p:ℤ)^heightCost n a i * (1:ℤ) := (mul_one _).symm
  have hn (i) : d i ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨ho,hg⟩ := envelope hv hs ht hn
  have hfg := Descent.divisibility ((fixed_ratMat_iff _).mpr (power_fixed _ _)) ho
  have he : (∏ i, d i ^ v i).natAbs = p^(a*(N-v 0)) := by
    rw [← height_cost a hs]
    simp [d,← pow_mul,cost,prod_pow_eq_pow_sum]
  rw [he] at hg
  have ha : Monotone (heightCost n a) := by
    intro i j hij
    by_cases h : j = 0
    · subst j
      rw [le_antisymm hij (Fin.zero_le i)]
    unfold heightCost
    split <;> omega
  have hmin (u) (hu : Antitone u) (hsu : (∑ i, u i) = N) (htu : T < m.size u) :
      a*(N-v 0) ≤ cost (heightCost n a) u := by
    rw [height_cost a hsu]
    exact Nat.mul_le_mul_left _ (hm u hu hsu htu)
  have hG : G (lowSpan Orbit T) Y = p^(a*(N-v 0)) :=
    Nat.dvd_antisymm hg (dvd_G ho (cost_lower ha hd hmin))
  have hF : F Orbit T Y = p^(a*r) := by
    obtain ⟨k,hk,hf⟩ := (Nat.dvd_prime_pow hp.out).mp (hfg.trans hg)
    by_cases h : a = 0
    · subst a
      simp only [zero_mul,Nat.le_zero] at hk
      simpa [Y,heightMatrix,d,hk] using hf
    have hap : 0 < a := Nat.pos_of_ne_zero h
    have hc (s : ℕ) : (univ.filter fun x : Fin N → Row n =>
        mass (heightCost n a) x < a*s).card = ∑ i ∈ range s, N.choose i * (n+1)^i := by
      simp_rw [height_mass,Nat.mul_lt_mul_left hap]
      rw [count_below]
      simp [Row]
    have hle : (univ.filter fun x : Fin N → Row n => mass (heightCost n a) x < a*r).card ≤ T :=
      (hc r).le.trans hl
    have hgt : T < (univ.filter fun x : Fin N → Row n => mass (heightCost n a) x ≤ a*r).card := by
      have h' := hr.trans_eq (hc (r+1)).symm
      have hmul (m : ℕ) : a*m ≤ a*r ↔ m ≤ r := by rw [← not_lt, Nat.mul_lt_mul_left hap, not_lt]
      simpa only [height_mass,Nat.mul_lt_mul_left hap,Nat.lt_succ_iff,
        hmul] using h'
    have hx := pure_precision (q := fun _ => 1) hd (by simp) hle hgt
    rw [hf,Nat.factorization_pow_self hp.out] at hx
    exact hf.trans (congrArg (p ^ ·) hx)
  refine ⟨ho,hF,hG,?_⟩
  rw [hG,hF,Nat.mul_sub_left_distrib a (N-v 0) r]
  apply Nat.pow_div _ hp.out.pos
  apply (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
  rw [← hF,← hG]
  exact hfg

end OsculatingCongruences.Arithmetic
