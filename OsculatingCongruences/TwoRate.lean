module

public import OsculatingCongruences.JetCutoff
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The binary superlevel set at fixed exponential rate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Two
open Nat Filter Topology Real Finset Witness

variable {N i m T : ℕ}

theorem mult_formula (hi : 2*i ≤ N) :
    (N-i+1) * mult N i = (N-2*i+1) * N.choose i := by
  cases i with
  | zero => simp [mult]
  | succ i =>
    have he := Nat.choose_succ_right_eq N i
    have h1 : N-(i+1)+1 = N-i := by omega
    have h2 : N-i = (N-2*(i+1)+1) + (i+1) := by omega
    rw [h1,mult,mul_comm,Nat.sub_mul,← he]
    conv => lhs; lhs; rhs; rw [h2]
    rw [mul_add,Nat.add_sub_cancel,mul_comm]

theorem mult_step (hi : 2*(i+1) ≤ N) :
    (i+1) * mult N (i+1) = (N-2*i-1) * N.choose i := by
  rw [mult,mul_comm,Nat.sub_mul,Nat.choose_succ_right_eq,
    show N-i = (N-2*i-1)+(i+1) by omega, mul_add,Nat.add_sub_cancel,mul_comm]

/-- The sign of the forward difference is the sign of (N-2i)²−N−2. -/
theorem mult_difference (hi : 2*(i+1) ≤ N) :
    ((i+1)*(N-i+1))*mult N (i+1) + (N+2)*N.choose i =
    ((i+1)*(N-i+1))*mult N i + (N-2*i)^2*N.choose i := by
  rw [mul_assoc (i+1), mul_left_comm _ _ (mult N (i+1)),mult_step hi,
    mul_assoc (i+1),mult_formula (by omega : 2*i ≤ N),← mul_assoc,← mul_assoc,
    ← add_mul,← add_mul]
  let r := N-2*i-1
  rw [show N-i+1 = r+i+2 by omega, show N-2*i = r+1 by omega,
    Nat.add_sub_cancel,show N = r+2*i+1 by omega]
  ring

theorem mult_rising (hi : 2*(i+1) ≤ N) (h : N+2 ≤ (N-2*i)^2) :
    mult N i ≤ mult N (i+1) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos (N-i)))
  apply Nat.le_of_add_le_add_right (b := (N+2) * N.choose i)
  rw [mult_difference hi]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem mult_falling (hi : 2*(i+1) ≤ N) (h : (N-2*i)^2 ≤ N+2) :
    mult N (i+1) ≤ mult N i := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos (N-i)))
  apply Nat.le_of_add_le_add_right (b := (N+2) * N.choose i)
  rw [mult_difference hi]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Every interior value is at least one of the two endpoint values. -/
theorem mult_interval {j : ℕ} (hm : m ≤ i) (hj : i ≤ j) (hn : 2*j ≤ N) :
    mult N m ≤ mult N i ∨ mult N j ≤ mult N i := by
  rcases le_total (N+2) ((N-2*i)^2) with h|h
  · left
    suffices ∀ u, m ≤ u → u ≤ i → mult N m ≤ mult N u from this i hm le_rfl
    intro u hu
    induction u,hu using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ u _ ih =>
      intro he
      exact (ih (by omega)).trans (mult_rising (by omega) (h.trans (Nat.pow_le_pow_left
        (by omega) 2)))
  right
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (mult_falling hn ((Nat.pow_le_pow_left (by omega) 2).trans h)).trans (ih (by omega))

theorem middle_lower (N : ℕ) : 2^N ≤ (N+1)^2 * mult N (N/2) := by
  have hi : 2*(N/2) ≤ N := by omega
  have hc : N.choose (N/2) ≤ (N+1)*mult N (N/2) := by
    calc
      _ ≤ (N-2*(N/2)+1)*N.choose (N/2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = (N-N/2+1)*mult N (N/2) := (mult_formula hi).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (N+1), (N+1)*mult N (N/2) :=
      Finset.sum_le_sum (fun i _ => (Nat.choose_le_middle i N).trans hc)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul,pow_two,mul_assoc]

def rateBound (t : ℝ) (N : ℕ) := ⌊exp (N*t)⌋₊

theorem middle_eventually {t : ℝ} (ht : t < Real.log 2) :
    ∀ᶠ N in atTop, rateBound t N < mult N (N/2) := by
  have he : 1 < exp (Real.log 2-t) := Real.one_lt_exp_iff.mpr (sub_pos.mpr ht)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 he
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1/4), eventually_ge_atTop 1]
    with N hn hN
  have pos : 0 < exp (Real.log 2-t)^N := pow_pos (exp_pos _) _
  have ha : (N:ℝ)^2 < 1/4 * exp (Real.log 2-t)^N := (div_lt_iff₀ pos).mp hn
  have hb : ((N:ℝ)+1)^2 < exp (Real.log 2-t)^N := by
    have hc : (1:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  rw [exp_sub,exp_log (by norm_num : (0:ℝ)<2),div_pow,← exp_nat_mul,lt_div_iff₀ (exp_pos _)] at hb
  have hc : (2:ℝ)^N ≤ ((N:ℝ)+1)^2 * mult N (N/2) := by
    exact_mod_cast middle_lower N
  exact (Nat.floor_lt (exp_pos _).le).mpr
    (lt_of_mul_lt_mul_left (hb.trans_le hc) (sq_nonneg _))

/-- The threshold splits the two-row labels into a prefix and a suffix. -/
def Interval (N T m : ℕ) : Prop :=
  0 < m ∧ 2*m ≤ N ∧ (∀ i, m ≤ i → 2*i ≤ N → T < mult N i) ∧
    (∀ i, i < m → mult N i ≤ T)

theorem high_interval (hT : 1 ≤ T) (hmid : T < mult N (N/2)) :
    ∃ m, Interval N T m := by
  have h : ∃ i, T < mult N i := ⟨_,hmid⟩
  let m := Nat.find h
  have hm : T < mult N m := Nat.find_spec h
  have he : m ≤ N/2 := Nat.find_min' h hmid
  have hp : 0 < m := by
    by_contra! h0
    have hz : m = 0 := by omega
    rw [hz, mult] at hm
    omega
  refine ⟨m,hp,by omega,?_,fun i hi => not_lt.mp (Nat.find_min h hi)⟩
  intro i hi hj
  rcases mult_interval hi (by omega : i ≤ N/2) (by omega : 2*(N/2) ≤ N) with lo|lo
  · exact hm.trans_le lo
  · exact hmid.trans_le lo

theorem eventual_interval {t : ℝ} (ht : 0 ≤ t) (hu : t < Real.log 2) :
    ∀ᶠ N in atTop, ∃ m, Interval N (rateBound t N) m := by
  filter_upwards [middle_eventually hu] with N hN
  apply high_interval _ hN
  unfold rateBound
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht)

theorem binary_cutoff_rate {t : ℝ} (ht : 0 ≤ t) (hu : t < Real.log 2) :
    ∀ᶠ N in atTop, ∃ m, Interval N (rateBound t N) m ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (k : ℕ) (F : Jet.Tests (Fin N) (Fin 2) B 0),
      F.capacity = N-2*m → F.mid = [] →
      (∀ a, F.support a → ∃ i, m ≤ i ∧ 2*i ≤ N ∧ F.split.width a = mult N i) →
      ∀ (e : Coordinates N), (∀ p a b, Fixed Orbit (e.unit p a b)) →
      ∀ (_S : SplitBlocks (Orbit (I := Fin N) (A := Fin 2) (B := B)))
        (M : Matrix (Fin 2) B ℚ), M.rank = 2 →
        (BoundedRatio Orbit (rateBound t N) (jet (Fin N) M k) ↔ k ≤ N-2*m) := by
  filter_upwards [eventual_interval ht hu] with N h
  obtain ⟨m,hp,hm,hl,hs⟩ := h
  refine ⟨m,⟨hp,hm,hl,hs⟩,?_⟩
  intro B _ _ k F hc hn hsp e hf S M hr
  exact Jet.binary_cutoff F hc hn hsp e hf S hp hm hl hs hr

end OsculatingCongruences.Two
