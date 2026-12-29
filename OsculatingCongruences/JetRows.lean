module
public import OsculatingCongruences.RateHook
public import OsculatingCongruences.WitnessBlocks

/-! Passing from shifted rows to words without any representation-theoretic estimate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate
open Real Finset Filter Topology Many

variable {d n N : ℕ} {u : Fin d → ℕ} {p q : Fin d} {t : ℝ}

def part (u : Fin d → ℕ) (i : Fin d) := u i - (d - 1 - i.val)

theorem offset_le (h : StrictAnti u) (i : Fin d) : d - 1 - i.val ≤ u i := by
  have hh : #(Ioi i) ≤ #(range (u i)) := card_le_card_of_injOn u
    (fun _ hj => mem_range.mpr (h (mem_Ioi.mp hj))) h.injective.injOn
  simpa [Fin.card_Ioi] using hh

theorem part_eq (h : StrictAnti u) (i : Fin d) : part u i + (d - 1 - i.val) = u i :=
  Nat.sub_add_cancel (offset_le h i)

theorem FullSize.total (h : FullSize N u) : ∑ i, part u i = N := by
  apply Nat.add_right_cancel (m := offset d)
  rw [← h.2]
  unfold offset
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ => part_eq h.1 i)

theorem FullSize.bounds (h : FullSize N u) (i : Fin d) : (u i : ℝ)+1 ≤ (N:ℝ)+d := by
  have hi : part u i ≤ N :=
    (single_le_sum (f := part u) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h.total
  exact_mod_cast (show u i + 1 ≤ N + d by have := part_eq h.1 i; omega)

theorem row_product (h : StrictAnti u) (i : Fin d) :
    (∏ j ∈ Ioi i, (u i - u j)) * (part u i).factorial ≤ (u i).factorial := by
  have hh : (∏ j ∈ Ioi i, (u i - (d - 1 - j.val))) =
      (u i).descFactorial (d - 1 - i.val) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine prod_bij (fun j _ => d - 1 - j.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      have := mem_Ioi.mp hj
      exact mem_range.mpr (by omega)
    · intro a _ b _ hab
      omega
    · intro k hk
      have := mem_range.mp hk
      exact ⟨⟨d-1-k,by omega⟩,mem_Ioi.mpr (by simp [Fin.lt_def]; omega),by simp; omega⟩
  calc
    _ ≤ (∏ j ∈ Ioi i, (u i - (d - 1 - j.val))) * (part u i).factorial :=
      Nat.mul_le_mul_right _ (prod_le_prod (fun j _ => Nat.sub_le_sub_left (offset_le h j) _))
    _ = _ := by rw [hh,mul_comm]; exact Nat.factorial_mul_descFactorial (offset_le h i)

theorem row_log (h : StrictAnti u) (i : Fin d) :
    (∑ j ∈ Ioi i, log ((u i : ℝ) - u j)) ≤
      log (u i).factorial - log (part u i).factorial := by
  have hf : 0 < ((part u i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp (j) (hj : j ∈ Ioi i) : 0 < (u i : ℝ) - u j :=
    sub_pos.mpr (by exact_mod_cast h (mem_Ioi.mp hj))
  have hh : (∏ j ∈ Ioi i, ((u i : ℝ) - u j)) * (part u i).factorial ≤ (u i).factorial := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (row_product h i)
    rw [Nat.cast_mul,Nat.cast_prod] at hh
    refine le_of_eq_of_le (congrArg (· * ((part u i).factorial : ℝ)) ?_) hh
    exact prod_congr rfl (fun j hj => (Nat.cast_sub (h (mem_Ioi.mp hj)).le).symm)
  have hx := log_le_log (mul_pos (prod_pos hp) hf) hh
  rw [log_mul (prod_pos hp).ne' hf.ne',log_prod (fun j hj => (hp j hj).ne')] at hx
  exact le_sub_iff_add_le.mpr hx

theorem score_le (h : FullSize N u) :
    score N u ≤ log (Nat.multinomial univ (part u)) := by
  have hv : (∑ z ∈ Shape.pairs d, log ((u z.1 : ℝ) - u z.2)) ≤
      (∑ i, log (u i).factorial) - ∑ i, log (part u i).factorial := by
    rw [← sum_sub_distrib,Shape.pairs,sum_filter,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    have he : Ioi i = univ.filter (fun j => i < j) := by ext; simp
    have hh := row_log h.1 i
    rw [he,sum_filter] at hh
    exact hh
  have he := Nat.multinomial_spec univ (part u)
  rw [h.total] at he
  have hh := congrArg (fun k : ℕ => log (k : ℝ)) he
  have hp (i : Fin d) (_ : i ∈ (univ : Finset (Fin d))) : 0 < ((part u i).factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_pos _
  have hm : (0:ℝ) < Nat.multinomial univ (part u) := by exact_mod_cast Nat.multinomial_pos _ _
  rw [Nat.cast_mul,Nat.cast_prod,log_mul (prod_pos hp).ne' hm.ne',
    log_prod (fun i hi => (hp i hi).ne')] at hh
  unfold score Hook.logHook
  linarith

def cutoffT (t : ℝ) (N : ℕ) := ⌊exp (N*t)⌋₊

theorem Optimal.large (ht : 0 < t) (h : Optimal N p q t u) :
    log (cutoffT t N) < score N u := by
  have hh : 0 < cutoffT t N := Nat.floor_pos.mpr (one_le_exp (by positivity))
  have hl := log_le_log (by exact_mod_cast hh : (0:ℝ) < cutoffT t N)
    (Nat.floor_le (exp_pos (N*t)).le)
  rw [log_exp] at hl
  exact hl.trans_lt h.2.1

theorem Optimal.count (ht : 0 < t) (h : Optimal N p q t u) :
    cutoffT t N < Nat.multinomial univ (part u) := by
  by_contra! hh
  have hm : (0:ℝ) < Nat.multinomial univ (part u) := by exact_mod_cast Nat.multinomial_pos _ _
  exact (h.large ht).not_ge ((score_le h.1).trans (log_le_log hm (by exact_mod_cast hh)))

end OsculatingCongruences.Jet.Rate
