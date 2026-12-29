module

public import OsculatingCongruences.MixedCount

/-! Retain one factor of the hook quotient in the first row. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Mixed
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Rate Real
variable {n N : ℕ} {v : Fin (n+3) → ℕ} {t : ℝ}

theorem first_row (h : StrictAnti v) :
    (∏ j ∈ Ioi (first n), (v (first n) - v j)) * (part v (first n)).factorial *
      (part v (first n)+1) ≤ (v (first n)).factorial * (width (first n) (last n) v + 1) := by
  let i := first n
  let k := second n
  let d := n+3
  have hk : k ∈ Ioi i := mem_Ioi.mpr (Uniform.indices n).1
  have he : (∏ j ∈ Ioi i, (v i - (d - 1 - j.val))) * (part v i).factorial =
      (v i).factorial := by
    have hh : (∏ j ∈ Ioi i, (v i - (d - 1 - j.val))) =
        (v i).descFactorial (d - 1 - i.val) := by
      rw [Nat.descFactorial_eq_prod_range]
      refine prod_bij (fun j _ => d - 1 - j.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        have := mem_Ioi.mp hj
        exact mem_range.mpr (by unfold d;omega)
      · intro a _ b _ hab
        unfold d at hab
        omega
      · intro r hr
        have := mem_range.mp hr
        exact ⟨⟨d-1-r,by unfold d at *;omega⟩,mem_Ioi.mpr (by
          simp only [Fin.lt_def];unfold d at *;omega),by simp;omega⟩
    rw [hh,mul_comm]
    exact Nat.factorial_mul_descFactorial (offset_le h i)
  have hi := part_eq h i
  have hk' := part_eq h k
  have hp : i.val = 0 := rfl
  have hq : k.val = 1 := rfl
  have hlt := part_anti h (Uniform.indices n).2.le
  change part v (last n) ≤ part v k at hlt
  have h1 : v i - (d-1-k.val) = part v i + 1 := by unfold d;omega
  have h2 : v i - v k ≤ width (first n) (last n) v + 1 := by
    change _ ≤ part v i - part v (last n) + 1
    omega
  have h3 : (∏ j ∈ (Ioi i).erase k, (v i - v j)) ≤
      ∏ j ∈ (Ioi i).erase k, (v i - (d-1-j.val)) :=
    prod_le_prod fun j _ => Nat.sub_le_sub_left (offset_le h j) _
  rw [← he,← mul_prod_erase _ _ hk,← mul_prod_erase _ (fun j => v i - (d-1-j.val)) hk,h1]
  convert Nat.mul_le_mul (Nat.mul_le_mul h2 h3) (le_refl ((part v i).factorial *
    (part v i+1))) using 1 <;> dsimp [i] <;> ring

theorem first_log (h : StrictAnti v) :
    (∑ j ∈ Ioi (first n), log ((v (first n):ℝ) - v j)) + log ((part v (first n)+1 : ℕ) : ℝ) ≤
      log (v (first n)).factorial - log (part v (first n)).factorial +
        log ((width (first n) (last n) v + 1 : ℕ) : ℝ) := by
  let i := first n
  have hp (j) (hj : j ∈ Ioi i) : 0 < (v i : ℝ) - v j :=
    sub_pos.mpr (by exact_mod_cast h (mem_Ioi.mp hj))
  have hr := Nat.cast_le (α := ℝ) |>.mpr (first_row h)
  simp only [Nat.cast_mul,Nat.cast_prod] at hr
  have hh : (∏ j ∈ Ioi i, ((v i:ℝ) - v j)) * (part v i).factorial * ↑(part v i+1) ≤
      (v i).factorial * (↑(width (first n) (last n) v+1:ℕ) : ℝ) := by
    refine le_of_eq_of_le ?_ hr
    congr 2
    exact prod_congr rfl (fun j hj => (Nat.cast_sub (h (mem_Ioi.mp hj)).le).symm)
  have hf : 0 < ((part v i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hl := log_le_log (mul_pos (mul_pos (prod_pos hp) hf) (by positivity)) hh
  rw [log_mul (mul_pos (prod_pos hp) hf).ne' (by positivity),
    log_mul (prod_pos hp).ne' hf.ne',log_prod (fun j hj => (hp j hj).ne'),
    log_mul (by positivity) (by positivity)] at hl
  dsimp [i] at hl
  linarith

theorem score_gain (h : FullSize N v) :
    score N v + log ((part v (first n)+1 : ℕ) : ℝ) ≤
      log (Nat.multinomial univ (part v)) + log ((width (first n) (last n) v+1 : ℕ) : ℝ) := by
  have hr (i : Fin (n+3)) :
      (∑ j ∈ Ioi i, log ((v i : ℝ) - v j)) +
        (if i = first n then log ((part v (first n)+1 : ℕ) : ℝ) else 0) ≤
      log (v i).factorial - log (part v i).factorial +
        (if i = first n then log ((width (first n) (last n) v+1 : ℕ) : ℝ) else 0) := by
    by_cases hi : i = first n
    · subst i
      simpa using first_log h.1
    simpa [hi] using row_log h.1 i
  have hv := sum_le_sum (s := univ) (fun i _ => hr i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_sub_distrib] at hv
  have he := Nat.multinomial_spec univ (part v)
  rw [h.total] at he
  have hh := congrArg (fun k : ℕ => log (k : ℝ)) he
  have hp (i : Fin (n+3)) (_ : i ∈ (univ : Finset (Fin (n+3)))) :
      0 < ((part v i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hm : (0:ℝ) < Nat.multinomial univ (part v) := by exact_mod_cast Nat.multinomial_pos _ _
  rw [Nat.cast_mul,Nat.cast_prod,log_mul (prod_pos hp).ne' hm.ne',
    log_prod (fun i hi => (hp i hi).ne')] at hh
  have heq (i : Fin (n+3)) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  simp only [heq,sum_filter] at hv
  unfold score Hook.logHook
  rw [Shape.pairs,sum_filter,Fintype.sum_prod_type]
  linarith

variable {T : ℕ}

theorem upper (hv : FullSize N v) (hT : 1 ≤ T) (ht : log T < score N v) :
    T * (part v (first n)+1) <
      Nat.multinomial univ (part v) * (width (first n) (last n) v+1) := by
  have hh := (add_lt_add_left ht (log ((part v (first n)+1 : ℕ) : ℝ))).trans_le (score_gain hv)
  have hp : 0 < (T:ℝ) := by exact_mod_cast hT
  have hm : (0:ℝ) < Nat.multinomial univ (part v) := by exact_mod_cast Nat.multinomial_pos _ _
  rw [← log_mul hp.ne' (by positivity),← log_mul hm.ne' (by positivity)] at hh
  exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp hh

theorem second_pos (hv : FullSize N v) (hT : 1 ≤ T) (ht : log T < score N v) :
    0 < part v (second n) := by
  by_contra! h
  have he (i : Fin (n+3)) (hi : i ≠ first n) : part v i = 0 := by
    have hl : second n ≤ i := by
      change i ≠ 0 at hi
      have hne : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      exact Nat.pos_of_ne_zero hne
    exact Nat.eq_zero_of_le_zero ((part_anti hv.1 hl).trans h)
  have hN : part v (first n) = N := by
    rw [← hv.total]
    exact (sum_eq_single (first n) (fun i _ hi => he i hi) (by simp)).symm
  have hp : (∏ i, (part v i).factorial) = N.factorial := by
    rw [prod_eq_single (first n) _ (by simp),hN]
    intro i _ hi
    simp [he i hi]
  have hm := Nat.multinomial_spec univ (part v)
  rw [hp,hv.total] at hm
  have h1 : Nat.multinomial univ (part v) = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (hm.trans (mul_one _).symm)
  apply (ht.trans_le (score_le hv)).not_ge
  rw [h1,Nat.cast_one,log_one]
  exact log_nonneg (by exact_mod_cast hT)

end OsculatingCongruences.Mixed
