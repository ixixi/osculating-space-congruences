module
public import OsculatingCongruences.AsymptoticIdentity

/-! Uniform bounds for every high shape, with control of all tied gaps. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

def energy (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) :=
  ∑ i, (shift N (u i) (s i))^2

theorem one_shift (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) (i) :
    (shift N (u i) (s i))^2 ≤ energy N s u :=
  single_le_sum (f := fun j => (shift N (u j) (s j))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem energy_nonneg (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) :
    0 ≤ energy N s u := sum_nonneg fun _ _ => sq_nonneg _

theorem diff_le (hn : offset d < N) (hu : FullSize N u) (s : Fin d → ℝ)
    (z : Fin d × Fin d) : diff N s u z ≤ energy N s u + 2 := by
  have hp := energy_nonneg N s u
  by_cases he : s z.1 = s z.2
  · have e : diff N s u z = shift N (u z.1) (s z.1) - shift N (u z.2) (s z.2) := by
      unfold diff scale shift
      rw [ite_eq_left he,he]
      ring
    rw [e]
    nlinarith [one_shift N s u z.1,one_shift N s u z.2,
      sq_nonneg (shift N (u z.1) (s z.1)-1),sq_nonneg (shift N (u z.2) (s z.2)+1)]
  unfold diff scale
  rw [ite_eq_right he]
  have h : 0 < N := by omega
  have hu' : (u z.1 : ℝ) ≤ 2*N := by exact_mod_cast (show u z.1 ≤ 2*N by have := hu.le z.1; omega)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (u z.2)]

def scaleBound (d : ℕ) := 16*((pairs d).card+1 : ℝ)

def bound (s : Fin d → ℝ) := (pairs d).card * log (scaleBound d) + ∑ i, 1/s i + 1

theorem charge (hn : offset d < N) (hu : FullSize N u) (s : Fin d → ℝ)
    {z : Fin d × Fin d} (hz : z ∈ pairs d) :
    log (diff N s u z) ≤ log (scaleBound d) + energy N s u / scaleBound d := by
  have ht : 0 < scaleBound d := by unfold scaleBound; positivity
  have hd := diff_pos (by omega : 0 < N) hu.1 s hz
  have h := log_le_sub_one_of_pos (div_pos hd ht)
  rw [log_div hd.ne' ht.ne'] at h
  have he : diff N s u z / scaleBound d - 1 ≤ energy N s u / scaleBound d := by
    rw [sub_le_iff_le_add,show energy N s u / scaleBound d + 1 = (energy N s u + scaleBound d)/scaleBound d by rw [add_div,div_self ht.ne'], div_le_div_iff_of_pos_right ht]
    have hf : 2 ≤ scaleBound d := by unfold scaleBound; linarith [(pairs d).card.cast_nonneg (α := ℝ)]
    linarith [diff_le hn hu s z]
  linarith

def loss (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) (z : Fin d × Fin d) :=
  log (scaleBound d) + energy N s u / scaleBound d - log (diff N s u z)

theorem high_bound (hn : offset d < N) (hu : FullSize N u) (h : Profile s)
    (hh : N * entropy s < score N u) :
    energy N s u / 16 + (∑ z ∈ pairs d, loss N s u z) ≤ excess N s u + bound s := by
  have hp : 0 < N := by omega
  have hl := sum_le_sum (s := univ) fun i _ =>
    (residual_est hp (n := u i) (by have := hu.le i; omega) (h.pos i) (h.le i)).1
  rw [sum_sub_distrib,←sum_div] at hl
  have he : (pairs d).card * (energy N s u / scaleBound d) ≤ energy N s u / 16 := by
    rw [←mul_div_assoc,div_le_iff₀ (by unfold scaleBound; positivity : 0 < scaleBound d)]
    unfold scaleBound
    linarith [energy_nonneg N s u]
  have hg := (sub_pos.mpr hh)
  rw [centered_hook hp hu h] at hg
  unfold loss bound
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_add]
  have hsur : surplus N ≤ 1 := (stirling N hp).2
  unfold energy at *
  linarith

theorem control (hn : offset d < N) (hu : FullSize N u) (h : Profile s)
    (hh : N * entropy s < score N u) :
    -bound s ≤ excess N s u ∧
    (∀ i, (shift N (u i) (s i))^2 ≤ 16*(excess N s u + bound s)) ∧
    (∀ z ∈ pairs d, exp (log (scaleBound d) - (excess N s u + bound s)) ≤ diff N s u z) := by
  have hp : 0 < N := by omega
  have he := energy_nonneg N s u
  have hd := high_bound hn hu h hh
  have hl (z) (hz : z ∈ pairs d) : 0 ≤ loss N s u z := sub_nonneg.mpr (charge hn hu s hz)
  have ha := sum_nonneg hl
  refine ⟨by linarith,fun i => by linarith [one_shift N s u i],fun z hz => ?_⟩
  have hl' := single_le_sum (f := loss N s u) hl hz
  rw [←le_log_iff_exp_le (diff_pos hp hu.1 s hz)]
  have hb : 0 ≤ energy N s u / scaleBound d := div_nonneg he (by unfold scaleBound; positivity)
  unfold loss at hl'
  unfold loss at hd
  linarith

end OsculatingCongruences.Jet.Cost
