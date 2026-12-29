module
public import OsculatingCongruences.AsymptoticFactorial

/-! The centered hook identity. Equal rows of the limiting profile force
square-root scaling for the corresponding Vandermonde factors. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

structure Profile (s : Fin d → ℝ) : Prop where
  pos : ∀ i, 0 < s i
  sum : ∑ i, s i = 1
  anti : Antitone s

theorem Profile.le (h : Profile s) (i) : s i ≤ 1 :=
  (single_le_sum (f := s) (fun j _ => (h.pos j).le) (mem_univ i)).trans h.sum.le

def tied (s : Fin d → ℝ) := (pairs d).filter fun z => s z.1 = s z.2
def beta (s : Fin d → ℝ) := ((d:ℝ) - 1 + (tied s).card)/2

theorem pairs_card (d : ℕ) : (pairs d).card = offset d := by
  rw [pairs,card_filter,Fintype.sum_prod_type,offset]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter,← Fin.card_Ioi]
  congr 1
  ext; simp

def scale (N : ℕ) (s : Fin d → ℝ) (z : Fin d × Fin d) :=
  if s z.1 = s z.2 then √N else (N:ℝ)

def diff (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) (z : Fin d × Fin d) :=
  ((u z.1:ℝ)-u z.2) / scale N s z

def delta (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) :=
  ∑ i, -(((u i:ℝ) - N * s i + 1/2) * log (s i))

def excess (N : ℕ) (s : Fin d → ℝ) (u : Fin d → ℕ) :=
  delta N s u - beta s * log N

def surplus (N : ℕ) := log N.factorial - (((N:ℝ)+1/2)*log N - N)

theorem diff_pos (hn : 0 < N) (hu : StrictAnti u) (s : Fin d → ℝ)
    {z : Fin d × Fin d} (hz : z ∈ pairs d) : 0 < diff N s u z := by
  have h : (u z.2:ℝ) < u z.1 := by exact_mod_cast hu (mem_filter.mp hz).2
  exact div_pos (sub_pos.mpr h) (by unfold scale; split <;> positivity)

theorem scale_logs (s : Fin d → ℝ) (N : ℕ) :
    ∑ z ∈ pairs d, log (scale N s z) = offset d * log N - (tied s).card * (log N/2) := by
  have h (z : Fin d × Fin d) : log (scale N s z) = log N -
      (if s z.1 = s z.2 then 1 else 0) * (log N/2) := by
    unfold scale
    split
    · rw [log_sqrt (by positivity)]; ring
    · ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,pairs_card,← sum_mul,sum_boole]
  rfl

theorem centered_hook (hn : 0 < N) (hu : FullSize N u) (h : Profile s) :
    score N u - N*entropy s = excess N s u + surplus N +
      (∑ z ∈ pairs d, log (diff N s u z)) - ∑ i, residual N (u i) (s i) := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hgap : (∑ z ∈ pairs d, log (diff N s u z)) =
      (∑ z ∈ pairs d, log ((u z.1:ℝ) - u z.2)) - ∑ z ∈ pairs d, log (scale N s z) := by
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun z hz => log_div (sub_ne_zero.mpr ?_) ?_
    · exact ne_of_gt (by exact_mod_cast hu.1 (mem_filter.mp hz).2)
    · unfold scale; split <;> positivity
  have ht : (∑ i, (u i:ℝ)) = N + (offset d:ℝ) := by exact_mod_cast hu.2
  have hr (i : Fin d) : residual N (u i) (s i) =
      log (u i).factorial - ((u i:ℝ)*log N + log N/2) -
      (((u i:ℝ)-N*s i+1/2)*log (s i)) - N*(s i * log (s i)) + N*s i := by
    unfold residual
    rw [log_mul hN.ne' (h.pos i).ne']
    ring
  rw [hgap,scale_logs]
  unfold score Hook.logHook excess surplus delta beta entropy
  simp_rw [hr]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    ← sum_mul,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,←mul_sum,h.sum,sum_neg_distrib,sum_neg_distrib]
  ring

end OsculatingCongruences.Jet.Cost
