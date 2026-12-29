module
public import OsculatingCongruences.AsymptoticFactorial
public import OsculatingCongruences.JetRows

/-! A geometric bound on the binomial tail and the local logarithmic estimate. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Real Jet.Cost Jet.Rate Finset

variable {N q k : ℕ} {ρ c t θ : ℝ}

def term (N q i : ℕ) := N.choose i * q^i
def volume (N q s : ℕ) := ∑ i ∈ range s, term N q i

theorem volume_succ (N q k : ℕ) :
    volume N q (k+1) = volume N q k + term N q k := sum_range_succ _ _

theorem volume_mono (N q : ℕ) : Monotone (volume N q) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

theorem term_step (hk : k+1 ≤ N)
    (h : (k:ℝ)+1 ≤ c*q*((N:ℝ)-k)) : (term N q k:ℝ) ≤ c*term N q (k+1) := by
  have he : (term N q (k+1):ℝ) * ((k:ℝ)+1) = term N q k * (q:ℝ) * ((N:ℝ)-k) := by
    have he' : term N q (k+1) * (k+1) = term N q k * q * (N-k) := by
      unfold term
      calc
        _ = N.choose (k+1) * (k+1) * q^(k+1) := by ring
        _ = _ := by rw [Nat.choose_succ_right_eq]; ring
    have hh := congrArg (Nat.cast : ℕ → ℝ) he'
    simpa [Nat.cast_sub (show k ≤ N by omega)] using hh
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
  rw [mul_assoc c,he]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (term N q k:ℝ) by positivity)
  linarith only [hh]

theorem volume_bound (hk : k ≤ N) (hc : 0 ≤ c)
    (h : (k:ℝ) ≤ c*q*((N:ℝ)-k)) :
    (1-c)*(volume N q (k+1) : ℝ) ≤ term N q k := by
  induction k with
  | zero => simp [volume,term,hc]
  | succ k ih =>
    have hcq : 0 ≤ c*q := by positivity
    rw [Nat.cast_succ] at h
    have hh : (k:ℝ)+1 ≤ c*q*((N:ℝ)-k) := by linarith only [hcq,h]
    have ht := term_step hk hh
    have hs := ih (by omega) (by linarith only [hh])
    rw [volume_succ,Nat.cast_add]
    linarith only [hs,ht]

theorem term_log (hq : 0 < q) (hk : k ≤ N) :
    log (term N q k) = log N.factorial - log k.factorial - log (N-k).factorial +
      k*log (q:ℝ) := by
  have hc : 0 < (N.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have he : (N.factorial:ℝ) = (N.choose k:ℝ)*k.factorial*(N-k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  rw [term,Nat.cast_mul,Nat.cast_pow,log_mul hc.ne' (by positivity),log_pow,he,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

def radiusShift (N : ℕ) (ρ θ : ℝ) := N*ρ + log N/(2*θ)

def err (x : ℝ) := 3 + 2/x

theorem residual_close {s : ℝ} (hN : 0 < N) (hs : 0 < s) (hs' : s ≤ 1)
    (hk : k ≤ N) (hx : |(k:ℝ) - N*s| + 1 ≤ √N) :
    |residual N k s| ≤ err s := by
  have h : (shift N k s)^2 ≤ 1 := by
    unfold shift
    rw [div_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity),one_mul]
    have h' := abs_le.mp (show |(k:ℝ)-N*s| ≤ √N - 1 by linarith only [hx])
    nlinarith only [h'.1,h'.2,sq_sqrt (show 0 ≤ (N:ℝ) by positivity)]
  obtain ⟨hl,hu⟩ := residual_est hN (show k+1 ≤ 2*N by omega) hs hs'
  unfold err
  rw [show 2/s = 2*(1/s) by ring]
  rw [abs_le]
  constructor
  · linarith only [hl,sq_nonneg (shift N k s),show 0 < 1/s by positivity]
  · linarith only [hu,div_le_div_of_nonneg_right h hs.le]

theorem local_term (hq : 0 < q) (hp : 0 < ρ) (hs : ρ < 1)
    (hθ : θ = log ((q:ℝ)*(1-ρ)/ρ)) (ht : t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log (q:ℝ))
    (hθp : 0 < θ) (hN : 0 < N) (hk : k ≤ N) (hx : |(k:ℝ) - N*ρ| + 1 ≤ √N) :
    |log (term N q k) - (N*t + θ*((k:ℝ)-radiusShift N ρ θ) -
      (log ρ + log (1-ρ))/2)| ≤ 1 + err ρ + err (1-ρ) := by
  have hρ : 0 < 1-ρ := by linarith
  have h1 := residual_close hN hp hs.le hk hx
  have h2 : |residual N (N-k) (1-ρ)| ≤ err (1-ρ) := by
    apply residual_close hN hρ (by linarith) (Nat.sub_le _ _)
    rw [Nat.cast_sub hk,show (N:ℝ)-k-N*(1-ρ) = -((k:ℝ)-N*ρ) by ring,abs_neg]
    exact hx
  have h0 := stirling N hN
  rw [abs_le] at h1 h2 ⊢
  rw [term_log hq hk,radiusShift,mul_sub θ,mul_add θ,show θ*(log N/(2*θ)) = log N/2 by field_simp,
    hθ,ht,log_div (by positivity) hp.ne',log_mul (by positivity) hρ.ne']
  unfold Jet.Cost.residual at h1 h2
  rw [log_mul (by positivity) hp.ne'] at h1
  rw [Nat.cast_sub hk,log_mul (by positivity) hρ.ne'] at h2
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

end OsculatingCongruences.Arithmetic
