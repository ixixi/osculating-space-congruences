module
public import OsculatingCongruences.ArithmeticHeight
public import OsculatingCongruences.ArithmeticRadius
public import OsculatingCongruences.AsymptoticHeight

/-! The logarithmic gap survives in the quotient, already for jets of order zero. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Jet.Rate Representation Witness Finset Real Filter

variable {n N : ℕ} {t ρ θ : ℝ}

theorem high_iff {m : SquareModel n N} (hh : m.HookSizes)
    {v : ShapeIndex n} (hv : Antitone v) (hs : (∑ i,v i) = N) :
    cutoffT t N < m.size v ↔ N*t < score N (shifted v) := by
  have h := hh _ (shift_valid hv hs)
  rw [unshift] at h
  rw [cutoffT,Nat.floor_lt (exp_pos _).le,← h.2,lt_log_iff_exp_lt (Nat.cast_pos.mpr h.1)]

/-- The same exponent works for every prime and every height. -/
def ExactGap (n N T e : ℕ) : Prop :=
  ∀ (p a : ℕ) [_hp : Fact p.Prime],
    let Y := power (Fin N) (heightMatrix n p a)
    ratMat Y ∉ lowSpan Orbit T ∧ G (lowSpan Orbit T) Y / F Orbit T Y = p^(a*e) ∧
    (G (lowSpan Orbit T) Y / F Orbit T Y).factorization p = a*e

def gapCoeff (n : ℕ) (θ : ℝ) := (n:ℝ)*(n+3)/(4*θ)

theorem gap_law (hp : 0 < ρ) (hs : ρ < 1)
    (he : θ = log (((n:ℝ)+1)*(1-ρ)/ρ)) (hθ : 0 < θ)
    (ht : t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1))
    (hlaw : Jet.Cost.HeightLaw n t ρ θ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ m : SquareModel n N, m.HookSizes →
      ∃ e : ℕ, |(e:ℝ) - gapCoeff n θ * log N| ≤ C ∧ ExactGap n N (cutoffT t N) e := by
  obtain ⟨C,hC⟩ := hlaw
  have hθ' : 0 < log (((n+1:ℕ):ℝ)*(1-ρ)/ρ) := by simpa [he] using hθ
  obtain ⟨D,hD⟩ := radius (Nat.succ_pos n) hp hs hθ' (by simpa using ht :
    t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n+1:ℕ):ℝ))
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with N hN hN'
  intro m hh
  obtain ⟨v,hv,hsize,htv,hmin,hv'⟩ := hN
  obtain ⟨r,hr,hr',hr''⟩ := hN'
  have hg := (high_iff hh hv hsize).mpr htv
  have hm u (hu : Antitone u) (hsu : (∑ i,u i) = N) (htu : cutoffT t N < m.size u) :=
    hmin u hu hsu ((high_iff hh hu hsu).mp htu)
  have h (p a : ℕ) [Fact p.Prime] := height p a hr hr' hv hsize hg hm
  obtain ⟨ho,hf,hg',_⟩ := h 2 1
  have hd := Descent.divisibility ((fixed_ratMat_iff _).mpr (power_fixed _ _)) ho
  rw [hf,hg',one_mul,one_mul] at hd
  have hrm := (Nat.pow_dvd_pow_iff_le_right (show 1 < 2 by decide)).mp hd
  refine ⟨N-v 0-r,?_,?_⟩
  · rw [Nat.cast_sub hrm,gapCoeff]
    rw [Nat.cast_succ,← he] at hr''
    have eq : (n:ℝ)*(n+3)/(4*θ)*log N =
        ((n+2:ℝ)*(n+1)/(4*θ))*log N - log N/(2*θ) := by field_simp; ring
    rw [eq,abs_le]
    rw [abs_le] at hv' hr''
    constructor <;> linarith only [hv'.1,hv'.2,hr''.1,hr''.2]
  · intro p a hp'
    obtain ⟨hx,_,_,hq⟩ := h p a
    exact ⟨hx,hq,by rw [hq,Nat.factorization_pow_self hp'.out]⟩

def NoBound (n N T : ℕ) : Prop :=
  ∀ D : ℕ, ∃ X : Matrix (Row n) (Row n) ℤ, content X = 1 ∧
    (ratMat X).rank = Fintype.card (Row n) ∧
    let Y := power (Fin N) X
    ratMat Y ∈ jet (Fin N) (ratMat X) 0 ∧
    (ratMat Y).rank = Fintype.card (Fin N → Row n) ∧ ratMat Y ∉ lowSpan Orbit T ∧
    D * F Orbit T Y < G (lowSpan Orbit T) Y

theorem no_bound {e T : ℕ} (he : 0 < e) (hg : ExactGap n N T e) : NoBound n N T := by
  intro D
  let X := heightMatrix n 2 D
  let Y := power (Fin N) X
  obtain ⟨ho,hq,_⟩ := hg 2 D
  have hr : (ratMat X).rank = Fintype.card (Row n) :=
    diagonal_rank fun _ => pow_ne_zero _ (by norm_num)
  refine ⟨X,?_,hr,?_,?_,ho,?_⟩
  · have hc := content_dvd X 0 0
    rw [Int.natCast_dvd] at hc
    simpa [X,heightMatrix,heightCost] using hc
  · rw [power_rat]
    exact power_mem _ _ _
  · rw [power_rat]
    exact power_full _ hr
  · have hd := Descent.divisibility ((fixed_ratMat_iff _).mpr (power_fixed _ _)) ho
    rw [mul_comm D,← Nat.lt_div_iff_mul_lt' hd,hq]
    exact Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right D he))

theorem nonuniform (hn : 0 < n) (hp : 0 < ρ) (hs : ρ < 1)
    (he : θ = log (((n:ℝ)+1)*(1-ρ)/ρ)) (hθ : 0 < θ)
    (ht : t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1))
    (hlaw : Jet.Cost.HeightLaw n t ρ θ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : SquareModel n N, m.HookSizes → NoBound n N (cutoffT t N) := by
  obtain ⟨C,hC⟩ := gap_law hp hs he hθ ht hlaw
  have hc : 0 < gapCoeff n θ := by unfold gapCoeff; positivity
  have hlim : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC,hlim.eventually (eventually_gt_atTop (C/gapCoeff n θ))] with N hN hx
  intro m hh
  obtain ⟨e,he,hg⟩ := hN m hh
  apply no_bound _ hg
  rw [div_lt_iff₀ hc] at hx
  rw [abs_le] at he
  exact_mod_cast (show (0:ℝ) < e by linarith only [he.1,hx])

end OsculatingCongruences.Arithmetic
