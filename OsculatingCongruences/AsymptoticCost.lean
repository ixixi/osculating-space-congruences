module
public import OsculatingCongruences.AsymptoticLaw

/-! Linear costs of partitions, in the unshifted coordinates. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

variable {c : Fin d → ℝ} {t θ : ℝ}

def value (c : Fin d → ℝ) (u : Fin d → ℕ) := ∑ i, c i * part u i
def mean (c s : Fin d → ℝ) := ∑ i, c i * s i
def adjust (s : Fin d → ℝ) :=
  ∑ i, -((((d-1-i.val:ℕ):ℝ)+1/2) * log (s i))
def error (N : ℕ) (c s : Fin d → ℝ) (θ : ℝ) (u : Fin d → ℕ) :=
  value c u - N*mean c s - beta c / θ * log N
def Minimizes (N : ℕ) (c : Fin d → ℝ) (t : ℝ) (u : Fin d → ℕ) :=
  FullSize N u ∧ N*t < score N u ∧ ∀ v, FullSize N v → N*t < score N v → value c u ≤ value c v

theorem Gibbs.beta_eq (h : Gibbs c s t θ) : beta s = beta c := by
  simp only [beta,tied,h.eqv]

theorem centered_cost (h : Gibbs c s t θ) (hu : FullSize N u) :
    excess N s u = θ*error N c s θ u + adjust s := by
  obtain ⟨a,ha⟩ := h.affine
  have he (i) : -(((u i:ℝ)-N*s i+1/2)*log (s i)) =
      θ*(c i * part u i - N*(c i*s i)) - a*((part u i:ℝ)-N*s i)
        + -((((d-1-i.val:ℕ):ℝ)+1/2) * log (s i)) := by
    rw [ha,show (u i:ℝ) = part u i + ((d-1-i.val:ℕ):ℝ) by exact_mod_cast (part_eq hu.1 i).symm]
    ring
  have ht : (∑ i, (part u i:ℝ)) = N := by exact_mod_cast hu.total
  unfold excess delta error adjust value mean
  simp_rw [he]
  rw [h.beta_eq,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
    sum_sub_distrib,sum_sub_distrib,ht,←mul_sum,←mul_sum,h.sum]
  have hn := h.angle.ne'
  field_simp
  ring_nf

theorem minimize (c : Fin d → ℝ) (h : FullSize N u) (ht : N*t < score N u) :
    ∃ v, Minimizes N c t v := by
  classical
  let S := (finite_rows d N).toFinset.filter fun v => N*t < score N v
  have hs (v) : v ∈ S ↔ FullSize N v ∧ N*t < score N v := by simp [S]
  obtain ⟨v,hv,hm⟩ := exists_min_image S (value c) ⟨u,(hs u).mpr ⟨h,ht⟩⟩
  exact ⟨v,((hs v).mp hv).1,((hs v).mp hv).2,fun w hw he => hm w ((hs w).mpr ⟨hw,he⟩)⟩

theorem linear_cost (h : Gibbs c s t θ) {p q} (hc : c p < c q) :
    ∃ C D ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
      (∃ u, Minimizes N c t u) ∧
      ∀ u, Minimizes N c t u → |error N c s θ u| ≤ C ∧
        (∀ i, (shift N (u i) (s i))^2 ≤ D) ∧
        (∀ z ∈ pairs d, ε ≤ diff N s u z) := by
  obtain ⟨L,hL⟩ := attainable p q h.toProfile (h.strict hc)
  rw [h.ent] at hL
  let C := max ((bound s + adjust s)/θ) ((L - adjust s)/θ)
  refine ⟨C,16*(L + bound s),exp (log (scaleBound d) - (L + bound s)),exp_pos _,?_⟩
  filter_upwards [eventually_gt_atTop (offset d),hL] with N hn hN
  obtain ⟨v,hv,ht,he⟩ := hN
  refine ⟨minimize c hv ht,fun u hu => ?_⟩
  have hc' : excess N s u ≤ L := by
    apply le_trans _ he
    rw [centered_cost h hu.1, centered_cost h hv]
    unfold error
    exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (sub_le_sub_right (hu.2.2 v hv ht) _) _) h.angle.le) _
  have ht' := hu.2.1
  rw [← h.ent] at ht'
  obtain ⟨hl,hb,hg⟩ := control hn hu.1 h.toProfile ht'
  refine ⟨?_,fun i => (hb i).trans (by linarith),fun z hz => le_trans ?_ (hg z hz)⟩
  · rw [centered_cost h hu.1] at hl hc'
    rw [abs_le]
    have h₁ : (bound s + adjust s) / θ ≤ C := le_max_left _ _
    have h₂ : (L - adjust s) / θ ≤ C := le_max_right _ _
    rw [div_le_iff₀ h.angle] at h₁ h₂
    constructor <;> apply le_of_mul_le_mul_left _ h.angle <;> linarith
  · rw [exp_le_exp]
    linarith

end OsculatingCongruences.Jet.Cost
