module
public import OsculatingCongruences.AsymptoticWidth
public import OsculatingCongruences.ClassicalBase

/-! Bounds on actual parts, with common constants for all optimizing diagrams. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape Representation

variable {d n N : ℕ} {s c : Fin d → ℝ} {u : Fin d → ℕ} {t θ D ε : ℝ}

theorem Gibbs.normalized (h : Gibbs c s t θ) (i : Fin d) :
    s i = exp (-θ*c i) / ∑ j, exp (-θ*c j) := by
  obtain ⟨a,ha⟩ := h.affine
  have he (j) : s j = exp a * exp (-θ*c j) := by
    rw [← exp_add, show a + -θ*c j = a - θ*c j by ring,← ha,exp_log (h.pos j)]
  have hn : exp a * ∑ j, exp (-θ*c j) = 1 := by
    rw [mul_sum,← h.sum]
    exact sum_congr rfl fun j _ => (he j).symm
  have hs : (∑ j, exp (-θ*c j)) ≠ 0 := right_ne_zero_of_mul_eq_one hn
  rw [eq_div_iff hs, he, mul_right_comm, hn, one_mul]

def Rows (N : ℕ) (c s : Fin d → ℝ) (v : Fin d → ℕ) (B δ : ℝ) : Prop :=
  (∀ i, |(v i:ℝ)-N*s i| ≤ B*√N) ∧
  ∀ i j, i < j → c i = c j →
    δ*√N ≤ (v i:ℝ)-v j ∧ (v i:ℝ)-v j ≤ 2*B*√N

theorem actual_rows (h : Gibbs c s t θ) (hv : FullSize N u)
    (hN : 1 ≤ √N) (hδ : 2*(d:ℝ) ≤ ε * √N)
    (hu : ∀ i, (shift N (u i) (s i))^2 ≤ D)
    (hg : ∀ z ∈ pairs d, ε ≤ diff N s u z) :
    Rows N c s (part u) (√D + d) (ε/2) := by
  have hn : 0 < √N := by linarith
  have off (i : Fin d) : (part u i:ℝ) + ((d-1-i.val:ℕ):ℝ) = u i :=
    by exact_mod_cast part_eq hv.1 i
  have lim (i : Fin d) : ((d-1-i.val:ℕ):ℝ) + 1 ≤ d := by exact_mod_cast (show d-1-i.val+1 ≤ d by omega)
  have hh (i) : |(part u i:ℝ) - N*s i| ≤ (√D+d)*√N := by
    have hx := sqrt_le_sqrt (hu i)
    rw [sqrt_sq_eq_abs,shift,abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le] at hx
    have h₁ : 0 ≤ ((d-1-i.val:ℕ):ℝ) := by positivity
    have h₂ : (d:ℝ) ≤ d*√N := le_mul_of_one_le_right (by positivity) hN
    rw [abs_le,add_mul]
    constructor <;> linarith [off i,lim i]
  refine ⟨hh,fun i j hij he => ?_⟩
  have hi := hg (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩)
  have eq := (h.eqv i j).mpr he
  simp only [diff,scale,eq,ite_true] at hi
  rw [le_div_iff₀ hn] at hi
  have hj := (abs_le.mp (hh j)).1
  rw [← eq] at hj
  constructor
  · linarith [off i,off j,lim i,show 0 ≤ ((d-1-j.val:ℕ):ℝ) by positivity]
  · linarith [(abs_le.mp (hh i)).2]

theorem scales (d : ℕ) (h : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ √N ∧ 2*(d:ℝ) ≤ ε * √N := by
  filter_upwards [sqrt_limit.eventually (eventually_ge_atTop 1),
    sqrt_limit.eventually (eventually_ge_atTop (2*d/ε))] with N h1 h2
  exact ⟨h1,by rw [mul_comm ε]; exact (div_le_iff₀ h).mp h2⟩

theorem optimizer_rows (h : Gibbs c s t θ) {p q} (hc : c p < c q) :
    ∃ C B δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, (∃ u, Minimizes N c t u) ∧
      ∀ u, Minimizes N c t u → |error N c s θ u| ≤ C ∧ Rows N c s (part u) B δ := by
  obtain ⟨C,D,ε,hε,hb⟩ := linear_cost h hc
  refine ⟨C,√D+d,ε/2,by positivity,?_⟩
  filter_upwards [hb,scales d hε] with N hN hs
  refine ⟨hN.1,fun u hu => ?_⟩
  obtain ⟨he,h₁,h₂⟩ := hN.2 u hu
  exact ⟨he,actual_rows h hu.1 hs.1 hs.2 h₁ h₂⟩

theorem middle_rows (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ x C B δ : ℝ, 0 < x ∧ x < 1 ∧ entropy (tilt 0 (Fin.last (n+1)) x) = t ∧ 0 < δ ∧
      ∀ᶠ N in atTop, ∀ v, Optimal N 0 (Fin.last (n+1)) t v →
        |(width 0 (Fin.last (n+1)) v:ℝ) - N*((1-x^2)/(1+n*x+x^2)) +
          ((n+2:ℝ)^2-3*(n+2)+4)/(4*log (1/x))*log N| ≤ C ∧
        ∀ i j, 0 < i → i < j → j < Fin.last (n+1) →
          δ * √N ≤ (part v i:ℝ) - part v j ∧ (part v i:ℝ) - part v j ≤ B*√N := by
  obtain ⟨x,C,D,ε,hx,h1,he,hε,hb⟩ := max_width n ht ht'
  refine ⟨x,C,2*(√D+((n+2:ℕ):ℝ)),ε/2,hx,h1,he,by positivity,?_⟩
  filter_upwards [hb,scales (n+2) hε] with N hN hs v hv
  obtain ⟨ha,hu,hg⟩ := hN v hv
  refine ⟨ha,fun i j hi hij hj => ?_⟩
  refine (actual_rows (wlaw n hx h1 he) hv.1 hs.1 hs.2 hu hg).2 i j hij ?_
  simp [wcost,hi.ne',(hi.trans hij).ne',hj.ne,(hij.trans hj).ne]

open Schur

theorem Gibbs.of_normalized (hm : Monotone c) (hp : Fin d)
    (hn : ∀ i, s i = exp (-θ*c i) / ∑ j, exp (-θ*c j)) (hθ : 0 < θ)
    (ht : entropy s = t) : Gibbs c s t θ := by
  have hz : 0 < ∑ j, exp (-θ*c j) := sum_pos' (fun j _ => (exp_pos _).le)
    ⟨hp,mem_univ _,exp_pos _⟩
  refine ⟨⟨fun i => by rw [hn]; positivity,?_,?_⟩,hθ,ht, -log (∑ j, exp (-θ*c j)),?_⟩
  · simp only [hn,← sum_div,div_self hz.ne']
  · intro i j hij
    rw [hn j,hn i]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hm hij) (neg_nonpos.mpr hθ.le))) hz.le
  · intro i
    rw [hn,log_div (exp_pos _).ne' hz.ne',log_exp]
    ring

variable (S : System N (Label d N))

def Cheapest (c : Fin d → ℝ) (t : ℝ) (v : Label d N) :=
  cutoffT t N < S.width v ∧ ∀ w, cutoffT t N < S.width w →
    (∑ i, c i * (v.val i:ℝ)) ≤ ∑ i, c i * (w.val i:ℝ)

def Widest (p q : Fin d) (t : ℝ) (v : Label d N) :=
  cutoffT t N < S.width v ∧ ∀ w, cutoffT t N < S.width w →
    w.val p - w.val q ≤ v.val p - v.val q

theorem cheapest_iff (hf : S.Frobenius) (v : Label d N) :
    Cheapest S c t v ↔ Minimizes N c t v.rows := by
  have he (p : Label d N) := high_iff (t := t) (S.positive p) (S.logWidth hf p)
  constructor
  · rintro ⟨hh,hl⟩
    refine ⟨v.full,(he v).mp hh,fun w hw ht => ?_⟩
    let p : Label d N := ⟨part w,part_anti hw.1,hw.total⟩
    have hh' : p.rows = w := funext (part_eq hw.1)
    rw [value,v.unshift]
    exact hl p ((he p).mpr (hh' ▸ ht : N*t < score N p.rows))
  · rintro ⟨_,hh,hl⟩
    refine ⟨(he v).mpr hh,fun w hw => ?_⟩
    simpa only [value,v.unshift,w.unshift] using hl w.rows w.full ((he w).mp hw)

theorem widest_iff (hf : S.Frobenius) (v : Label d N) {p q : Fin d} (hpq : p ≤ q) :
    Widest S p q t v ↔ Optimal N p q t v.rows := by
  have he (z : Label d N) := high_iff (t := t) (S.positive z) (S.logWidth hf z)
  constructor
  · rintro ⟨hh,hl⟩
    refine ⟨v.full,(he v).mp hh,fun w hw ht => ?_⟩
    let z : Label d N := ⟨part w,part_anti hw.1,hw.total⟩
    have hh' : z.rows = w := funext (part_eq hw.1)
    rw [shifted_width hw.1 hpq,shifted_width v.full.1 hpq,width,width,v.unshift]
    exact Nat.add_le_add_right (hl z ((he z).mpr (by rw [hh']; exact ht))) _
  · rintro ⟨_,hh,hl⟩
    refine ⟨(he v).mpr hh,fun w hw => ?_⟩
    have := hl w.rows w.full ((he w).mp hw)
    rw [shifted_width w.full.1 hpq,shifted_width v.full.1 hpq,width,width,v.unshift,w.unshift] at this
    exact Nat.le_of_add_le_add_right this

theorem diagram_cost {p q : Fin d} (hc : Monotone c) (hp : ∀ i, i ≠ p → c p < c i)
    (hq : q ≠ p) (ht : 0 < t) (ht' : t < log d) :
    ∃ s θ, 0 < θ ∧ entropy s = t ∧ (∀ i, s i = exp (-θ*c i) / ∑ j, exp (-θ*c j)) ∧
      (∀ r : Fin d → ℝ, ∀ φ : ℝ, 0 < φ → entropy r = t →
        (∀ i, r i = exp (-φ*c i) / ∑ j, exp (-φ*c j)) → s = r ∧ θ = φ) ∧
      ∃ C B δ : ℝ, 0 < δ ∧ 0 < B ∧
        ∀ᶠ N : ℕ in atTop, ∀ S : System N (Label d N), S.Frobenius →
          (∃ v, Cheapest S c t v) ∧ ∀ v, Cheapest S c t v →
          |(∑ i, c i * (v.val i:ℝ)) - N*mean c s - beta c / θ * log N| ≤ C ∧ Rows N c s v.val B δ := by
  obtain ⟨s,θ,h⟩ := gibbs hc hp ht ht'
  refine ⟨s,θ,h.angle,h.ent,h.normalized,fun r φ hφ hr hn =>
    h.unique (Gibbs.of_normalized hc p hn hφ hr) (hp q hq),?_⟩
  obtain ⟨C,B,δ,hδ,hb⟩ := optimizer_rows h (hp q hq)
  refine ⟨C,max 1 B,δ,hδ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hb] with N hN S hf
  constructor
  · obtain ⟨u,hu⟩ := hN.1
    let v : Label d N := ⟨part u,part_anti hu.1.1,hu.1.total⟩
    have hv : v.rows = u := funext (part_eq hu.1.1)
    exact ⟨v,(cheapest_iff S hf v).mpr (by rw [hv]; exact hu)⟩
  · intro v hv
    have hh := hN.2 v.rows ((cheapest_iff S hf v).mp hv)
    rw [error,value,v.unshift] at hh
    refine ⟨hh.1,fun i => (hh.2.1 i).trans ?_,fun i j hij he => ?_⟩
    · gcongr; exact le_max_right _ _
    · have hx := hh.2.2 i j hij he
      exact ⟨hx.1,hx.2.trans (by gcongr; exact le_max_right _ _)⟩

theorem diagram_width (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ x C B δ : ℝ, 0 < x ∧ x < 1 ∧ entropy (tilt 0 (Fin.last (n+1)) x) = t ∧ 0 < δ ∧
      0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ S : System N (Label (n+2) N), S.Frobenius →
        ∀ v, Widest S 0 (Fin.last (n+1)) t v →
        |((v.val 0 - v.val (Fin.last (n+1)):ℕ):ℝ) - N*((1-x^2)/(1+n*x+x^2)) +
          ((n+2:ℝ)^2-3*(n+2)+4)/(4*log (1/x))*log N| ≤ C ∧
        ∀ i j, 0 < i → i < j → j < Fin.last (n+1) →
          δ * √N ≤ (v.val i:ℝ) - v.val j ∧ (v.val i:ℝ) - v.val j ≤ B*√N := by
  obtain ⟨x,C,B,δ,hx,h1,he,hδ,hb⟩ := middle_rows n ht ht'
  refine ⟨x,C,max 1 B,δ,hx,h1,he,hδ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hb] with N hN S hf v hv
  have hh := hN v.rows ((widest_iff S hf v (Fin.zero_le _)).mp hv)
  rw [width,v.unshift] at hh
  refine ⟨hh.1,fun i j hi hij hj => ?_⟩
  have hx' := hh.2 i j hi hij hj
  exact ⟨hx'.1,hx'.2.trans (by gcongr; exact le_max_right _ _)⟩

end OsculatingCongruences.Jet.Cost
