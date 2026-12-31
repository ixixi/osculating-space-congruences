module
public import OsculatingCongruences.SchurConclusion

/-! Finite tests and asymptotics stated directly in terms of diagrams and their degrees. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.SpechtTheorem
open Jet Jet.Rect Jet.Rate Jet.Cost Jet.Uniform Filter Topology Real Finset Representation Witness
variable {d n N T : ℕ} {c : Fin d → ℝ} {t : ℝ}

/-- Minimize the cost of the unshifted parts among all high diagrams. -/
def LeastCost (c : Fin d → ℝ) (t : ℝ) (v : Label d N) :=
  cutoffT t N < degree N v.rows ∧ ∀ w : Label d N, cutoffT t N < degree N w.rows →
    (∑ i, c i * (v.val i:ℝ)) ≤ ∑ i, c i * (w.val i:ℝ)

/-- Maximize the difference between two parts among all high diagrams. -/
def GreatestWidth (p q : Fin d) (t : ℝ) (v : Label d N) :=
  cutoffT t N < degree N v.rows ∧ ∀ w : Label d N, cutoffT t N < degree N w.rows →
    w.val p - w.val q ≤ v.val p - v.val q

theorem diagram_cost {p q : Fin d} (hc : Monotone c) (hp : ∀ i, i ≠ p → c p < c i)
    (hq : q ≠ p) (ht : 0 < t) (ht' : t < log d) :
    ∃ s θ, 0 < θ ∧ entropy s = t ∧ (∀ i, s i = exp (-θ*c i) / ∑ j, exp (-θ*c j)) ∧
      (∀ r : Fin d → ℝ, ∀ φ : ℝ, 0 < φ → entropy r = t →
        (∀ i, r i = exp (-φ*c i) / ∑ j, exp (-φ*c j)) → s = r ∧ θ = φ) ∧
      ∃ C B δ : ℝ, 0 < δ ∧ 0 < B ∧
        ∀ᶠ N : ℕ in atTop,
          (∃ v : Label d N, LeastCost c t v) ∧ ∀ v : Label d N, LeastCost c t v →
          |(∑ i, c i * (v.val i:ℝ)) - N*mean c s - beta c / θ * log N| ≤ C ∧ Rows N c s v.val B δ := by
  obtain ⟨s,θ,hθ,he,hn,hu,C,B,δ,hδ,hB,h⟩ := Cost.diagram_cost hc hp hq ht ht'
  refine ⟨s,θ,hθ,he,hn,hu,C,B,δ,hδ,hB,?_⟩
  filter_upwards [h] with N hN
  simpa only [Cost.Cheapest, LeastCost, (data d N).degree_eq (dimensions d N)] using
    hN _ (dimensions d N)

theorem diagram_width (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ x C B δ : ℝ, 0 < x ∧ x < 1 ∧ entropy (tilt 0 (Fin.last (n+1)) x) = t ∧ 0 < δ ∧
      0 < B ∧ ∀ᶠ N : ℕ in atTop,
        ∀ v : Label (n+2) N, GreatestWidth 0 (Fin.last (n+1)) t v →
        |((v.val 0 - v.val (Fin.last (n+1)):ℕ):ℝ) - N*((1-x^2)/(1+n*x+x^2)) +
          ((n+2:ℝ)^2-3*(n+2)+4)/(4*log (1/x))*log N| ≤ C ∧
        ∀ i j, 0 < i → i < j → j < Fin.last (n+1) →
          δ * √N ≤ (v.val i:ℝ) - v.val j ∧ (v.val i:ℝ) - v.val j ≤ B*√N := by
  obtain ⟨x,C,B,δ,hx,h1,he,hδ,hB,h⟩ := Cost.diagram_width n ht ht'
  refine ⟨x,C,B,δ,hx,h1,he,hδ,hB,?_⟩
  filter_upwards [h] with N hN
  simpa only [Cost.Widest, GreatestWidth, (data (n+2) N).degree_eq (dimensions (n+2) N)] using
    hN _ (dimensions (n+2) N)

open Jet.Multi

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq A] [DecidableEq B]
  {u : Pieri.Weight n} {X : ι → Matrix A B ℚ} {s : ι → ℕ} {D R : ℝ}

theorem any_shape (e : A ≃ Row (n+1)) (hb : Fintype.card A ≤ Fintype.card B)
    (hu : FullSize N u)
    (ht : 0 < T) (ht' : T < degree N u)
    (hd : 1 < D) (hg : ∀ i j, i < j → D ≤ (u i:ℝ) - u j)
    (hc : 4*((N:ℝ)+(n+3:ℕ))*(pairs (n+3)).card * (log D / (D-1)) ≤ R)
    (he : ∀ i, first n < i → i < last n → (u (last n):ℝ)+R ≤ u i ∧
      (u i:ℝ) ≤ (u (first n):ℝ)-R)
    (hgap : ((n+3)^2-1)*(width (second n) (penult n) u-1) ≤
       width (first n) (second n) u + width (penult n) (last n) u)
    (hr : ∀ i, (X i).rank = Fintype.card A) (hx : Distinct X)
    (hs : ∑ i, s i ≤ width (first n) (last n) u+1) (hpos : ∀ i, 0 < s i) :
    Separates N T X s := by
  refine Uniform.any_shape (model e hb N) (model_hook e hb N) hu ht ?_ hd hg hc he hgap hr hx hs hpos
  rw [← formula u hu] at ht'
  exact ht'

theorem sparse_all (n : ℕ) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ N in atTop, (∃ v, Optimal N (first n) (last n) (τ N) v) ∧
      ∀ v, Optimal N (first n) (last n) (τ N) v →
        ∃ l, Layout v (last n) l ∧
          Gap (free (n+1) (width (first n) (second n) v) 0) l ∧
          ∀ {A B : Type} [Fintype A] [Fintype B] (e : A ≃ Row (n+1)),
            Fintype.card A ≤ Fintype.card B →
            Support (Fin N) (cutoffT (τ N) N) e (part v (last n))
              (free (n+1) (width (first n) (second n) v) 0) l B := by
  classical
  filter_upwards [Uniform.sparse_all n ht] with N h
  refine ⟨h.1,fun v hv => ?_⟩
  obtain ⟨l,hl,hg,hs⟩ := h.2 v hv
  exact ⟨l,hl,hg,fun e hb => hs (model e hb N) (model_hook e hb N)⟩

end OsculatingCongruences.Schur.SpechtTheorem
