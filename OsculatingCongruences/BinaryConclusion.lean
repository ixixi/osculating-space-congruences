module
public import OsculatingCongruences.TwoFiniteChartDirect
public import OsculatingCongruences.TwoFiniteRestriction
public import OsculatingCongruences.TwoFiniteConsecutive
public import OsculatingCongruences.TwoFiniteSeries
public import OsculatingCongruences.TwoRealizationSpan
public import OsculatingCongruences.UniformConclusion
public import OsculatingCongruences.WitnessBounds

/-! Binary conclusions with the square and rectangular representations constructed. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Jet Jet.Rect Jet.Uniform Filter Critical Finset

variable {N T m k : ℕ} {B ι : Type} [Fintype B] [Fintype ι]
  {Z : ι → Mat (Fin 2) B} {s : ι → ℕ}

theorem finite_cutoff (ht : 1 ≤ T) (h : ∃ i, 2*i ≤ N ∧ T < Two.mult N i) :
    ∃ m r, Band N T m r ∧ ∀ (B : Type) [Fintype B] (X : Mat (Fin 2) B), X.rank = 2 →
      (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
      ∀ k, (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
        (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) := by
  obtain ⟨m,r,hb⟩ := band_exists h
  exact ⟨m,r,hb,fun _ _ _ hr => ⟨(direct_upper (realization N) ht hb hr (Nat.lt_succ_self _)).1,
    direct_sharp (realization N) ht hb hr⟩⟩

theorem mixed_transported (hpos : 0 < m) (hm : 2*m ≤ N) (ht : T < Two.mult N m)
    (hl : ∀ i : ℕ, i < m → Two.mult N i ≤ T) {X : Mat (Fin 2) B} (hr : X.rank = 2) :
    let u := N-2*m+1
    let Y := Two.mixed N u * power (Fin N) X
    Y ∈ jet (Fin N) X u ⊓ lowSpan Orbit T ∧
    T < (N-2*m+2) * Two.mult N (m-1) ∧ (N-2*m+2) * Two.mult N (m-1) ≤ Y.rank := by
  obtain ⟨hj,hL,h1,h2⟩ := Two.mixed_quantitative (realization N).toCoordinates
    (realization N).fixed hpos hm ht hl
  have h := jet_mul X hj
  rw [Matrix.one_mul] at h
  refine ⟨⟨h,low_mul X hL⟩,h1,?_⟩
  exact h2.trans_eq (rank_mul_power (show X.rank = Fintype.card (Fin 2) by simpa using hr) _).symm

theorem cutoff_from_probes [DecidableEq B] (hi : Two.Interval N T m)
    {M : Mat (Fin 2) B} (hr : M.rank = 2) :
    BoundedRatio Orbit T (jet (Fin N) M k) ↔ k ≤ N-2*m :=
  Two.Pieri.cutoff (Two.Pieri.realization B N) hi (realization N).toCoordinates
    (realization N).fixed (Construction.split B N) hr

theorem simultaneous (ht : 1 ≤ T) (hi : Two.Interval N T m)
    (B : Type) [Fintype B] [DecidableEq B] : Uniform.Complete N T (N-2*m) (Fin 2) B := by
  refine Uniform.combine ?_ ?_
  · intro ι _ X s hr hd hs hp
    exact Uniform.separate (tail_support (realization N) hi.2.1 hi.2.2.1 (Equiv.refl (Row 0)))
      (by simp [Multi.Gap]) hr hd (by simpa [Representation.free] using hs) (by omega) hp
  intro X hr k hk
  exact direct_mixed (realization N) ht hi.2.1 (hi.2.2.1 _ le_rfl hi.2.1) hi.2.2.2
    (by simpa using hr) hk

theorem uniform {c : ℝ} (hc : c < Real.log 2) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ Real.exp (N*c) →
      ∃ m, Two.Interval N T m ∧ ∀ (B : Type) [Fintype B] [DecidableEq B],
        Uniform.Complete N T (N-2*m) (Fin 2) B := by
  filter_upwards [binary_thresholds hc] with N h
  intro T ht he
  obtain ⟨m,hi⟩ := h T ht he
  exact ⟨m,hi,simultaneous ht hi⟩

theorem fixed_rate {t : ℝ} (ht : 0 ≤ t) (hu : t < Real.log 2) :
    ∀ᶠ N in atTop, ∃ m, Two.Interval N (Rate.cutoffT t N) m ∧
      ∀ (B : Type) [Fintype B] (X : Mat (Fin 2) B),
        X.rank = 2 → Sharp N (Rate.cutoffT t N) (N-2*m) X := by
  filter_upwards [direct_fixed_rate ht hu] with N h
  obtain ⟨m,hi,h⟩ := h
  exact ⟨m,hi,h (realization N)⟩

open TwoFinite in
theorem critical_line (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2)
    {a b : ι} (hab : a ≠ b) :
    let W := Multi.space (Fin N) Z s
    let U := W ⊓ lowSpan Orbit T
    (U ≠ ⊥ ↔ Collinear Z ∧ CommonRows Z) ∧
    (Collinear Z ∧ CommonRows Z → Module.finrank ℚ ↥U = 1) ∧
    (∀ V ∈ U, V ≠ 0 → V.rank ≤ 2 * ∑ i ∈ range m, N.choose i ∧
      (BoundedRatio Orbit T W ↔ V.rank ≤ T)) :=
  direct_binary_line (realization N) hi hk hr hd hp hs hab

theorem contrast (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = 8) {a b : ι} (hab : a ≠ b) :
    BoundedRatio Orbit 2 (Multi.space (Fin 8) Z s) ∧
      ∀ M : Mat (Fin 2) B, M.rank = 2 → ¬ BoundedRatio Orbit 2 (jet (Fin 8) M 7) :=
  TwoFinite.direct_contrast (realization 8) hr hd hp hs hab

end OsculatingCongruences.Binary
