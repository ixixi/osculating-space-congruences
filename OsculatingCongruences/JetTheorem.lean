module
public import OsculatingCongruences.Pieri
public import OsculatingCongruences.TwoPieri
public import OsculatingCongruences.WitnessHighest

/-! Fixed-rate cutoffs. Numerical choices precede the arbitrary column alphabet,
    block realizations, centre and order. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences
open Filter Matrix Witness Jet.Rate

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {n N k K T m : ℕ} {t : ℝ}

def Sharp (N T K : ℕ) (X : Matrix A B ℚ) : Prop :=
  (∀ Y ∈ jet (Fin N) X K, Y ∈ lowSpan Orbit T → Y = 0) ∧
  ∀ k, BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ K

theorem binary_sharp (h : Two.Interval N T m) (d : Two.Pieri.Data B N)
    (e : Two.Coordinates N) (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    (S : SplitBlocks (Orbit (I := Fin N) (A := Fin 2) (B := B)))
    {X : Matrix (Fin 2) B ℚ} (hr : X.rank = 2) :
    Sharp N T (N-2*m) X := by
  refine ⟨?_,fun _ => Two.Pieri.cutoff d h e hf S hr⟩
  let F := d.tests h.2.1
  have hg : F.gap := by simp [Jet.Tests.gap,F,Two.Pieri.Data.tests]
  have ht : F.high T := by
    intro i hi
    change T < d.split.width i
    have hw := d.width i
    exact lt_of_lt_of_eq (h.2.2.1 _ hi (d.valid i)) hw.symm
  have hc : N-2*m ≤ F.capacity := by simp [Jet.Tests.capacity,F,Two.Pieri.Data.tests]
  exact F.intersection hg ht (by simpa using hr : X.rank = Fintype.card (Fin 2)) hc

theorem binary_fixed_rate (ht : 0 ≤ t) (hu : t < Real.log 2) :
    ∀ᶠ N in atTop, ∃ m, Two.Interval N (cutoffT t N) m ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (_ : Two.Pieri.Data B N) (e : Two.Coordinates N),
      (∀ p a b, Fixed Orbit (e.unit p a b)) →
      ∀ (_ : SplitBlocks (Orbit (I := Fin N) (A := Fin 2) (B := B))) (X : Matrix (Fin 2) B ℚ),
        X.rank = 2 → Sharp N (cutoffT t N) (N-2*m) X := by
  filter_upwards [Two.eventual_interval ht hu] with N h
  obtain ⟨m,hi⟩ := h
  exact ⟨m,hi,fun _ _ _ d e hf S _ hr => binary_sharp hi d e hf S hr⟩

theorem many_sharp (a : Certificate n N t) (e : SimpleFactors n N) (d : Jet.Pieri.Data n N B)
    (S : SplitBlocks (Orbit (I := Fin N) (A := Alphabet n) (B := B)))
    {X : Matrix (Alphabet n) B ℚ} (hr : X.rank = Fintype.card (Alphabet n)) :
    Sharp N (cutoffT t N) a.K X := by
  have hg := a.groups_sufficient (d.tests a) (d.capacity a) (d.middle a)
  have ht := (d.tests a).high_of_shape a.s (d.supported a) (T := cutoffT t N) a.large
  exact ⟨(d.tests a).intersection hg ht hr (d.capacity a).ge,fun _ =>
    e.highest.cutoff a (d.tests a) (d.capacity a) (d.middle a) (d.supported a) S hr⟩

theorem pure_sharp (a : Certificate n N t) (e : SimpleFactors n N)
    (d : Jet.Pieri.Data n N (Alphabet n)) :
    ¬ BoundedRatio Orbit (cutoffT t N) (pureSpace (Option (Fin n)) (Fin N) a.K) :=
  e.highest.pure a (d.tests a) (d.capacity a) (d.middle a) (d.supported a)

/-- The hook values are indexed by shifted lists. Values outside FullSize are irrelevant. -/
def IsMaximum (n N T K : ℕ) (f : (Fin (n+3) → ℕ) → ℕ) : Prop :=
  (∃ v, FullSize N v ∧ T < f v ∧ width (first n) (last n) v = K) ∧
    ∀ v, FullSize N v → T < f v → width (first n) (last n) v ≤ K

theorem many_fixed_rate (n : ℕ) (ht : 0 < t) (hu : t < Real.log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N in atTop, ∃ K,
      (∀ f : (Fin (n+3) → ℕ) → ℕ, (∀ v, FullSize N v → 0 < f v ∧ Real.log (f v) = score N v) →
        IsMaximum n N (cutoffT t N) K f) ∧
      (∀ (B : Type) [Fintype B] [DecidableEq B] (_ : SimpleFactors n N) (_ : Jet.Pieri.Data n N B)
        (_ : SplitBlocks (Orbit (I := Fin N) (A := Alphabet n) (B := B)))
        (X : Matrix (Alphabet n) B ℚ), X.rank = Fintype.card (Alphabet n) →
        Sharp N (cutoffT t N) K X) ∧
      (∀ (_ : SimpleFactors n N) (_ : Jet.Pieri.Data n N (Alphabet n)),
        ¬ BoundedRatio Orbit (cutoffT t N) (pureSpace (Option (Fin n)) (Fin N) K)) := by
  filter_upwards [eventual_certificate n ht hu] with N h
  obtain ⟨a⟩ := h
  refine ⟨a.K,?_,fun _ _ _ e d S _ hr => many_sharp a e d S hr,fun e d => pure_sharp a e d⟩
  intro f hf
  have hmax := a.maximum f hf
  exact ⟨⟨a.s.row,a.optimal.1,hmax.1,rfl⟩,hmax.2⟩

end OsculatingCongruences
