module
public import OsculatingCongruences.BinarySquare
public import OsculatingCongruences.JetTheorem
public import OsculatingCongruences.MixedFinite

/-! The sharp binary threshold at an arbitrary rectangular centre. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Representation Filter Jet.Rate

variable {N T m r k : ℕ} {B : Type} [Fintype B] {M : RectModel B N}
  {X : Matrix (Fin 2) B ℚ}

/-- If the interval reaches the centre, the threshold is the full width. -/
theorem direct_interval (e : Data N) (ht : 1 ≤ T) (h : Two.Interval N T m)
    (hr : X.rank = 2) : Sharp N T (N-2*m) X := by
  have hm := h.2.1
  have hb : Band N T m (N/2) := by
    refine ⟨by omega,by omega,fun i hi => ⟨fun hhi => ⟨?_,by omega⟩,fun h' =>
      h.2.2.1 i h'.1 hi⟩⟩
    exact le_of_not_gt fun hlt => hhi.not_ge (h.2.2.2 i hlt)
  rw [← central_cutoff hb]
  exact ⟨fun _ hy hl => direct_lower e hb le_rfl hr hy hl,fun k =>
    (direct_sharp e ht hb hr k).1⟩

/-- The choice of the first high index precedes all column alphabets and centres. -/
theorem direct_fixed_rate {t : ℝ} (ht : 0 ≤ t) (hu : t < Real.log 2) :
    ∀ᶠ N in atTop, ∃ m, Two.Interval N (cutoffT t N) m ∧
      ∀ (_e : Data N) (B : Type) [Fintype B] (X : Matrix (Fin 2) B ℚ),
        X.rank = 2 → Sharp N (cutoffT t N) (N-2*m) X := by
  filter_upwards [Two.eventual_interval ht hu] with N h
  obtain ⟨m,hi⟩ := h
  have hp : 1 ≤ cutoffT t N := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht)
  exact ⟨m,hi,fun e _ _ _ hr => direct_interval e hp hi hr⟩

/- The following versions also accept the rectangular representation data. -/
theorem upper (hd : Sizes M) (e : Data N) (ht : 1 ≤ T) (h : Band N T m r)
    (hr : X.rank = 2) (hk : cutoff N m r < k) :
    (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) X k) :=
  (h.row_support hd).upper e ht h hr hk

theorem sharp (hd : Sizes M) (e : Data N) (ht : 1 ≤ T) (h : Band N T m r)
    (hr : X.rank = 2) (k : ℕ) :
    (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
    (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) :=
  (h.row_support hd).sharp e ht h hr k

theorem finite_threshold (hd : Sizes M) (e : Data N) (ht : 1 ≤ T)
    (h : ∃ i, 2*i ≤ N ∧ T < Two.mult N i) :
    ∃ m r, Band N T m r ∧ ∀ X : Matrix (Fin 2) B ℚ, X.rank = 2 →
      (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
      ∀ k, (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
        (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) :=
  threshold_of_support (fun _ _ h => h.row_support hd) e ht h

theorem six_band : Band 6 5 2 2 := by
  refine ⟨by decide,by decide,fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem direct_six (e : Data 6) (hr : X.rank = 2) (k : ℕ) :
    BoundedRatio Orbit 5 (jet (Fin 6) X k) ↔ k ≤ 1 :=
  (direct_sharp e (by decide) six_band hr k).1

theorem six {M : RectModel B 6} (hd : Sizes M) (e : Data 6)
    (hr : X.rank = 2) (k : ℕ) :
    BoundedRatio Orbit 5 (jet (Fin 6) X k) ↔ k ≤ 1 :=
  (sharp hd e (by decide) six_band hr k).1

theorem six_rank (e : Data 6) :
    25 ≤ (central e (kill 6 (Finset.Icc 2 2))).rank :=
  central_rank e six_band (by decide)

end OsculatingCongruences.Binary
