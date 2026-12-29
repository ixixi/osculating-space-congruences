module
public import OsculatingCongruences.MixedFinite

/-! Exact thresholds, uniformly up to any positive distance below the maximal rate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Rect Multi Rate Filter Real Finset Representation Witness Many

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq A] [DecidableEq B]
  {n N T K k i : ℕ} {t : ℝ}

def Complete (N T K : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  (∀ (ι : Type) [Fintype ι] (X : ι → Matrix A B ℚ) (s : ι → ℕ),
    (∀ i, (X i).rank = Fintype.card A) → Distinct X → (∑ i, s i) ≤ K+1 →
      (∀ i, 0 < s i) → Separates N T X s) ∧
  ∀ M : Matrix A B ℚ, M.rank = Fintype.card A →
    (∃ V ∈ jet (Fin N) M (K+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ∀ k : ℕ, BoundedRatio Orbit T (jet (Fin N) M k) ↔ k ≤ K

theorem combine
    (hs : ∀ (ι : Type) [Fintype ι] (X : ι → Matrix A B ℚ) (s : ι → ℕ),
      (∀ i, (X i).rank = Fintype.card A) → Distinct X → (∑ i, s i) ≤ K+1 →
      (∀ i, 0 < s i) → Separates N T X s)
    (hf : ∀ M : Matrix A B ℚ, M.rank = Fintype.card A → ∀ k : ℕ, K < k →
      (∃ V ∈ jet (Fin N) M (K+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
      ¬ BoundedRatio Orbit T (jet (Fin N) M k)) : Complete N T K A B := by
  refine ⟨hs,fun M hr => ⟨(hf M hr _ (Nat.lt_succ_self _)).1,fun k => ⟨?_,?_⟩⟩⟩
  · exact fun h => le_of_not_gt fun hk => (hf M hr k hk).2 h
  intro hk
  have h := hs Unit (fun _ => M) (fun _ => k+1) (fun _ => hr)
    (by simp [Distinct]) (by simpa using hk) (by simp)
  simpa [space] using h.2.1

theorem uniform_cutoff {c : ℝ} (hc : c < log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ exp (N*c) →
      ∃ K, ∀ (B : Type) [Fintype B] [DecidableEq B] (r : Alphabet n ≃ Row (n+1))
        (m : Model r B N), m.HookSizes → SimpleFactors n N → (∀ j, Two.Coordinates j) →
        IsMaximum n N T K (fun v => m.size (part v)) ∧ Complete N T K (Alphabet n) B := by
  filter_upwards [thresholds hc,eventually_gt_atTop 0] with N hN hn
  intro T hT hT'
  obtain ⟨t,rfl,⟨d⟩⟩ := hN T hT hT'
  refine ⟨d.K,?_⟩
  intro B _ _ r m he H e
  have hmax := d.maximum (fun v => m.size (part v)) he
  exact ⟨hmax,combine (fun _ _ _ _ => d.separate m he)
    (fun M hr k hk => Mixed.maximum_obstruction m he H hn hT hmax e hr hk)⟩

theorem uniform_binary_cutoff {c : ℝ} (hc : c < log 2) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ exp (N*c) →
      ∃ i, Two.Interval N T i ∧ ∀ (B : Type) [Fintype B] [DecidableEq B] (r : Fin 2 ≃ Row 0)
        (m : Model r B N), (∀ v, Antitone v → (∑ j, v j) = N → m.size v = Two.mult N (v 1)) →
        ∀ e : Two.Coordinates N, (∀ p a b, Fixed Orbit (e.unit p a b)) →
        Complete N T (N-2*i) (Fin 2) B := by
  filter_upwards [binary_thresholds hc] with N hN
  intro T hT hT'
  obtain ⟨i,hi⟩ := hN T hT hT'
  refine ⟨i,hi,?_⟩
  intro B _ _ r m he e hf
  refine combine (fun _ _ _ _ => binary_separate m he hi) ?_
  intro M hr k hk
  exact Mixed.binary_obstruction m he hT hi.2.1 (hi.2.2.1 i le_rfl hi.2.1) hi.2.2.2 e hf
    (by simpa using hr) hk

end OsculatingCongruences.Jet.Uniform
