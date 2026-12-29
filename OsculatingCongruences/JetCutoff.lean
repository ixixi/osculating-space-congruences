module
public import OsculatingCongruences.JetBridge
public import OsculatingCongruences.WitnessCutoff

/-! Conditional finite cutoffs. The numerical and representation inputs are separate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet
open Matrix Witness Hook Rect

variable {I A B D Γ : Type} {n k m N T K : ℕ} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def pairs (d : ℕ) := Finset.univ.filter (fun z : Fin d × Fin d => z.1 < z.2)

/-- Shifted row lengths of the reference shape and a numerical certificate. -/
structure Profile (d N : ℕ) where
  row : Fin d → ℕ
  p : Fin d
  q : Fin d
  hp : p.val = 0
  hq : q.val+1 = d
  ne : p ≠ q
  R : ℝ
  D : ℝ
  bounds : ∀ i, (row i : ℝ)+1 ≤ (N:ℝ)+d
  edges : ∀ i, inward p q row R q ≤ inward p q row R i ∧
      inward p q row R i ≤ inward p q row R p
  sep : 1 < D
  gaps : ∀ z ∈ pairs d, D ≤ (row z.1 : ℝ) - row z.2
  size : 4 * ((N:ℝ)+d) * (pairs d).card * (Real.log D / (D-1)) ≤ R

/-- Support metadata for a single summand. -/
def Profile.occurs {d : ℕ} (s : Profile d N) (w : ℕ) : Prop :=
  ∃ (l : Fin d → ℕ) (a b : Fin d → ℤ),
    (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    Moves s.p s.q a b (fun i => (s.row i : ℤ)) (fun i => ↑(l i)) ∧
    (∀ i, (l i : ℝ)+1 ≤ (N:ℝ)+d) ∧
    (∀ i, l s.q ≤ l i ∧ l i ≤ l s.p) ∧
    (∀ z ∈ pairs d, 1 ≤ (l z.1 : ℝ) - l z.2) ∧
    0 < w ∧ Real.log w = Real.log N.factorial + logHook (pairs d) l

theorem Profile.large {d w : ℕ} (s : Profile d N) (h : s.occurs w)
    (ht : Real.log T < Real.log N.factorial + logHook (pairs d) s.row) : T < w := by
  obtain ⟨l,a,b,ha,hb,hm,hl,ho,hs,hw,he⟩ := h
  have hcmp := comparison _ s.ne ha hb hm s.bounds hl s.edges ho s.sep s.gaps hs s.size
  by_contra! hle
  have hlog := Real.log_le_log (by exact_mod_cast hw : (0:ℝ) < w)
    (by exact_mod_cast hle : (w:ℝ) ≤ T)
  linarith

omit [DecidableEq A] [DecidableEq B] in
theorem Tests.high_of_shape (F : Tests I A B n) (s : Profile (n+2) N)
    (hs : ∀ a, F.support a → s.occurs (F.split.width a))
    (ht : Real.log T < Real.log N.factorial + logHook (pairs (n+2)) s.row) : F.high T :=
  fun a ha => s.large (hs a ha) ht

section Binary

/-- The two-row case. Only the upper direction needs all multiplicities
    from m through the centre to exceed T. -/
theorem binary_cutoff (F : Tests (Fin N) (Fin 2) B 0)
    (hc : F.capacity = N - 2*m) (hn : F.mid = [])
    (hs : ∀ a, F.support a → ∃ i, m ≤ i ∧ 2*i ≤ N ∧ F.split.width a = Two.mult N i)
    (e : Two.Coordinates N) (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    (S : SplitBlocks (Orbit (I := Fin N) (A := Fin 2) (B := B)))
    (hpos : 0 < m) (hm : 2*m ≤ N)
    (ht : ∀ i, m ≤ i → 2*i ≤ N → T < Two.mult N i)
    (he : ∀ i, i < m → Two.mult N i ≤ T)
    {M : Matrix (Fin 2) B ℚ} (hr : M.rank = 2) :
    BoundedRatio Orbit T (jet (Fin N) M k) ↔ k ≤ N-2*m := by
  have hg : F.gap := by simp [Tests.gap, hn]
  have hh : F.high T := by
    intro a ha
    obtain ⟨i,hi,hi',hw⟩ := hs a ha
    rw [hw]
    exact ht _ hi hi'
  rw [← hc]
  apply F.cutoff hg hh (by simpa using hr) S
  rw [hc]
  exact binary_witness e hf hpos hm (ht m le_rfl hm) he

end Binary

section Many

variable [Fintype D] [DecidableEq D] [Fintype Γ]

theorem many_cutoff (F : Tests I (Many.Letter D) B n)
    (hc : F.capacity = K) (hg : F.gap)
    (s : Profile (n+2) N)
    (hs : ∀ a, F.support a → s.occurs (F.split.width a))
    (ht : Real.log T < Real.log N.factorial + logHook (pairs (n+2)) s.row)
    (S : SplitBlocks (Orbit (I := I) (A := Many.Letter D) (B := B)))
    (e : Many.Expansion D I (lowSpan Orbit T) T K Γ)
    (hw : T < Fintype.card (Many.Weight D I (K+1)))
    {M : Matrix (Many.Letter D) B ℚ} (hr : M.rank = Fintype.card (Many.Letter D)) :
    BoundedRatio Orbit T (jet I M k) ↔ k ≤ K := by
  rw [← hc]
  apply F.cutoff hg (F.high_of_shape s hs ht) hr S
  rw [hc]
  exact many_witness e hw

theorem pure_failure (F : Tests I (Many.Letter D) (Many.Letter D) n)
    (hg : F.gap) (ht : F.high T)
    (S : SplitBlocks (Orbit (I := I) (A := Many.Letter D) (B := Many.Letter D)))
    (e : Many.Expansion D I (lowSpan Orbit T) T K Γ)
    (hw : T < Fintype.card (Many.Weight D I (K+1))) :
    ¬ BoundedRatio Orbit T (pureSpace D I K) :=
  pure_unbounded e hw (F.outside hg ht rank_one) (S.localSpan T)

end Many
end OsculatingCongruences.Jet
