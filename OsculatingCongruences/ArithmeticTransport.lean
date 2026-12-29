module
public import OsculatingCongruences.ArithmeticPrincipal

/-! Both moduli respect mutual factorization by integral matrices.
No dimensions or rank conditions are needed for this transport. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Witness Finset

variable {I A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E] {T s : ℕ}

theorem pair_trace {K : Type} [CommRing K] (C : Matrix A B ℤ) (Y : Matrix A B K) :
    pairing C Y = trace (Cᵀ.map (Int.castRingHom K) * Y) := by
  rw [pairing,sum_comm]
  simp [trace,mul_apply]

theorem adjoint {K : Type} [CommRing K] (L : Matrix D A ℤ) (R : Matrix B E ℤ)
    (C : Matrix D E ℤ) (Y : Matrix A B K) :
    pairing (R*Cᵀ*L)ᵀ Y =
      pairing C (L.map (Int.castRingHom K) * Y * R.map (Int.castRingHom K)) := by
  rw [pair_trace,pair_trace,transpose_transpose,Matrix.map_mul,Matrix.map_mul,
    trace_mul_cycle' (Cᵀ.map (Int.castRingHom K))]
  simp only [Matrix.mul_assoc]

def Through (M : Matrix A B ℤ) (X : Matrix D E ℤ) : Prop :=
  ∃ (L : Matrix D A ℤ) (R : Matrix B E ℤ), X = L * M * R

variable [Fintype I] [DecidableEq I]
  {M : Matrix A B ℤ} {X : Matrix D E ℤ}

theorem low_action (L : Matrix D A ℚ) (R : Matrix B E ℚ)
    {Y : Mat I A B} (hy : Y ∈ lowSpan Orbit T) :
    power I L * Y * power I R ∈ lowSpan Orbit T := by
  apply low_mul R
  induction hy using Submodule.span_induction with
  | mem Y hy =>
    exact Submodule.subset_span
      ⟨Descent.fixed_mul (power_fixed _ _) hy.1, (rank_mul_le_right _ _).trans hy.2⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx

theorem Through.low (h : Through M X)
    (hy : ratMat (power I M) ∈ lowSpan Orbit T) :
    ratMat (power I X) ∈ lowSpan Orbit T := by
  obtain ⟨L,R,rfl⟩ := h
  rw [power_mul,power_mul,ratMat,Matrix.map_mul,Matrix.map_mul]
  change ratMat (power I L) * ratMat (power I M) * ratMat (power I R) ∈ _
  rw [power_rat,power_rat (I := I) R]
  exact low_action (ratMat L) (ratMat R) hy

theorem Through.common (h : Through M X)
    (hc : CommonDivisor (lowSpan Orbit T) (power I M) s) :
    CommonDivisor (lowSpan Orbit T) (power I X) s := by
  obtain ⟨L,R,rfl⟩ := h
  intro C ha
  have he : Annihilates (lowSpan Orbit T) (power I R * Cᵀ * power I L)ᵀ := by
    intro Y hy
    rw [adjoint]
    apply ha
    change ratMat (power I L) * Y * ratMat (power I R) ∈ _
    rw [power_rat,power_rat]
    exact low_action _ _ hy
  have hd := hc _ he
  rw [adjoint] at hd
  rw [power_mul,power_mul]
  simpa using hd

omit [Fintype D] in
theorem Through.admissible (h : Through M X)
    (ha : Admissible Orbit T (power I M) s) : Admissible Orbit T (power I X) s := by
  obtain ⟨L,R,rfl⟩ := h
  intro p hp j hj
  obtain ⟨Y,hy,hr,he⟩ := ha p j hj
  refine ⟨(power I L).map (Int.castRingHom ℤ_[p]) * Y *
    (power I R).map (Int.castRingHom ℤ_[p]),?_,?_,?_⟩
  · exact Descent.fixed_mul (Descent.fixed_mul (Descent.fixed_map _ (power_fixed _ _)) hy)
      (Descent.fixed_map _ (power_fixed _ _))
  · rw [Matrix.map_mul,Matrix.map_mul]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  · rw [Matrix.map_mul,Matrix.map_mul,he,power_mul,power_mul,Matrix.map_mul,Matrix.map_mul]
    ext i k
    simp [mul_apply]

theorem through_moduli (I : Type) [Fintype I] [DecidableEq I] (T : ℕ)
    (h : Through M X) (g : Through X M) :
    F Orbit T (power I M) = F Orbit T (power I X) ∧
    G (lowSpan Orbit T) (power I M) = G (lowSpan Orbit T) (power I X) := by
  constructor
  · exact congrArg sSup (Set.ext fun _ => ⟨h.admissible,g.admissible⟩)
  · exact congrArg sSup (Set.ext fun _ => ⟨h.common,g.common⟩)

end OsculatingCongruences.Arithmetic
