module
public import OsculatingCongruences.ArithmeticValuations

/-! A fixed Smith basis works simultaneously at every prime. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Module Jet Jet.Multi Jet.Rect Representation Witness Finset Descent

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {n N T : ℕ} {X : Matrix A B ℤ} {d : Row n → ℤ}

def Chain (d : Row n → ℤ) : Prop := ∀ ⦃i j⦄, i ≤ j → d i ∣ d j

theorem Chain.last_lcm (hc : Chain d) :
    (univ.lcm fun i => (d i).natAbs) = (d (Fin.last (n+1))).natAbs := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd (fun i _ => Int.natAbs_dvd_natAbs.mpr (hc (Fin.le_last i)))
  exact Finset.dvd_lcm (mem_univ _)

theorem Chain.monotone (hc : Chain d) (hn : ∀ i, d i ≠ 0) (p : ℕ) :
    Monotone (fun i => (d i).natAbs.factorization p) := by
  intro i j hij
  exact (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr (hn i))
    (Int.natAbs_ne_zero.mpr (hn j))).mpr (Int.natAbs_dvd_natAbs.mpr (hc hij)) p

theorem Decomposition.smith_denominator (h : Decomposition X d) (hc : Chain d) (δ : ℕ) :
    (∃ R : Matrix B A ℤ, X*R = (δ:ℤ) • 1) ↔ (d (Fin.last (n+1))).natAbs ∣ δ := by
  rw [h.denominator,hc.last_lcm]

theorem Decomposition.smith_inverse (h : Decomposition X d) (hc : Chain d) :
    let δ := (d (Fin.last (n+1))).natAbs
    0 < δ ∧ ∃ R : Matrix B A ℤ, X*R = (δ:ℤ) • 1 :=
  ⟨Int.natAbs_pos.mpr (h.nonzero _),(h.smith_denominator hc _).mpr dvd_rfl⟩

/-- The Smith basis of the image lattice is specified before the prime. -/
theorem smith_basis (e : A ≃ Row n) (b : Basis (Row n) ℤ (A → ℤ))
    (c : Basis (Row n) ℤ (LinearMap.range X.mulVecLin))
    (he : ∀ i, (c i : A → ℤ) = d i • b i) (hc : Chain d) :
    (∀ δ : ℕ, (∃ R : Matrix B A ℤ, X*R = (δ:ℤ) • 1) ↔ (d (Fin.last (n+1))).natAbs ∣ δ) ∧
    ∀ (m : SquareModel n N), (∃ v, Antitone v ∧ (∑ i,v i) = N ∧ T < m.size v) →
      ∀ (p : ℕ) [Fact p.Prime], Valuations m T p X (fun i => (d i).natAbs.factorization p) := by
  obtain ⟨h⟩ := decomposition_basis e b c he
  exact ⟨h.smith_denominator hc,fun _ ht p _ => valuations h (hc.monotone h.nonzero p) ht⟩

end OsculatingCongruences.Arithmetic
