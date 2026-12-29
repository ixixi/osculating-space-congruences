module
public import OsculatingCongruences.RepresentationColumns
public import OsculatingCongruences.ArithmeticLattice

/-! The reverse containment for the high system follows from the forward
coefficient inclusions, via the trace form. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset

variable {A B : Type} [Fintype A] [Fintype B] {n N T : ℕ} {e : A ≃ Row n}

def highFamily (m : Model e B N) (T : ℕ) :=
  Submodule.span ℚ {q | ∃ v : ShapeIndex n,
    (Antitone v ∧ (∑ i,v i) = N ∧ T < m.size v) ∧ q ∈ Columns e B v}

def Cauchy (m : Model e B N) (T : ℕ) : Prop :=
  ∀ p : Multi.Fun A B, High (Fin N) T p → p ∈ highFamily m T

end OsculatingCongruences.Arithmetic
