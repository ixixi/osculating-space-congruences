module
public import OsculatingCongruences.MultiFlag

/-! The finite support hypothesis is a statement about polynomials on whole matrices. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Witness

variable {A B I : Type} [Fintype A] [Fintype B] {n : ℕ}
abbrev Fun (A B : Type) := Matrix A B ℚ → ℚ

def minor (F : Flag n A) (h : Height n) (V : Size h → B → ℚ) : Fun A B :=
  fun M => (Matrix.of fun i j => F (pre h i) ⬝ᵥ (M *ᵥ V j)).det

def major (e : A ≃ Row n) (V : Matrix B (Row n) ℚ) : Fun A B :=
  fun M => ((M * V).submatrix e.symm id).det

inductive Factors (P : Height n → Fun A B → Prop) : List (Height n) → Fun A B → Prop where
  | one : Factors P [] 1
  | cons {h : Height n} {l : List (Height n)} {p q : Fun A B} :
      P h p → Factors P l q → Factors P (h :: l) (p * q)

def shared (F : Flag n A) (h : Height n) (p : Fun A B) : Prop :=
  ∃ V, p = minor F h V

def independent (h : Height n) (p : Fun A B) : Prop := ∃ F, shared F h p

def Test (e : A ≃ Row n) (c : ℕ) (free mid : List (Height n)) (p : Fun A B) : Prop :=
  ∃ V F q r, Factors (shared F) mid q ∧ Factors independent free r ∧
    p = major e V ^ c * (q * r)

abbrev Mat (I A B : Type) := Matrix (I → A) (I → B) ℚ

def High (I : Type) [Fintype I] [DecidableEq I] (T : ℕ) (p : Fun A B) : Prop :=
  ∃ φ : Mat I A B →ₗ[ℚ] ℚ, (∀ Y ∈ lowSpan Orbit T, φ Y = 0) ∧
    ∀ X, φ (power I X) = p X

def Support (I : Type) [Fintype I] [DecidableEq I] (T : ℕ) (e : A ≃ Row n) (c : ℕ)
    (free mid : List (Height n)) (B : Type) [Fintype B] : Prop :=
  ∀ p : Fun A B, Test e c free mid p → High I T p

def Gap (free mid : List (Height n)) : Prop :=
  ((n+2)^2-1) * (mid.length-1) ≤ free.length

def Distinct {ι : Type} (X : ι → Matrix A B ℚ) : Prop :=
  ∀ i j, i ≠ j → ∀ c : ℚ, X i ≠ c • X j

def space {ι : Type} (I : Type) [Fintype I] (X : ι → Matrix A B ℚ)
    (s : ι → ℕ) : Submodule ℚ (Mat I A B) :=
  ⨆ i, jet I (X i) (s i - 1)

end OsculatingCongruences.Jet.Multi
