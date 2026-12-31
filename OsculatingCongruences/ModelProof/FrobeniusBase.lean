module

public import OsculatingCongruences.ClassicalBase

/-! Removing a corner from a partition with a fixed number of padded rows. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur.Frobenius

open Finset

variable {d N : ℕ}

def lower (a : Label d (N+1)) (j : Fin d) (i : Fin d) : ℕ :=
  a.val i - if i = j then 1 else 0

def Removable (a : Label d (N+1)) (j : Fin d) : Prop :=
  0 < a.val j ∧ Antitone (lower a j)

theorem sum_lower (a : Label d (N+1)) (j : Fin d) (h : 0 < a.val j) :
    ∑ i, lower a j i = N := by
  have he (i : Fin d) : lower a j i + (if i = j then 1 else 0) = a.val i := by
    by_cases hij : i = j
    · subst i
      simp [lower, Nat.sub_add_cancel h]
    · simp [lower, hij]
  have ht := a.property.2
  simp_rw [← he] at ht
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Nat.add_right_cancel_iff] using ht

def pred (a : Label d (N+1)) (j : Fin d) (h : Removable a j) : Label d N :=
  ⟨lower a j,h.2,sum_lower a j h.1⟩

end OsculatingCongruences.Schur.Frobenius
