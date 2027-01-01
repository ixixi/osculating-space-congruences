module
import OsculatingCongruences

open OsculatingCongruences OsculatingCongruences.Witness OsculatingCongruences.Jet.Rate

example : centre (Option (Fin 0)) 1 ((reindex 0).symm (first 0))
    ((reindex 0).symm (last 0)) = 1 := by
  rw [centre_order]
  have h : first 0 ≠ last 0 := by decide
  simp [h]

example : centre (Option (Fin 0)) 1 ((reindex 0).symm (last 0))
    ((reindex 0).symm (first 0)) = 0 := by
  rw [centre_order]
  have h : last 0 ≠ first 0 := by decide
  simp [h]

example (n : ℕ) : reindex n (some (some none)) = second n := by
  have h1 : second n ≠ first n := by simp [second,first]
  have h2 : second n ≠ last n := by simp [second,last,Fin.last]
  have h : frequencyOrder n (some (some none)) = second n := by
    simp [frequencyOrder, -Equiv.optionCongr_symm,-Equiv.optionCongr_trans,second,last,Fin.succAbove_last]
  simp [reindex,h,Equiv.swap_apply_of_ne_of_ne h1 h2]
