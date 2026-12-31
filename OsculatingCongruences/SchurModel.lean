module
public import OsculatingCongruences.SchurExistence
public import OsculatingCongruences.SchurSquare
public import OsculatingCongruences.ArithmeticChain

/-! Assemble the degree-independent Pieri rules, the degree N model,
the square factors, and the unshifted hook formula. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Module Jet Jet.Multi Jet.Rect Jet.Rate Representation Witness Finset
variable {n N d : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def degree (N : ℕ) (u : Fin d → ℕ) :=
  (N.factorial * (∏ z ∈ Shape.pairs d, (u z.1 - u z.2))) / ∏ i, (u i).factorial

theorem System.degree_eq (s : System N (Label d N)) (hf : s.Frobenius) (a : Label d N) :
    degree N a.rows = s.width a := by
  rw [degree,← hf a,Nat.mul_div_cancel]
  exact prod_pos (fun _ _ => Nat.factorial_pos _)

theorem binary_degree (a : Label 2 N) : degree N a.rows = Two.mult N (a.val 1) := by
  have he : Shape.pairs 2 = {(0,1)} := by decide
  have h1 := a.property.1 (show (0:Fin 2) ≤ 1 by decide)
  have hs : a.val 0 + a.val 1 = N := by simpa [Fin.sum_univ_two] using a.property.2
  have hz : a.val 0 + 1 - a.val 1 = N - 2 * a.val 1 + 1 := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial (show a.val 1 ≤ N by omega)
  rw [show N-a.val 1 = a.val 0 by omega] at hc
  have hm := Two.mult_formula (show 2*a.val 1 ≤ N by omega)
  rw [show N-a.val 1 = a.val 0 by omega] at hm
  have h0 : a.rows 0 = a.val 0 + 1 := rfl
  have h2 : a.rows 1 = a.val 1 := by simp [Label.rows]
  rw [degree,he,prod_singleton,Fin.prod_univ_two,h0,h2,hz,Nat.factorial_succ]
  have heq : N.factorial * (N-2*a.val 1+1) = Two.mult N (a.val 1) *
      ((a.val 0+1)*(a.val 0).factorial*(a.val 1).factorial) := by
    rw [← hc]
    calc
      _ = ((N-2*a.val 1+1)*N.choose (a.val 1)) * ((a.val 0).factorial*(a.val 1).factorial) := by ring
      _ = _ := by rw [← hm]; ring
  rw [heq,Nat.mul_div_cancel _ (by positivity)]

namespace SpechtTheorem

def data (d N : ℕ) : System N (Label d N) :=
  (spechtTheorem d N).choose.system (spechtTheorem d N).choose_spec

theorem dimensions (d N : ℕ) : (data d N).Frobenius :=
  (spechtTheorem d N).choose.frobenius (spechtTheorem d N).choose_spec

theorem formula (u : Fin d → ℕ) (hu : FullSize N u) :
    (data d N).extendSize (part u) = degree N u := by
  let a : Label d N := ⟨part u,part_anti hu.1,hu.total⟩
  have he : a.rows = u := funext (part_eq hu.1)
  exact ((data d N).extendSize_eq a).trans
    (((data d N).degree_eq (dimensions d N) a).symm.trans (congrArg _ he))

theorem hook (u : Fin d → ℕ) (hu : FullSize N u) :
    0 < degree N u ∧ Real.log (degree N u) = score N u := by
  rw [← formula u hu]
  exact (data d N).hook (dimensions d N) u hu

variable (e : A ≃ Row n) (hb : Fintype.card A ≤ Fintype.card B)

include e in
omit [DecidableEq A] in
theorem complete (N : ℕ) : (data (n+2) N).Complete A :=
  (spechtTheorem (n+2) N).choose.complete (spechtTheorem (n+2) N).choose_spec e

theorem weights (N : ℕ) : (data (n+2) N).Weights e :=
  (spechtTheorem (n+2) N).choose.weights (spechtTheorem (n+2) N).choose_spec e

def model (N : ℕ) : Model e B N where
  toPieriSteps := pieri (data (n+2)) (complete e) (weights e) hb
  size := (data (n+2) N).extendSize
  simple := (data (n+2) N).extendSimple
  cauchy v hv hn := by
    let a : Label (n+2) N := ⟨v,hv,hn⟩
    rw [(data (n+2) N).extendEntries a]
    exact (data (n+2) N).columns_le a (complete e N) (weights e N)

theorem model_hook (N : ℕ) : (model e hb N).HookSizes :=
  (data (n+2) N).hook (dimensions _ N)

def square (n N : ℕ) : Arithmetic.SquareModel n N :=
  model (Equiv.refl (Row n)) le_rfl N

theorem square_hook (n N : ℕ) : (square n N).HookSizes :=
  model_hook _ _ _

def factors (n N : ℕ) : SimpleFactors n N :=
  (data (n+3) N).factors (complete (n := n+1) (reindex n) N)
    (weights (n := n+1) (reindex n) N) (dimensions _ N)

end SpechtTheorem
end OsculatingCongruences.Schur
