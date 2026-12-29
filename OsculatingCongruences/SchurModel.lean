module
public import OsculatingCongruences.SchurAbstract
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

/-- The abstract characteristic-zero input. No jet or coefficient spaces occur here. -/
def SpechtTheorem (d : ℕ) := ∀ N, ∃ s : Specht d N, s.Laws

namespace SpechtTheorem

def data (h : SpechtTheorem d) (N : ℕ) : System N (Label d N) :=
  (h N).choose.system (h N).choose_spec

theorem dimensions (h : SpechtTheorem d) (N : ℕ) : (h.data N).Frobenius :=
  (h N).choose.frobenius (h N).choose_spec

theorem formula (h : SpechtTheorem d) (u : Fin d → ℕ) (hu : FullSize N u) :
    (h.data N).extendSize (part u) = degree N u := by
  let a : Label d N := ⟨part u,part_anti hu.1,hu.total⟩
  have he : a.rows = u := funext (part_eq hu.1)
  exact ((h.data N).extendSize_eq a).trans
    (((h.data N).degree_eq (h.dimensions N) a).symm.trans (congrArg _ he))

theorem hook (h : SpechtTheorem d) (u : Fin d → ℕ) (hu : FullSize N u) :
    0 < degree N u ∧ Real.log (degree N u) = score N u := by
  rw [← h.formula u hu]
  exact (h.data N).hook (h.dimensions N) u hu

variable (h : SpechtTheorem (n+2)) (e : A ≃ Row n) (hb : Fintype.card A ≤ Fintype.card B)

include e in
omit [DecidableEq A] in
theorem complete (N : ℕ) : (h.data N).Complete A :=
  (h N).choose.complete (h N).choose_spec e

theorem weights (N : ℕ) : (h.data N).Weights e :=
  (h N).choose.weights (h N).choose_spec e

def model (N : ℕ) : Model e B N where
  toPieriSteps := pieri h.data (h.complete e) (h.weights e) hb
  size := (h.data N).extendSize
  simple := (h.data N).extendSimple
  cauchy v hv hn := by
    let a : Label (n+2) N := ⟨v,hv,hn⟩
    rw [(h.data N).extendEntries a]
    exact (h.data N).columns_le a (h.complete e N) (h.weights e N)

theorem model_hook (N : ℕ) : (h.model e hb N).HookSizes :=
  (h.data N).hook (h.dimensions N)

def square (N : ℕ) : Arithmetic.SquareModel n N :=
  h.model (Equiv.refl (Row n)) le_rfl N

theorem square_hook (N : ℕ) : (h.square N).HookSizes :=
  h.model_hook _ _ _

def factors (h : SpechtTheorem (n+3)) (N : ℕ) : SimpleFactors n N :=
  (h.data N).factors (h.complete (n := n+1) (reindex n) N)
    (h.weights (n := n+1) (reindex n) N) (h.dimensions N)

end SpechtTheorem
end OsculatingCongruences.Schur
