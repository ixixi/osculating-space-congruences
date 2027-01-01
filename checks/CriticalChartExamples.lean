module
import OsculatingCongruences.TwoFiniteChartDirect

/-! Checks on the geometric hypotheses of the pencil reduction. -/

open Matrix OsculatingCongruences OsculatingCongruences.TwoFinite

-- Five full-rank projective points on a line in the space of three-by-four matrices.
-- The fourth column of the point at zero vanishes, whereas the next one is nonzero.
example :
    let P : Matrix (Fin 3) (Fin 4) ℚ := !![1,0,0,0; 0,1,0,0; 0,0,1,0]
    let E : Matrix (Fin 3) (Fin 4) ℚ := !![0,0,0,1; 0,0,0,0; 0,0,0,0]
    let Z (i : Fin 5) := P + (i.val : ℚ) • E
    (∀ i, (Z i).rank = Fintype.card (Fin 3)) ∧ Jet.Multi.Distinct Z ∧
      Collinear Z ∧ ¬ CommonRows Z := by
  intro P E Z
  have hz : Function.Injective (fun i : Fin 5 => (i.val : ℚ)) := by
    intro i j hij
    change (i.val : ℚ) = j.val at hij
    exact Fin.ext (by exact_mod_cast hij)
  refine ⟨?_,?_,line_of_parameters (M := P) (E := E) hz (r := fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => by simp [Z]),?_⟩
  · intro i
    apply mulVec_surjective_iff_rank_eq_card.mp
    apply mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨Pᵀ,?_⟩
    ext j k
    fin_cases j <;> fin_cases k <;> simp [Z,P,E,Matrix.mul_apply,Fin.sum_univ_succ]
  · intro i j hij c he
    have hc := congrArg (fun M => M 0 0) he
    have h := congrArg (fun M => M 0 3) he
    simp [Z,P,E] at hc
    exact hij (hz (by simpa [Z,P,E,hc.symm] using h))
  · intro h
    obtain ⟨Q,hQ⟩ := row_span_le_iff.mp (h 1 0).le
    have he := congrArg (fun M => M 0 3) hQ
    simp [Z,P,E,Matrix.mul_apply,Fin.sum_univ_succ] at he

-- When the row spaces of just two points agree, no further condition is needed.
example {B : Type} [Fintype B] (Z : Fin 2 → Matrix (Fin 2) B ℚ)
    (hr : ∀ i, (Z i).rank = 2) (hd : Jet.Multi.Distinct Z) :
    Nonempty (Chart Z) ↔ CommonRows Z := by
  rw [chart_iff hr hd (by decide : (0 : Fin 2) ≠ 1)]
  have h : Collinear Z := by
    intro a b hab i
    exact Submodule.subset_span (by fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all)
  exact and_iff_right h

-- In the first even example the maximal intersection rank equals the threshold.
example : Two.Interval 8 2 1 ∧ 2 * (∑ i ∈ Finset.range 1, Nat.choose 8 i) = 2 := by
  refine ⟨⟨by decide,by decide,?_,?_⟩,by simp⟩
  · intro i hi he
    have h : i ≤ 4 := by omega
    interval_cases i <;> decide
  intro i hi
  interval_cases i
  decide
