module
public import OsculatingCongruences.MultiJet

/-! All degree-N forms suffice for total multiplicity at most N+1. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart Witness MvPolynomial

variable {A B I ι E : Type} {n N : ℕ} [Fintype A] [Fintype B]
variable [Fintype I] [DecidableEq I]

/-- A product of rational matrix entries after arbitrary linear substitutions. -/
theorem tensor_form (u : I → A → ℚ) (v : I → B → ℚ) :
    ∃ φ : Mat I A B →ₗ[ℚ] ℚ, ∀ M,
      φ (power I M) = ∏ l, (u l ⬝ᵥ (M *ᵥ v l)) := by
  let φ : Mat I A B →ₗ[ℚ] ℚ :=
    { toFun := fun Y => ∑ x, ∑ y, (∏ l, u l (x l)) * Y x y * (∏ l, v l (y l))
      map_add' := by intros; simp [mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro r Y
        simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring }
  refine ⟨φ,fun M => ?_⟩
  simp only [φ,LinearMap.coe_mk,AddHom.coe_mk,power,of_apply,mulVec,dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib,mul_assoc]

theorem linear_slots {p : Fun A B} (hp : Factors independent
    (List.replicate N (0 : Height n)) p) :
    ∃ (u : Fin N → A → ℚ) (v : Fin N → B → ℚ), ∀ M,
      p M = ∏ l, (u l ⬝ᵥ (M *ᵥ v l)) := by
  induction N generalizing p with
  | zero =>
    cases hp
    exact ⟨Fin.elim0,Fin.elim0,fun _ => by simp⟩
  | succ N ih =>
    rw [List.replicate_succ] at hp
    cases hp with
    | cons h h' =>
      obtain ⟨F,V,rfl⟩ := h
      obtain ⟨u,v,he⟩ := ih h'
      refine ⟨Fin.cases (F 0) u,Fin.cases (V 0) v,fun M => ?_⟩
      rw [Fin.prod_univ_succ,Pi.mul_apply,he]
      simp only [Fin.cases_zero,Fin.cases_succ,minor]
      exact congrArg (· * _) (Matrix.det_fin_one _)

theorem unrestricted {p : Fun A B} {e : A ≃ Row n}
    (ht : Test e 0 (List.replicate (Fintype.card I) 0) [] p) :
    ∃ φ : Mat I A B →ₗ[ℚ] ℚ, ∀ M, φ (power I M) = p M := by
  obtain ⟨V,F,q,r,hq,hr,rfl⟩ := ht
  cases hq
  obtain ⟨u,v,he⟩ := linear_slots hr
  obtain ⟨φ,hφ⟩ := tensor_form (u ∘ Fintype.equivFin I) (v ∘ Fintype.equivFin I)
  refine ⟨φ,fun M => ?_⟩
  rw [pow_zero,one_mul,one_mul,hφ,he]
  exact Equiv.prod_comp _ (fun l => u l ⬝ᵥ (M *ᵥ v l))

variable [Fintype ι] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]
variable {e : A ≃ Row n} {X : ι → Matrix A B ℚ} {s : ι → ℕ}

theorem all_forms (D : ∀ i, Change e (X i) E) (hd : Distinct X)
    (hs : ∑ i, s i ≤ Fintype.card I + 1) {y : ι → Functional (Letter n E)}
    (ho : ∀ i, Below (s i) (y i))
    (hz : ∑ i, represent I (charts D i) (y i) = 0) : ∀ i, y i = 0 := by
  let free := List.replicate (Fintype.card I) (0 : Height n)
  have hc : ∑ i, s i ≤ free.length + ([] : List (Height n)).length + 1 := by
    simpa [free] using hs
  apply interpolate D hd hc (by simp [Gap]) 0 y ho
  intro p u ht hu
  obtain ⟨φ,hφ⟩ := unrestricted (I := I) ht
  have he := congrArg φ hz
  rw [map_sum,map_zero] at he
  exact (Finset.sum_congr rfl fun i _ => (hu.pairing φ hφ y i).symm).trans he

end OsculatingCongruences.Jet.Multi
