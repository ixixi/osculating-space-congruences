module
public import OsculatingCongruences.TwoFiniteBlocks
public import OsculatingCongruences.BinaryRealizationInterval

/-! The exact restriction of the selected system to a nonscalar binary pencil. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Polynomial Finset Critical Binary Witness
variable {B : Type} [Fintype B] {N T m : ℕ} {R : Base} {M : Mat (Fin 2) B}

def restriction (N T : ℕ) (R : Base) (M : Mat (Fin 2) B) : SeriesSpace where
  carrier := {P | ∃ φ : Form (Fin N → Fin 2) (Fin N → B),
    (∀ Y ∈ lowSpan Orbit T, φ Y = 0) ∧
    ∀ z : ℚ, P.eval z = φ (power (Fin N) ((1+z • R)*M))}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro P Q ⟨φ,hφ,hP⟩ ⟨ψ,hψ,hQ⟩
    exact ⟨φ+ψ,fun Y hY => by simp [hφ Y hY,hψ Y hY],fun z => by simp [hP,hQ]⟩
  smul_mem' := by
    rintro a P ⟨φ,hφ,hP⟩
    exact ⟨a • φ,fun Y hY => by simp [hφ Y hY],fun z => by simp [hP]⟩

def multiples (g : ℚ[X]) (k : ℕ) : SeriesSpace where
  carrier := {P | ∃ q, q.natDegree ≤ k ∧ P = g*q}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro P Q ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),(mul_add ..).symm⟩
  smul_mem' := by
    rintro a P ⟨p,hp,rfl⟩
    exact ⟨a • p,natDegree_smul_le _ _ |>.trans hp,(mul_smul_comm ..).symm⟩

theorem restriction_le (hi : Two.Interval N T m) (R : Base) (M : Mat (Fin 2) B) :
    restriction N T R M ≤ multiples ((pencil 1 R).det^m) (N-2*m) := by
  rintro P ⟨φ,hφ,hP⟩
  let d := realization N
  let c := fun (p : Two.Shape N) a b => φ (d.unit p a b * power (Fin N) M)
  have he : P = ∑ p, ∑ a, ∑ b, c p a b • value R p a b := by
    apply Polynomial.funext
    intro z
    rw [hP,power_mul,d.powers,Two.assemble]
    simp only [Matrix.sum_mul,Matrix.smul_mul,map_sum,map_smul,eval_finsetSum,eval_smul,
      eval_value,c,mul_comm,smul_eq_mul]
  rw [he]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => ?_
  by_cases hl : p.val < m
  · have hz : c p a b = 0 := hφ _ (low_mul M (Submodule.subset_span
      ⟨d.fixed p a b,(d.unitRank p a b).trans_le (hi.2.2.2 _ hl)⟩))
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (value_bound R p a b (le_of_not_gt hl))

theorem pencil_coordinates (hn : ∀ c : ℚ, R ≠ c • (1 : Base)) :
    ∃ f g : Form (Fin 2) (Fin 2), ∀ z : ℚ, f (1+z • R) = z ∧ g (1+z • R) = 1 := by
  have hp : R ∉ Submodule.span ℚ {(1 : Base)} := fun h => by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact hn c hc.symm
  obtain ⟨l,hl,hm⟩ := Submodule.exists_le_ker_of_notMem hp
  have h1 : l 1 = 0 := hm (Submodule.subset_span (Set.mem_singleton _))
  let f := (l R)⁻¹ • l
  have hf (z : ℚ) : f (1+z • R) = z := by simp [f,h1,hl,mul_left_comm]
  refine ⟨f,entryLinearMap ℚ ℚ 0 0 - R 0 0 • f,fun z => ⟨hf z,?_⟩⟩
  simp [hf,mul_comm]

theorem restricted_monomial (hi : Two.Interval N T m) (hn : ∀ c : ℚ, R ≠ c • (1 : Base))
    (hM : M.rank = 2) (j : ℕ) (hj : j ≤ N-2*m) :
    (pencil 1 R).det^m * X^j ∈ restriction N T R M := by
  obtain ⟨V,hV⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hM : M.rank = Fintype.card (Fin 2)))
  obtain ⟨f,g,hfg⟩ := pencil_coordinates hn
  let pull : Mat (Fin 2) B →ₗ[ℚ] Base :=
    { toFun := fun Y => Y * V
      map_add' := fun Y Z => Matrix.add_mul Y Z V
      map_smul' := fun a Y => Matrix.smul_mul a Y V }
  let u (i : Fin (N-2*m)) := (if i.val < j then f else g).comp pull
  obtain ⟨φ,hφ,hp⟩ := direct_tail (realization N) hi.2.1 hi.2.2.1 V u
  have hc : (univ.filter fun i : Fin (N-2*m) => i.val < j).card = j := by
    refine Finset.card_eq_of_equiv_fintype ?_ |>.trans (Fintype.card_fin j)
    exact ⟨fun i => ⟨i.val.val,(mem_filter.mp i.2).2⟩,
      fun i => ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨φ,hφ,fun z => ?_⟩
  have hu (i) : u i ((1+z • R)*M) = if i.val < j then z else 1 := by
    simp only [u,LinearMap.comp_apply,pull,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.mul_assoc,hV,Matrix.mul_one]
    split
    · exact (hfg z).1
    · exact (hfg z).2
  rw [hp,eval_mul,eval_pow,eval_pow,eval_X,Critical.eval_det]
  simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
  simp only [hu,← Finset.prod_filter,prod_const,hc]

theorem restriction_eq (hi : Two.Interval N T m) (hn : ∀ c : ℚ, R ≠ c • (1 : Base))
    (hM : M.rank = 2) :
    restriction N T R M = multiples ((pencil 1 R).det^m) (N-2*m) := by
  refine le_antisymm (restriction_le hi R M) ?_
  rintro P ⟨q,hq,rfl⟩
  exact interval_mem (restricted_monomial hi hn hM) hq

end OsculatingCongruences.TwoFinite
