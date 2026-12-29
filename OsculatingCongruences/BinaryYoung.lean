module
public import OsculatingCongruences.BinaryRealization

/-! Column alternation followed by the two row-symmetric quotients. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ} (p : Shape N)

def young (j : Index N p) (Z : Base) :=
  Z.det ^ p.val * (Z 0 0 ^ (N-2*p.val-j.val) * Z 0 1 ^ j.val)

def alternate (i j : Fin 2) (Z : Base) :=
  Z 0 i * Z 1 j - Z 0 j * Z 1 i

def tableau (u v : Fin p.val → Fin 2) (w : Fin (N-2*p.val) → Fin 2) (Z : Base) :=
  (∏ i, alternate (u i) (v i) Z) * ∏ i, Z 0 (w i)

def secondCount (w : Fin (N-2*p.val) → Fin 2) : Index N p :=
  ⟨#(univ.filter (fun i => w i = 1)), Nat.lt_succ_of_le
    ((card_filter_le _ _).trans_eq (by simp))⟩

theorem alternate_eq (i j : Fin 2) (Z : Base) :
    alternate i j Z = alternate i j 1 * Z.det := by
  fin_cases i <;> fin_cases j <;> simp [alternate,Matrix.one_apply,det_fin_two]

theorem tableau_eq (u v : Fin p.val → Fin 2) (w : Fin (N-2*p.val) → Fin 2) :
    tableau p u v w = (∏ i, alternate (u i) (v i) 1) • young p (secondCount p w) := by
  funext Z
  have hw : ∏ i, Z 0 (w i) =
      Z 0 0 ^ (N-2*p.val-(secondCount p w).val) * Z 0 1 ^ (secondCount p w).val := by
    have he (i) : Z 0 (w i) =
        (if w i ≠ 1 then Z 0 0 else 1) * (if w i = 1 then Z 0 1 else 1) := by
      generalize w i = j
      fin_cases j <;> simp
    simp_rw [he]
    rw [prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const]
    have hc : univ.filter (fun i => w i ≠ 1) = (univ.filter (fun i => w i = 1))ᶜ := by ext; simp
    rw [hc,card_compl,Fintype.card_fin]; rfl
  simp only [tableau,hw,alternate_eq _ _ Z,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,Pi.smul_apply,smul_eq_mul,young,mul_assoc]

theorem standard_tableau (j : Index N p) :
    ∃ u v w, tableau p u v w = young p j := by
  let w (i : Fin (N-2*p.val)) : Fin 2 := if i.val < j.val then 1 else 0
  refine ⟨fun _ => 0,fun _ => 1,w,?_⟩
  have hh : secondCount p w = j := by
    apply Fin.ext
    change #(univ.filter fun i => w i = 1) = j.val
    rw [← card_range j.val]
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun i _ l _ h => Fin.ext h) ?_
    · intro i hi
      simpa [w] using hi
    · intro i hi
      have hi' := mem_range.mp hi
      have hj : j.val < N-2*p.val+1 := j.isLt
      exact ⟨⟨i,by omega⟩,by simp [w,hi'],rfl⟩
  rw [tableau_eq,hh]
  simp [alternate]

def rowSpace := Submodule.span ℚ {f : Base → ℚ | ∃ u v w, f = tableau p u v w}

theorem rowSpace_eq : rowSpace p = Submodule.span ℚ (Set.range (young p)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨u,v,w,rfl⟩
    rw [tableau_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  apply Submodule.span_le.mpr
  rintro f ⟨j,rfl⟩
  obtain ⟨u,v,w,h⟩ := standard_tableau p j
  exact Submodule.subset_span ⟨u,v,w,h.symm⟩

theorem young_block (j : Index N p) (Z : Base) : young p j Z = block Z p 0 j := by
  simp [young,block,coeff_zero_eq_eval_zero]

theorem young_independent : LinearIndependent ℚ (young p) := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  have hz (M : Square N) (hm : Fixed Orbit M) : ∑ a, c a * read N M p 0 a = 0 := by
    have hs := mem_span_powers hm
    clear hm
    induction hs using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨Z,rfl⟩ := he
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,young_block,Pi.zero_apply,
        read_power] using congrFun h Z
    | zero => simp
    | add _ _ _ _ ih jh => simp [mul_add,sum_add_distrib,ih,jh]
    | smul a _ _ ih =>
      simp only [map_smul,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
      simpa [mul_left_comm,Finset.mul_sum] using congrArg (a * ·) ih
  have hh := hz _ (write_fixed (unitAt p 0 j))
  rw [read_write] at hh
  simpa [unitAt,Matrix.single_apply] using hh

theorem young_action (M : Base) (j : Index N p) :
    (fun Z => young p j (Z*M)) = ∑ a, block M p a j • young p a := by
  funext Z
  simp only [young_block,block_mul,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm]

end OsculatingCongruences.Binary.Construction
