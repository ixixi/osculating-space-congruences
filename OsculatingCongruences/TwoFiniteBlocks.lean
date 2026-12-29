module

public import OsculatingCongruences.TwoFiniteHermite

/-! Evaluating a binary relation in all two-row coefficient blocks. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary
variable {ι : Type} [Fintype ι] {s : ι → ℕ} {z : ι → ℚ} {m K N T : ℕ}
  {R : Base}

def homogeneous (p : ℚ[X][X]) (a : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ a

theorem homogeneous.mul {p q : ℚ[X][X]} {a b : ℕ} (hp : homogeneous p a)
    (hq : homogeneous q b) : homogeneous (p*q) (a+b) := by
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))

theorem homogeneous.pow {p : ℚ[X][X]} (hp : homogeneous p 1) (a : ℕ) :
    homogeneous (p^a) a := by
  induction a with
  | zero =>
    intro i
    rw [pow_zero,coeff_one]
    split <;> simp
  | succ a ih => rw [pow_succ];exact ih.mul hp

def entryForm (R : Base) (j : Fin 2) : ℚ[X][X] :=
  C (pencil 1 R 0 j) + C (pencil 1 R 1 j)*X

theorem entry_bound (R : Base) (j : Fin 2) : homogeneous (entryForm R j) 1 := by
  have h (i) : (pencil 1 R i j).natDegree ≤ 1 :=
    natDegree_add_le _ _ |>.trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  rintro (_|k)
  · simpa [entryForm] using h 0
  rw [entryForm,coeff_add,coeff_mul_X,coeff_C,coeff_C]
  split_ifs <;> simp_all

def part (R : Base) (p : Two.Shape N) (a b : Two.Index N p) : ℚ[X] :=
  ((entryForm R 0)^(N-2*p.val-b.val) * (entryForm R 1)^b.val).coeff a.val

def value (R : Base) (p : Two.Shape N) (a b : Two.Index N p) : ℚ[X] :=
  (pencil 1 R).det ^ p.val * part R p a b

theorem eval_value (R : Base) (p : Two.Shape N) (a b : Two.Index N p) (x : ℚ) :
    (value R p a b).eval x = block (1 + x • R) p a b := by
  rw [value,eval_mul,eval_pow,Critical.eval_det]
  have he (j : Fin 2) : (entryForm R j).map (evalRingHom x) =
      C ((1+x • R) 0 j) + C ((1+x • R) 1 j)*X := by
    simp [entryForm,pencil]
    ring
  rw [block,Matrix.of_apply]
  congr 1
  change evalRingHom x _ = _
  rw [part,← Polynomial.coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,he,he]

theorem value_bound (R : Base) (p : Two.Shape N) (a b : Two.Index N p)
    (h : m ≤ p.val) :
    ∃ q : ℚ[X], q.natDegree ≤ N-2*m ∧ value R p a b = (pencil 1 R).det^m * q := by
  have hd : (pencil 1 R).det.natDegree ≤ 2 := by simpa using det_degree 1 R
  have he : (part R p a b).natDegree ≤ N-2*p.val :=
    (((entry_bound R 0).pow _).mul ((entry_bound R 1).pow _) _).trans (by omega)
  refine ⟨(pencil 1 R).det^(p.val-m) * part R p a b,?_,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := Nat.mul_le_mul_left (p.val-m) hd
    have hp := p.isLt
    omega
  rw [value,← mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem decompose (R : Base) (d : Data N) (φ : ℚ[X] →ₗ[ℚ] ℚ) :
    applyTo (power (Fin N) (pencil 1 R)) φ =
      Two.assemble d.unit (fun p => Matrix.of (fun a b => φ (value R p a b))) := by
  ext x y
  have he : power (Fin N) (pencil 1 R) x y = ∑ p, ∑ a, ∑ b,
      C (d.unit p a b x y) * value R p a b := by
    apply Polynomial.funext
    intro z
    have hh := congrArg (fun A => A x y) (eval_pencil (I := Fin N) 1 R z)
    rw [d.powers] at hh
    simp only [Two.assemble,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply] at hh
    rw [hh]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_value,mul_comm]
  rw [applyTo_apply,he]
  simp only [Two.assemble,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,
    ← Polynomial.smul_eq_C_mul,map_sum,map_smul,smul_eq_mul]
  simp only [mul_comm]

theorem Relation.low (d : Data N) (hh : Two.Interval N T m)
    (h : Relation s z (N-2*m) ((pencil 1 R).det^m)) :
    applyTo (power (Fin N) (pencil 1 R)) h.action ∈ lowSpan Orbit T := by
  rw [decompose _ d,Two.assemble]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => ?_
  by_cases hp : p.val < m
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d.fixed p a b,
      (d.unitRank p a b).trans_le (hh.2.2.2 _ hp)⟩)
  obtain ⟨q,hq,he⟩ := value_bound R p a b (le_of_not_gt hp)
  simp [he,h.vanishes q hq]

end OsculatingCongruences.TwoFinite
