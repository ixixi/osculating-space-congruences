module
public import OsculatingCongruences.BinaryCurve

/-! The first derivatives of the four elementary matrix directions. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Finset Polynomial Two

variable {N : ℕ} (e : Data N)

abbrev Blocks (N : ℕ) := (p : Shape N) → Block N p

/-- Multiplication of matrix units in the chosen two-row basis. -/
def Multiplicative : Prop :=
  ∀ F G : Blocks N, assemble e.unit F * assemble e.unit G =
    assemble e.unit (fun p => F p * G p)

theorem assemble_sum (F G : Blocks N) :
    assemble e.unit F + assemble e.unit G = assemble e.unit (fun p => F p + G p) := by
  simp [assemble,add_smul,sum_add_distrib]

theorem assemble_sub (F G : Blocks N) :
    assemble e.unit F - assemble e.unit G = assemble e.unit (fun p => F p - G p) := by
  simp [assemble,sub_smul,sum_sub_distrib]

theorem assemble_scale (c : ℚ) (F : Blocks N) :
    c • assemble e.unit F = assemble e.unit (fun p => c • F p) := by
  simp [assemble,smul_sum,mul_smul]

theorem unit_assemble : (1 : Square N) = assemble e.unit (fun _ => 1) := by
  rw [← power_one (Fin N) (Fin 2),e.powers]
  congr 1
  funext p
  ext a b
  simp [block,Matrix.one_apply,coeff_X_pow,Fin.val_inj]

theorem extract_action (D : Base)
    (Q : (p : Shape N) → Index N p → Index N p → ℚ[X])
    (he : ∀ t p a b, block (1 + t • D) p a b = (Q p a b).eval t) :
    layer (Fin N) 1 D 1 =
      assemble e.unit (fun p => of fun a b => (Q p a b).coeff 1) := by
  ext x y
  have h : power (Fin N) (pencil 1 D) x y =
      ∑ p, ∑ a, ∑ b, Q p a b * C (e.unit p a b x y) := by
    apply Polynomial.funext
    intro t
    have ht : eval t (power (Fin N) (pencil 1 D) x y) =
        power (Fin N) (1 + t • D) x y := by
      simp only [power,pencil,of_apply,eval_prod,eval_add,eval_C,eval_mul,
        eval_X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
    rw [ht,e.powers]
    simp [assemble,he,eval_finsetSum,Matrix.sum_apply]
  rw [layer,map_apply,h]
  simp [assemble,finsetSum_coeff,Matrix.sum_apply]

def d0 (p : Shape N) : Block N p := diagonal fun b => (p.val + (N-2*p.val-b.val) : ℕ)
def d1 (p : Shape N) : Block N p := diagonal fun b => (p.val + b.val : ℕ)
def up (p : Shape N) : Block N p := of fun a b => if a.val+1 = b.val then (b.val:ℚ) else 0
def down (p : Shape N) : Block N p := of fun a b =>
  if b.val+1 = a.val then ((N-2*p.val-b.val:ℕ):ℚ) else 0

theorem tangent (F : Blocks N) (D : Base)
    (Q : (p : Shape N) → Index N p → Index N p → ℚ[X])
    (he : ∀ t p a b, block (1 + t • D) p a b = (Q p a b).eval t)
    (hf : ∀ p a b, (Q p a b).coeff 1 = F p a b) :
    assemble e.unit F ∈ jet (Fin N) 1 1 := by
  have h := layer_mem (Fin N) (1:Base) D (le_refl 1)
  rw [extract_action e D Q he] at h
  convert h using 2
  funext p
  exact Matrix.ext fun a b => (hf p a b).symm

theorem first_tangent : assemble e.unit d0 ∈ jet (Fin N) 1 1 := by
  refine tangent e _ (Matrix.single 0 0 1) (fun p a b =>
    if a = b then (X+1)^(p.val+(N-2*p.val-b.val)) else 0) ?_ ?_
  · intro t p a b
    simp [block,Matrix.det_fin_two,pow_add]
    rw [show 1+C t = C (t+1) by simp [add_comm],← C_pow,coeff_C_mul_X_pow,
      add_comm 1 t]
    simp only [Fin.val_inj]
    split <;> simp
  · intro p a b
    by_cases h : a = b
    · subst a
      simp only [ite_true,d0,diagonal_apply_eq]
      rw [← map_one (C : ℚ →+* ℚ[X]), coeff_X_add_C_pow]
      simp
    simp [d0,h]

theorem second_tangent : assemble e.unit d1 ∈ jet (Fin N) 1 1 := by
  refine tangent e _ (Matrix.single 1 1 1) (fun p a b =>
    if a = b then (X+1)^(p.val+b.val) else 0) ?_ ?_
  · intro t p a b
    simp [block,Matrix.det_fin_two,mul_pow,pow_add]
    rw [show 1+C t = C (t+1) by simp [add_comm],← C_pow,coeff_C_mul_X_pow,
      add_comm 1 t]
    simp only [Fin.val_inj]
    split <;> simp
  · intro p a b
    by_cases h : a = b
    · subst a
      simp only [ite_true,d1,diagonal_apply_eq]
      rw [← map_one (C : ℚ →+* ℚ[X]), coeff_X_add_C_pow]
      simp
    simp [d1,h]

theorem upper_tangent : assemble e.unit up ∈ jet (Fin N) 1 1 := by
  refine tangent e _ (Matrix.single 0 1 1) (fun _ a b =>
    C (b.val.choose a.val : ℚ) * X^(b.val-a.val)) ?_ ?_
  · intro t p a b
    simp [block,Matrix.det_fin_two,
      add_comm (C t),coeff_X_add_C_pow,mul_comm]
  · intro p a b
    rw [coeff_C_mul_X_pow,up,of_apply]
    by_cases h : a.val+1 = b.val
    · simp [← h,Nat.choose_succ_self_right]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem lower_tangent : assemble e.unit down ∈ jet (Fin N) 1 1 := by
  refine tangent e _ (Matrix.single 1 0 1) (fun p a b =>
    if b.val ≤ a.val then C (((N-2*p.val-b.val).choose (a.val-b.val)):ℚ) * X^(a.val-b.val)
    else 0) ?_ ?_
  · intro t p a b
    simp [block,Matrix.det_fin_two,
      coeff_mul_X_pow',Two.coeff_binomial]
    split <;> simp [mul_comm]
  · intro p a b
    rw [down,of_apply]
    split_ifs with h h'
    · rw [coeff_C_mul_X_pow,show a.val-b.val = 1 by omega]
      simp
    · rw [coeff_C_mul_X_pow]
      split <;> first | rfl | omega
    · omega
    · simp

end OsculatingCongruences.Binary
