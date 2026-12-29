module
public import OsculatingCongruences.BinaryData
public import OsculatingCongruences.Polarization

/-! Closure of the jet filtration under multiplication at the identity. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Finset Polynomial

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

theorem coeff_mem (W : Submodule ℚ (Matrix A B ℚ)) (P : Matrix A B ℚ[X])
    (h : ∀ t : ℚ, P.map (eval t) ∈ W) (u : ℕ) :
    P.map (fun p => p.coeff u) ∈ W := by
  let n := ∑ x, ∑ y, (P x y).natDegree
  have hd (x y) : (P x y).natDegree ≤ n :=
    (single_le_sum (f := fun b => (P x b).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (single_le_sum (f := fun a => ∑ b, (P a b).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ x))
  have he : P.map (fun p => p.coeff u) =
      ∑ i : Fin (n+1), Many.factor u i • P.map (eval (Many.node i)) := by
    ext x y
    simp only [Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact (Many.extract _ (hd x y) _).symm
  rw [he]
  exact W.sum_mem fun _ _ => W.smul_mem _ (h _)

theorem curve_mem (I : Type) [Fintype I] [DecidableEq I] (M : Matrix A B ℚ)
    (P : Matrix A B ℚ[X]) (h : P.map (eval 0) = M) (k : ℕ) :
    (power I P).map (fun p => p.coeff k) ∈ jet I M k := by
  have hd (a b) : X ∣ P a b - C (M a b) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_C]
    exact sub_eq_zero.mpr (congrArg (fun Q => Q a b) h)
  choose D hD using hd
  let Q (j : ℕ) : Matrix (I → A) (I → B) ℚ[X] := of fun x y =>
    ∑ s ∈ powersetCard j (univ : Finset I),
      (∏ i ∈ s, D (x i) (y i)) * ∏ i ∈ sᶜ, C (M (x i) (y i))
  have he (x y) : power I P x y = ∑ j ∈ range (Fintype.card I+1), Q j x y * X^j := by
    have h' (a b) : P a b = X * D a b + C (M a b) := sub_eq_iff_eq_add.mp (hD a b)
    simp only [power,of_apply,h']
    rw [prod_add,sum_powerset,card_univ]
    refine sum_congr rfl fun j _ => ?_
    rw [show Q j x y = _ from rfl]
    simp only [Q,of_apply,Finset.sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hS).2,← compl_eq_univ_sdiff]
    ring
  have hv (j t) : (Q j).map (eval t) = layer I M ((of D).map (eval t)) j := by
    ext x y
    rw [Polarization.layer_apply]
    simp only [Q,Matrix.map_apply,of_apply,eval_finsetSum,eval_mul,eval_prod,eval_C]
    exact sum_congr rfl fun S _ => by
      rw [prod_coe_sort S (fun i => eval t (D (x i) (y i)))]
  have hx : (power I P).map (fun p => p.coeff k) =
      ∑ j ∈ range (Fintype.card I+1),
        if j ≤ k then (Q j).map (fun p => p.coeff (k-j)) else 0 := by
    ext x y
    rw [Matrix.map_apply,he,finsetSum_coeff,Matrix.sum_apply]
    exact sum_congr rfl fun j _ => by rw [coeff_mul_X_pow']; split <;> rfl
  rw [hx]
  refine Submodule.sum_mem _ fun j _ => ?_
  split
  · rename_i hj
    exact coeff_mem _ _ (fun t => by rw [hv];exact layer_mem _ _ _ hj) _
  exact Submodule.zero_mem _

omit [Fintype A] [Fintype B] in
theorem layer_scale (M D : Matrix A B ℚ) (t : ℚ) (j : ℕ) :
    layer I M (t • D) j = (t^j) • layer I M D j := by
  ext x y
  rw [Matrix.smul_apply,Polarization.layer_apply,Polarization.layer_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_coe,(mem_powersetCard.mp hS).2,mul_assoc]

variable [DecidableEq A]
omit [Fintype B] in
theorem layers_mul (D E : Matrix A A ℚ) (j k : ℕ) :
    layer I 1 D j * layer I 1 E k ∈ jet I 1 (j+k) := by
  let Z (i : ℕ) := layer I 1 D i * layer I 1 E (j+k-i)
  let P : Matrix (I → A) (I → A) ℚ[X] := of fun x y =>
    ∑ i ∈ range (j+k+1), C (Z i x y)*X^i
  have he (t : ℚ) : P.map (eval t) =
      (power I (pencil 1 (t • D) * pencil 1 E)).map (fun p => p.coeff (j+k)) := by
    ext x y
    rw [power_mul,Matrix.map_apply,Matrix.map_apply,mul_apply,finsetSum_coeff]
    simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [sum_comm]
    simp only [P,of_apply,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    refine sum_congr rfl fun i _ => ?_
    change Z i x y * t^i = (layer I 1 (t • D) i * layer I 1 E (j+k-i)) x y
    rw [layer_scale,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]
  have hm (t : ℚ) : P.map (eval t) ∈ jet I 1 (j+k) := by
    rw [he]
    apply curve_mem
    have h (L : Matrix A A ℚ) : (pencil 1 L).map (evalRingHom 0) = 1 := by
      ext x y
      simp [pencil]
    exact (Matrix.map_mul (f := evalRingHom 0)).trans (by rw [h,h,Matrix.one_mul])
  have hz : P.map (fun p => p.coeff j) = layer I 1 D j * layer I 1 E k := by
    ext x y
    simp only [Matrix.map_apply,P,of_apply,finsetSum_coeff,coeff_C_mul_X_pow]
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)) (fun _ _ h => by simp [h.symm])]
    simp [Z]
  exact hz ▸ coeff_mem _ P hm j


theorem multiply {Y Z : Matrix (I → A) (I → A) ℚ} {j k : ℕ}
    (hy : Y ∈ jet I 1 j) (hz : Z ∈ jet I 1 k) : Y*Z ∈ jet I 1 (j+k) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  | mem Y h =>
    obtain ⟨r,hr,D,rfl⟩ := h
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx
    | mem Z h =>
      obtain ⟨s,hs,E,rfl⟩ := h
      exact jet_mono _ _ (Nat.add_le_add hr hs) (layers_mul D E r s)

end OsculatingCongruences.Binary
