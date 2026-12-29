module
public import OsculatingCongruences.ArithmeticPrecision

/-! Counting words below a Hamming-weight cutoff. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Finset

variable {A : Type} [Fintype A] [DecidableEq A]

theorem count_below (o : A) (N r : ℕ) :
    (univ.filter fun w : Fin N → A => (univ.filter fun i => w i ≠ o).card < r).card =
      ∑ i ∈ range r, N.choose i * (Fintype.card A - 1)^i := by
  induction N generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [sum_range_succ',Nat.choose_eq_zero_of_lt]
  | succ N ih =>
    cases r with
    | zero => simp
    | succ r =>
      let e := Fin.consEquiv (n := N) (fun _ => A)
      let w (x : Fin N → A) := (univ.filter fun i => x i ≠ o).card
      let W (x : Fin (N+1) → A) := (univ.filter fun i => x i ≠ o).card
      have he (a : A) (x : Fin N → A) : W (e (a,x)) = (if a = o then 0 else 1) + w x := by
        have h (m : ℕ) (y : Fin m → A) : (univ.filter fun i => y i ≠ o).card =
            ∑ i, if y i ≠ o then 1 else 0 := by rw [sum_boole,Nat.cast_id]
        unfold W w
        rw [h,h,Fin.sum_univ_succ]
        simp [e,Fin.consEquiv_apply]
      let q := Fintype.card A - 1
      let c (s : ℕ) := ∑ i ∈ range s, N.choose i * q^i
      have hc (a : A) : (∑ x : Fin N → A, if W (e (a,x)) < r+1 then 1 else 0) =
          if a = o then c (r+1) else c r := by
        by_cases ha : a = o
        · simpa [he,ha,c,q,w] using ih (r+1)
        simpa [he,ha,c,q,w,add_comm 1] using ih r
      calc
        _ = ∑ y : Fin (N+1) → A, if W y < r+1 then 1 else 0 := by simp [W]
        _ = ∑ a : A, if a = o then c (r+1) else c r := by
          rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
          exact sum_congr rfl fun a _ => hc a
        _ = c (r+1) + q * c r := by
          rw [← add_sum_erase _ _ (mem_univ o)]
          have h : (∑ a ∈ univ.erase o, if a = o then c (r+1) else c r) = q * c r := by
            rw [sum_congr rfl (g := fun _ => c r)
              (fun a ha => by simp [(mem_erase.mp ha).1])]
            simp [q]
          simp [h]
        _ = _ := by
          unfold c q
          rw [sum_range_succ',sum_range_succ' (fun i => (N+1).choose i * (Fintype.card A - 1)^i)]
          simp only [Nat.choose_succ_succ,add_mul,sum_add_distrib,Nat.choose_zero_right]
          have hz (i : ℕ) : N.choose i * (Fintype.card A - 1)^(i+1) =
              (Fintype.card A - 1) * (N.choose i * (Fintype.card A - 1)^i) := by ring
          simp_rw [hz]
          rw [← mul_sum]
          simp only [Nat.succ_eq_add_one]
          omega

end OsculatingCongruences.Arithmetic
