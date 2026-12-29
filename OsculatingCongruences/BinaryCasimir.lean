module
public import OsculatingCongruences.BinaryAction

/-! A quadratic central operator without a choice of a PBW basis. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Finset Two

variable {N : ℕ}

theorem up_down (p : Shape N) : up p * down p =
    diagonal (fun b => ((b.val+1:ℕ):ℚ)*((N-2*p.val-b.val:ℕ):ℚ)) := by
  ext a b
  rw [mul_apply]
  by_cases he : a = b
  · subst a
    rw [diagonal_apply_eq]
    by_cases h : b.val < N-2*p.val
    · let j : Index N p := ⟨b.val+1,by omega⟩
      rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ?_)]
      · simp [up,down,j]
      have hn : b.val+1 ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [up,hn]
    rw [show N-2*p.val-b.val = 0 by omega]
    simp [down,show N-2*p.val-b.val = 0 by omega]
  rw [diagonal_apply_ne _ he]
  refine sum_eq_zero fun j _ => ?_
  simp only [up,down,of_apply]
  split_ifs <;> first | exact (he (Fin.ext (by omega))).elim | simp

/-- The scalar for the normalization (N(N+2) - Casimir)/4. -/
def eigen (N i : ℕ) : ℚ := (i:ℚ)*((N:ℚ)-i+1)

theorem eigen_normal (i : ℕ) (hi : 2*i ≤ N) :
    (N:ℚ)*(N+2)-4*eigen N i = ((N-2*i:ℕ):ℚ)*(((N-2*i:ℕ):ℚ)+2) := by
  rw [Nat.cast_sub hi,eigen]
  push_cast
  ring

theorem eigen_strict {i j : ℕ} (hi : i < j) (hj : 2*j ≤ N) :
    eigen N i < eigen N j := by
  have hx : (i:ℚ) < j := by exact_mod_cast hi
  have hy : (i:ℚ) + j < (N:ℚ)+1 := by exact_mod_cast (show i+j < N+1 by omega)
  unfold eigen
  nlinarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

theorem scalar_action (p : Shape N) :
    d0 p * d1 p - up p * down p + d0 p = eigen N p.val • (1 : Block N p) := by
  rw [up_down]
  ext a b
  simp only [d0,d1,Matrix.add_apply,Matrix.sub_apply,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases h : a = b
  · subst a
    have hp : 2*p.val ≤ N := by have := p.isLt; omega
    have hb : b.val ≤ N-2*p.val := Nat.le_of_lt_succ b.isLt
    simp only [diagonal_apply_eq,Matrix.one_apply_eq,Nat.cast_add,Nat.cast_sub hb,
      Nat.cast_sub hp,Nat.cast_mul,eigen]
    push_cast
    ring
  simp [h]

def central (e : Data N) (w : ℕ → ℚ) :=
  assemble e.unit fun p => w p.val • (1 : Block N p)

variable {e : Data N}

theorem central_one (e : Data N) : central e (fun _ => 1) = 1 := by
  simp only [central,one_smul]
  exact (unit_assemble e).symm

theorem central_mul (he : Multiplicative e) (u v : ℕ → ℚ) :
    central e u * central e v = central e (fun i => u i * v i) := by
  rw [central,central,he]
  simp only [central,Matrix.smul_mul,Matrix.one_mul,mul_smul]

theorem central_jet (he : Multiplicative e) : central e (eigen N) ∈ jet (Fin N) 1 2 := by
  have h1 := multiply (first_tangent e) (second_tangent e)
  have h2 := multiply (upper_tangent e) (lower_tangent e)
  have h3 : assemble e.unit d0 ∈ jet (Fin N) 1 2 := jet_mono _ _ (by decide) (first_tangent e)
  rw [he] at h1 h2
  have h4 := (jet (Fin N) (1:Base) 2).add_mem ((jet (Fin N) (1:Base) 2).sub_mem h1 h2) h3
  rw [assemble_sub,assemble_sum] at h4
  simpa only [central,scalar_action] using h4

theorem shifted_jet (he : Multiplicative e) (c : ℚ) :
    central e (fun i => eigen N i - c) ∈ jet (Fin N) 1 2 := by
  have h : (1 : Square N) ∈ jet (Fin N) 1 2 := by
    rw [← power_one (Fin N) (Fin 2)]
    exact power_mem _ _ _
  rw [unit_assemble e] at h
  have h' := (jet (Fin N) (1:Base) 2).sub_mem (central_jet he)
    ((jet (Fin N) (1:Base) 2).smul_mem c h)
  rw [central,assemble_scale,assemble_sub] at h'
  simpa only [central,sub_smul] using h'

def kill (N : ℕ) (S : Finset ℕ) (i : ℕ) := ∏ j ∈ S, (eigen N i - eigen N j)

theorem kill_jet (he : Multiplicative e) (S : Finset ℕ) :
    central e (kill N S) ∈ jet (Fin N) 1 (2*S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show kill N ∅ = (fun _ => 1) by funext; simp [kill],central_one,
      ← power_one (Fin N) (Fin 2)]
    exact power_mem _ _ _
  | @insert j S hj ih =>
    have h := multiply (shifted_jet he (eigen N j)) ih
    rw [central_mul he] at h
    rw [card_insert_of_notMem hj,show 2*(S.card+1) = 2+2*S.card by omega]
    simpa only [central,kill,prod_insert hj] using h

end OsculatingCongruences.Binary
