module
public import OsculatingCongruences.BinaryRealizationSplit

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

open Two.Pieri
variable {B : Type}

theorem power_row (t : ℚ) (y : Mat B N) (x : Binary N) (c : Words B N) :
    (power (Fin N) (torus t) * y) x c = t^(ones x) * y x c := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem x (mem_univ _) (fun z _ hz => ?_)]
  · have hh (i : Fin N) : torus t (x i) (x i) = t^((x i).val) := by
      generalize x i = j
      fin_cases j <;> simp [torus]
    simp [power,hh,ones,Finset.prod_pow_eq_pow_sum]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hz)
  rw [power,Matrix.of_apply,Finset.prod_eq_zero (mem_univ i) (by simp [torus,hi]),zero_mul]

def probes (B : Type) (N i : ℕ) : Submodule ℚ (Mat B N) :=
  Submodule.span ℚ {V : Mat B N | ∃ U x c, ones x = i ∧ V = probe U x c}

theorem probes_mem {i : ℕ} {Y : Mat B N}
    (hy : power (Fin N) (torus 2) * Y = (2 ^ i : ℚ) • Y)
    (Z : Square N) (hZ : Fixed Orbit Z) : Z * Y ∈ probes B N i := by
  have hz (x : Binary N) (c : Words B N) (hx : ones x ≠ i) : Y x c = 0 := by
    have h := congrArg (fun M => M x c) hy
    simp only [power_row,Matrix.smul_apply,smul_eq_mul] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (fun he =>
      hx ((pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective he))
  have h := mem_span_powers hZ
  clear hZ
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨U,rfl⟩ := h
    have e : power (Fin N) U * Y = ∑ x, probe U x (fun c => Y x c) := by
      ext x c
      simp [probe,Matrix.mul_apply,Matrix.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : ones x = i
    · exact Submodule.subset_span ⟨U,x,_,hx,rfl⟩
    have he : probe U x (fun c => Y x c) = 0 := by ext; simp [probe,hz x _ hx]
    rw [he]; exact Submodule.zero_mem _
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add V W _ _ hv hw => rw [Matrix.add_mul]; exact Submodule.add_mem _ hv hw
  | smul a V _ hv => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a hv

variable [Fintype B]

theorem generated (j : Key (Col B) N) :
    term j ∈ probes B N j.1.1.val := by
  let e := realization N
  let p := j.1.1
  let a := j.1.2
  have h : power (Fin N) (torus 2) * (e.unit p 0 a * term j) =
      (2^p.val : ℚ) • (e.unit p 0 a * term j) := by
    rw [← Matrix.mul_assoc,unit_weight,Matrix.smul_mul]
    rfl
  have hg := probes_mem h _ (e.fixed p a 0)
  rw [← Matrix.mul_assoc,unit_product] at hg
  change E j.1 * term j ∈ probes B N _ at hg
  rwa [E_term] at hg

end OsculatingCongruences.Binary.Construction

namespace OsculatingCongruences.Two.Pieri
open Binary.Construction

/-- The enlarged binary system constructed from word matrices. -/
def realization (B : Type) [Fintype B] (N : ℕ) : Data B N where
  split := split (Col B) N
  label a := (keys (Col B) N a).1.1.val
  valid a := by have := (keys (Col B) N a).1.1.isLt; omega
  width _ := rfl
  generated a := generated (keys (Col B) N a)

end OsculatingCongruences.Two.Pieri
