module
public import OsculatingCongruences.BinaryRealizationBound

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

def affineFactor (i : Fin 2) (t : ℚ) (M : Base) := M 0 i + M 1 i * t

theorem prepend_affine {f : Base → ℚ} (hf : WordForm N f) (i : Fin 2) (t : ℚ) :
    WordForm (N+1) (affineFactor i t * f) := by
  obtain ⟨φ,hφ⟩ := hf.row 0 (Pi.single i 1)
  obtain ⟨ψ,hψ⟩ := hf.row 1 (Pi.single i 1)
  refine ⟨φ+t • ψ,fun M => ?_⟩
  simp [hφ,hψ,rowForm,mulVec_single,affineFactor]
  ring

theorem many_affine {f : Base → ℚ} (hf : WordForm N f) (i : Fin 2) (t : ℚ) (k : ℕ) :
    WordForm (N+k) (affineFactor i t ^ k * f) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ',mul_assoc,Nat.add_assoc] using prepend_affine ih i t

theorem read_exists (p : Shape N) (a b : Index N p) :
    ∃ φ : Square N →ₗ[ℚ] ℚ, ∀ M, φ (power (Fin N) M) = block M p a b := by
  let s := N-2*p.val
  have hp : 2*p.val ≤ N := by have := p.isLt; omega
  have hb : b.val ≤ s := Nat.le_of_lt_succ b.isLt
  have hw (t : ℚ) := (many_affine (many_affine (word_one (B := Fin 2)) 1 t b.val)
    0 t (s-b.val)).dets (1 : Base) p.val
  simp only [zero_add,Nat.add_sub_of_le hb,show s+2*p.val=N by unfold s; omega,mul_one] at hw
  unfold WordForm at hw
  choose φ hφ using hw
  refine ⟨∑ i : Fin (s+1), Many.factor a.val i • φ (Many.node i),fun M => ?_⟩
  have hh := Many.extract _ (affine_degree (M 0 0) (M 1 0) (M 0 1) (M 1 1)
    (s-b.val) b.val) a.val
  rw [Nat.sub_add_cancel hb] at hh
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,hφ,Pi.mul_apply,Pi.pow_apply,major_eq,
    Matrix.mul_one,smul_eq_mul,block,Matrix.of_apply]
  change _ = M.det ^ p.val * (affine (M 0 0) (M 1 0) (M 0 1) (M 1 1) (s-b.val) b.val).coeff a.val
  rw [← hh,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [affine,eval_mul,eval_pow,eval_add,eval_C,eval_X,affineFactor]
  ring

def read (N : ℕ) : Square N →ₗ[ℚ] Blocks N where
  toFun Y p := of fun a b => (read_exists p a b).choose Y
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem read_power (N : ℕ) (M : Base) : read N (power (Fin N) M) = block M := by
  ext p a b
  exact (read_exists p a b).choose_spec M

theorem read_mul {Y Z : Square N} (hy : Fixed Orbit Y) (hz : Fixed Orbit Z) :
    read N (Y*Z) = read N Y * read N Z := by
  have ht := mem_span_powers hy
  clear hy
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,rfl⟩ := h
    have hu := mem_span_powers hz
    clear hz
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨L,rfl⟩ := h
      rw [← power_mul,read_power,read_power,read_power]
      exact funext fun p => block_mul M L p
    | zero => simp
    | add X Y _ _ h₁ h₂ => rw [mul_add,map_add,h₁,h₂,map_add,mul_add]
    | smul a X _ h => rw [Matrix.mul_smul,map_smul,h,map_smul,mul_smul_comm]
  | zero => simp
  | add X Y _ _ h₁ h₂ => rw [add_mul,map_add,h₁,h₂,map_add,add_mul]
  | smul a X _ h => rw [Matrix.smul_mul,map_smul,h,map_smul,smul_mul_assoc]

def restrict (N : ℕ) : Invariants N →ₗ[ℚ] Blocks N := (read N).comp (Invariants N).subtype

theorem closed_mul {F G : Blocks N} (hF : F ∈ LinearMap.range (restrict N))
    (hG : G ∈ LinearMap.range (restrict N)) : F*G ∈ LinearMap.range (restrict N) := by
  obtain ⟨Y,rfl⟩ := hF
  obtain ⟨Z,rfl⟩ := hG
  exact ⟨⟨Y.val*Z.val,fixed_mul Y.property Z.property⟩,read_mul Y.property Z.property⟩

theorem block_mem (N : ℕ) (M : Base) : block M ∈ LinearMap.range (restrict N) :=
  ⟨⟨power (Fin N) M,power_fixed _ _⟩,read_power N M⟩

end OsculatingCongruences.Binary.Construction
