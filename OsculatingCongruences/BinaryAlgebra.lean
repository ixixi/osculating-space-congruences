module
public import OsculatingCongruences.BinarySubstitution
public import OsculatingCongruences.BinaryAction
public import OsculatingCongruences.TwoRate
public import OsculatingCongruences.RepresentationTrace

/-! Multiplication in a binary decomposition follows from its rank and power formulas. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Finset Two

variable {N : ℕ} (e : Data N)

def assembly : Blocks N →ₗ[ℚ] Square N where
  toFun := assemble e.unit
  map_add' := fun F G => (assemble_sum e F G).symm
  map_smul' := fun c F => (assemble_scale e c F).symm

theorem assembly_injective : Function.Injective (assembly e) := by
  intro F G h
  have hz : assemble e.unit (F-G) = 0 := by
    change assembly e (F-G) = 0
    rw [map_sub,h,sub_self]
  have hs := e.rankSum (F-G)
  rw [hz,rank_zero] at hs
  refine sub_eq_zero.mp (funext fun p => ?_)
  have ha : 2*p.val ≤ N := by have := p.isLt;omega
  have hm : mult N p.val ≠ 0 := by
    intro he
    have hh := mult_formula ha
    rw [he,mul_zero] at hh
    exact (Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (show p.val ≤ N by omega))).ne hh
  have hp := single_le_sum (f := fun p => ((F-G) p).rank * mult N p.val)
    (fun _ _ => Nat.zero_le _) (mem_univ p)
  rw [← hs] at hp
  have hr := (mul_eq_zero.mp (Nat.eq_zero_of_le_zero hp)).resolve_right hm
  have hh : LinearMap.range ((F-G) p).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have he := LinearMap.range_eq_bot.mp hh
  ext i j
  have hi := LinearMap.congr_fun he (Pi.single j 1)
  simpa using congrFun hi i

include e in
theorem block_span (F : Blocks N) :
    F ∈ Submodule.span ℚ (Set.range (block (N := N))) := by
  let P := Submodule.span ℚ (Set.range (block (N := N)))
  have hf : Fixed Orbit (assembly e F) := by
    change assemble e.unit F ∈ fixedSpace Orbit
    exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (e.fixed p a b)
  have hh : assembly e F ∈ P.map (assembly e) := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P.map (assembly e)),
      Submodule.mem_dualCoannihilator]
    intro φ hφ
    apply Arithmetic.on_invariants φ _ _ hf
    intro M
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    exact ⟨block M,Submodule.subset_span (Set.mem_range_self _), (e.powers M).symm⟩
  obtain ⟨G,hG,he⟩ := hh
  exact assembly_injective e he ▸ hG

theorem Data.multiplicative : Multiplicative e := by
  intro F G
  change assembly e F * assembly e G = assembly e (F*G)
  have hF := block_span e F
  have hG := block_span e G
  induction hF using Submodule.span_induction with
  | mem F hf =>
    obtain ⟨M,rfl⟩ := hf
    induction hG using Submodule.span_induction with
    | mem G hg =>
      obtain ⟨L,rfl⟩ := hg
      have h (D : Base) : assembly e (block D) = power (Fin N) D := (e.powers D).symm
      have hh : (block M : Blocks N) * block L = block (M*L) :=
        funext fun p => (block_mul M L p).symm
      rw [hh,h,h,h,power_mul]
    | zero => simp
    | add F G _ _ h₁ h₂ => rw [mul_add,map_add,map_add,mul_add,h₁,h₂]
    | smul a F _ h => rw [mul_smul_comm,map_smul,map_smul,Matrix.mul_smul,h]
  | zero => simp
  | add F G _ _ h₁ h₂ => rw [add_mul,map_add,map_add,add_mul,h₁,h₂]
  | smul a F _ h => rw [smul_mul_assoc,map_smul,map_smul,Matrix.smul_mul,h]

end OsculatingCongruences.Binary
