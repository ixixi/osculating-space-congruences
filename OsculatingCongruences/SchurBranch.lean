module
public import OsculatingCongruences.SchurAlternants
public import OsculatingCongruences.ModelProof.FrobeniusBase
public import Mathlib.GroupTheory.Perm.Fin

/-! The first letter filters the restriction to the group on the remaining positions. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.Word
open Matrix Finset Witness Frobenius
variable {d N : ℕ} (a : Label d (N+1)) (j : Fin d)

def sectionAt (j : Fin d) : V d (N+1) →ₗ[ℚ] V d N where
  toFun v x := v (Fin.cons j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sectionAt_apply (v : V d (N+1)) (x : W d N) : sectionAt j v x = v (Fin.cons j x) := rfl

def stage (k : ℕ) : Submodule ℚ (V d (N+1)) where
  carrier := {v | v ∈ high (N+1) a.val ∧ ∀ x : W d (N+1), k ≤ (x 0).val → v x = 0}
  zero_mem' := ⟨(high _ _).zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨(high _ _).add_mem hu hv,fun x hx => by rw [Pi.add_apply,hu' x hx,hv' x hx,zero_add]⟩
  smul_mem' := by
    rintro r u ⟨hu,hu'⟩
    exact ⟨(high _ _).smul_mem _ hu,fun x hx => by rw [Pi.smul_apply,hu' x hx,smul_zero]⟩

def read := (sectionAt j).comp (stage a (j.val+1)).subtype

theorem read_apply (v : stage a (j.val+1)) : read a j v = sectionAt j v.val := rfl

theorem section_stable : Stable (LinearMap.range (read a j)) := by
  rintro g _ ⟨v,rfl⟩
  let σ : Equiv.Perm (Fin (N+1)) := Equiv.Perm.decomposeFin.symm (0,g)
  have hσ : σ 0 = 0 := by simp [σ]
  have hv : act σ v.val ∈ stage a (j.val+1) :=
    ⟨high_act v.property.1 σ,fun y hy => v.property.2 (y ∘ σ) (by simpa [hσ] using hy)⟩
  refine ⟨⟨_,hv⟩,?_⟩
  funext x
  change v.val (Fin.cons j x ∘ σ) = v.val (Fin.cons j (x ∘ g))
  apply congrArg v.val
  funext i
  cases i using Fin.cases <;> simp [σ]

theorem leading_section (v : stage a (j.val+1)) {M : Mat d} (ht : Up M) :
    sectionAt j (power (Fin (N+1)) M *ᵥ v.val) =
      M j j • (power (Fin N) M *ᵥ sectionAt j v.val) := by
  let e := Fin.consEquiv (n := N) (fun _ => Fin d)
  funext x
  rw [sectionAt_apply,Pi.smul_apply]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · rw [smul_eq_mul,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp [power,e,Fin.consEquiv_apply,Fin.prod_univ_succ,sectionAt_apply,mul_assoc]
    exact Or.inl (Or.inl rfl)
  intro i _ hi
  refine sum_eq_zero fun y _ => ?_
  rcases lt_or_gt_of_ne hi with h|h
  · simp [power,e,Fin.consEquiv_apply,Fin.prod_univ_succ,ht _ _ h]
  have hz : v.val (e (i,y)) = 0 := v.property.2 _ (by simpa [e,Fin.consEquiv_apply] using
    (show j.val + 1 ≤ i.val from h))
  rw [hz,mul_zero]

theorem section_positive (v : stage a (j.val+1)) (hv : read a j v ≠ 0) : 0 < a.val j := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  have hh : v.val (Fin.cons j x) ≠ 0 := hx
  rw [← high_freq v.property.1 hh]
  unfold freq
  rw [Fin.sum_univ_succ]
  simp

theorem section_high (v : stage a (j.val+1)) (hp : 0 < a.val j) :
    read a j v ∈ high N (Frobenius.lower a j) := by
  intro M ht hu
  have hM : M.IsUpperTriangular := fun {i k} h => ht i k h
  have hn : M j j ≠ 0 := hM.det_ne_zero_iff.mp (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp hu)) j
  have he : chi a.val M = M j j * chi (Frobenius.lower a j) M := by
    have he' (i : Fin d) : M i i ^ a.val i =
        (if i = j then M i i else 1) * M i i ^ Frobenius.lower a j i := by
      by_cases hi : i = j
      · subst i; simp [Frobenius.lower,← pow_succ',Nat.sub_add_cancel hp]
      simp [Frobenius.lower,hi]
    simp only [chi,he',prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  have h := leading_section a j v ht
  rw [high_apply v.property.1 ht hu,map_smul,he,mul_smul] at h
  exact smul_right_injective _ hn h.symm

theorem section_nonzero (hr : Removable a j) :
    ∃ x ∈ LinearMap.range (read a j), x ≠ 0 := by
  have hh (t : Fin d) (ht : j < t) : a.val t < a.val j := by
    have h := hr.2 ht.le
    simp [Frobenius.lower,ht.ne'] at h
    have := hr.1
    omega
  obtain ⟨v,hv,x,hx,i,hi,h⟩ := column_extension a j hr.1 hh (fun m _ => high_exists m)
  let σ := Equiv.swap (0 : Fin (N+1)) i
  have hs : σ i = 0 := Equiv.swap_apply_right _ _
  have ht : act σ v ∈ stage a (j.val+1) :=
    ⟨high_act hv σ,fun y hy => h (y ∘ σ) (by rw [Function.comp_apply,hs]; exact hy)⟩
  refine ⟨_,⟨⟨_,ht⟩,rfl⟩,fun hz => hx ?_⟩
  let y := x ∘ σ
  have hy : y 0 = j := by simp [y,σ,hi]
  have he : Fin.cons j (y ∘ Fin.succ) = y := by
    funext k
    cases k using Fin.cases <;> simp [hy]
  have h' := congrFun hz (y ∘ Fin.succ)
  change v (Fin.cons j (y ∘ Fin.succ) ∘ σ) = 0 at h'
  rw [he,show y ∘ σ = x from funext fun l => congrArg x (Equiv.swap_apply_self 0 i l)] at h'
  exact h'

theorem section_full (hr : Removable a j) :
    LinearMap.range (read a j) = high N (Frobenius.pred a j hr).val := by
  obtain ⟨x,hx,hn⟩ := section_nonzero a j hr
  refine high_simple _ (section_stable a j) ?_ hx hn
  rintro y ⟨v,rfl⟩
  exact section_high a j v hr.1

theorem section_empty (hr : ¬ Removable a j) : LinearMap.range (read a j) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨v,rfl⟩
  rw [Submodule.mem_bot]
  exact by_contra fun hv => hr ⟨section_positive a j v hv,
    high_anti (section_high a j v (section_positive a j v hv)) hv⟩


theorem stage_zero : stage a 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  exact funext fun x => hv.2 x (Nat.zero_le _)

theorem stage_top : stage a d = high (N+1) a.val := by
  exact le_antisymm (fun _ h => h.1) fun _ h =>
    ⟨h,fun x hx => False.elim ((x 0).isLt.not_ge hx)⟩

def kernelEquiv : LinearMap.ker (read a j) ≃ₗ[ℚ] stage a j.val where
  toFun v := ⟨v.val.val,v.val.property.1,by
    intro x hx
    rcases hx.eq_or_lt with h|h
    · have he : Fin.cons j (x ∘ Fin.succ) = x := by
        funext i
        cases i using Fin.cases
        · exact Fin.ext h
        · rfl
      rw [← he]
      exact congrFun (LinearMap.mem_ker.mp v.property) (x ∘ Fin.succ)
    exact v.val.property.2 x h⟩
  invFun v := ⟨⟨v.val,v.property.1,fun x hx => v.property.2 x (by omega)⟩,by
    rw [LinearMap.mem_ker]
    funext x
    exact v.property.2 (Fin.cons j x) (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Module
def multiplicity (N : ℕ) (a : Label d N) : ℕ := finrank ℚ (high N a.val)

theorem multiplicity_zero (a : Label d 0) : multiplicity 0 a = 1 := by
  obtain ⟨v,hv,hn⟩ := high_exists 0 a
  have : Nontrivial (high 0 a.val) := ⟨⟨⟨v,hv⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  apply le_antisymm
  · have h := (high 0 a.val).finrank_le
    simpa [multiplicity,V,W,Module.finrank_pi] using h
  exact Module.finrank_pos

open scoped Classical in
theorem branching :
    multiplicity (N+1) a =
      ∑ j, if h : Removable a j then multiplicity N (Frobenius.pred a j h) else 0 := by
  let r (k : ℕ) := finrank ℚ (stage a k)
  let f (i : Fin d) := if h : Removable a i then multiplicity N (Frobenius.pred a i h) else 0
  have hr (i : Fin d) : f i + r i.val = r (i.val+1) := by
    have h := LinearMap.finrank_range_add_finrank_ker (read a i)
    rw [(kernelEquiv a i).finrank_eq] at h
    by_cases hi : Removable a i
    · rw [section_full a i hi] at h
      rw [show f i = _ from dite_eq_left hi]
      exact h
    rw [section_empty a i hi,finrank_bot] at h
    rw [show f i = 0 from dite_eq_right hi]
    exact h
  have h := sum_congr (s₁ := univ) rfl (fun i _ => hr i)
  rw [sum_add_distrib] at h
  have hsum : (∑ i : Fin d, r i.val) + r d = r 0 + ∑ i : Fin d, r (i.val+1) := by
    exact (Fin.sum_univ_castSucc (fun i : Fin (d+1) => r i.val)).symm.trans
      (Fin.sum_univ_succ (fun i : Fin (d+1) => r i.val))
  have h0 : r 0 = 0 := by rw [show r 0 = finrank ℚ (stage a 0) from rfl,stage_zero,finrank_bot]
  have hd : r d = multiplicity (N+1) a := by unfold r; rw [stage_top]; rfl
  change multiplicity (N+1) a = ∑ i, f i
  omega

end OsculatingCongruences.Schur.Word
