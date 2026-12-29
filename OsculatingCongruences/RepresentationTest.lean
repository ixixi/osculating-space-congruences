module
public import OsculatingCongruences.MultiSupport
public import OsculatingCongruences.RepresentationDescent

/-! Coefficients of simple permutation modules. Only the scalar-commutant
property of a chosen simple is used in the support implication. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Representation
open Matrix Witness Jet.Multi Finset

variable {I A B D : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype D]
  {r T : ℕ}

structure Simple (I : Type) (r : ℕ) where
  act : Equiv.Perm I → Matrix (Fin r) (Fin r) ℚ
  inv : ∀ g, act g * act g.symm = 1
  schur : ∀ M : Matrix (Fin r) (Fin r) ℚ, (∀ g, act g.symm * M * act g = M) → ∃ q : ℚ, M = q • 1

structure Inclusion (s : Simple I r) (A : Type) where
  val : Matrix (I → A) (Fin r) ℚ
  equivariant : ∀ g : Equiv.Perm I, ∀ x j, val (x ∘ g) j = (val * s.act g) x j

structure Projection (s : Simple I r) (A : Type) where
  val : Matrix (Fin r) (I → A) ℚ
  equivariant : ∀ g : Equiv.Perm I, ∀ j x, val j (x ∘ g) = (s.act g.symm * val) j x

variable {s : Simple I r}

omit [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] in
theorem unit_fixed (E : Inclusion s A) (P : Projection s B) :
    Fixed Orbit (E.val * P.val) := by
  rintro x y _ _ ⟨g,rfl,rfl⟩
  conv_rhs => rw [mul_apply]; simp only [E.equivariant,P.equivariant]
  rw [← mul_apply, Matrix.mul_assoc E.val,← Matrix.mul_assoc (s.act g),s.inv,Matrix.one_mul]

theorem acts (P : Projection s A) (E : Inclusion s B) (M : Mat I A B) (hm : Fixed Orbit M) :
    ∃ q : ℚ, P.val * M * E.val = q • 1 := by
  apply s.schur
  intro g
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ E.val]
  ext i j
  rw [mul_apply, mul_apply, ← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl B))
    (fun z => (P.val * M) i z * E.val z j)]
  refine sum_congr rfl fun y _ => ?_
  change _ = (P.val * M) i (y ∘ g) * E.val (y ∘ g) j
  rw [E.equivariant]
  congr 1
  rw [mul_apply, mul_apply, ← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl A))
    (fun z => P.val i z * M z (y ∘ g))]
  refine sum_congr rfl fun x _ => ?_
  rw [hm x y _ _ ⟨g,rfl,rfl⟩,← P.equivariant]
  rfl

theorem vanishes (P : Projection s A) (E : Inclusion s B) (M : Mat I A B) (hm : Fixed Orbit M)
    (hr : M.rank < r) : P.val * M * E.val = 0 := by
  obtain ⟨q,hq⟩ := acts P E M hm
  rw [hq]
  by_cases h : q = 0
  · rw [h,zero_smul]
  have h' := (rank_mul_le_left (P.val * M) E.val).trans_lt
    ((rank_mul_le_right P.val M).trans_lt hr)
  rw [hq,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h),
    rank_one,Fintype.card_fin] at h'
  exact False.elim (lt_irrefl _ h')

def entry (P : Projection s A) (E : Inclusion s B) (i : Fin r) : Mat I A B →ₗ[ℚ] ℚ where
  toFun := fun M => (P.val * M * E.val) i i
  map_add' := by intro M N; simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro a M; simp [Matrix.mul_smul,Matrix.smul_mul]

theorem entry_high (P : Projection s A) (E : Inclusion s B) (i : Fin r) (ht : T < r) :
    High I T (fun X => entry P E i (power I X)) := by
  refine ⟨entry P E i,?_,fun _ => rfl⟩
  intro M h
  induction h using Submodule.span_induction with
  | mem M hm =>
    change (P.val * M * E.val) i i = 0
    rw [vanishes P E M hm.1 (hm.2.trans_lt ht)]
    rfl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul a x _ hx => rw [map_smul,hx,smul_zero]

def entries (s : Simple I r) (A B : Type) [Fintype A] [Fintype B] :
    Submodule ℚ (Jet.Multi.Fun A B) :=
  Submodule.span ℚ {f | ∃ (P : Projection s A) (E : Inclusion s B) (i : Fin r),
    f = fun X => entry P E i (power I X)}

theorem entries_high (ht : T < r) {f : Jet.Multi.Fun A B} (h : f ∈ entries s A B) :
    High I T f := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨P,E,i,rfl⟩ := hf
    exact entry_high P E i ht
  | zero => exact ⟨0,fun _ _ => rfl,fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,ep⟩ := hx
    obtain ⟨q,hq,eq⟩ := hy
    exact ⟨p+q,fun M h => by simp [hp M h,hq M h],fun X => by simp [ep,eq]⟩
  | smul a x _ hx =>
    obtain ⟨p,hp,ep⟩ := hx
    exact ⟨a • p,fun M h => by simp [hp M h],fun X => by simp [ep]⟩

end OsculatingCongruences.Representation
