module
public import OsculatingCongruences.SchurForms

/-! Completion of one common output flag, including the singular case. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Module Finset Jet Jet.Multi Jet.Rect Representation
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
  {F : Flag n A} {e : A ≃ Row n} {v : ShapeIndex n} {p : Multi.Fun A B}

theorem independent_minor {r : Height n} {V : Size r → B → ℚ}
    (h : minor F r V ≠ 0) : LinearIndependent ℚ (F ∘ pre r) := by
  obtain ⟨X,hX⟩ := Function.ne_iff.mp h
  let M := Matrix.of fun i j => F (pre r i) ⬝ᵥ (X *ᵥ V j)
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hX)
  let Y := Matrix.of fun a j => (X *ᵥ V j) a
  exact LinearIndependent.of_comp Y.vecMulLinear (Matrix.linearIndependent_rows_of_isUnit hu)

theorem zero_minor {r : Height n} (h : ¬LinearIndependent ℚ (F ∘ pre r))
    (V : Size r → B → ℚ) : minor F r V = 0 := by
  by_contra hz
  exact h (independent_minor hz)

variable [DecidableEq A] [DecidableEq B]

def standardFlag (e : A ≃ Row n) : Flag n A :=
  fun i => Pi.single (e.symm i.castSucc) 1

omit [Fintype B] [DecidableEq B] in
theorem extend_rows {ι : Type} (j : ι ↪ A) {w : ι → A → ℚ} (h : LinearIndependent ℚ w) :
    ∃ L : Matrix A A ℚ, IsUnit L ∧ ∀ i, L (j i) = w i := by
  let b := Pi.basisFun ℚ A
  have hi := b.linearIndependent.comp j j.injective
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Basis.span hi).equiv (Basis.span h) (Equiv.refl ι))
  refine ⟨(LinearMap.toMatrix' g.toLinearMap)ᵀ,?_,fun i => ?_⟩
  · rw [Matrix.isUnit_transpose]
    refine ⟨⟨_,LinearMap.toMatrix' g.symm.toLinearMap,?_,?_⟩,rfl⟩ <;>
      rw [← LinearMap.toMatrix'_comp] <;> simp
  · have H := hg ((Basis.span hi) i)
    rw [Basis.equiv_apply,Basis.span_apply,Basis.span_apply] at H
    funext a
    simpa [b,Pi.basisFun_apply,LinearMap.toMatrix'_apply] using congrFun H.symm a

omit [Fintype B] [DecidableEq B] in
theorem complete_flag (e : A ≃ Row n) (F : Flag n A) :
    ∃ L : Matrix A A ℚ, IsUnit L ∧ ∀ r : Height n, LinearIndependent ℚ (F ∘ pre r) →
      ∀ i : Size r, L (e.symm (pre r i).castSucc) = F (pre r i) := by
  classical
  let s := univ.filter (fun r : Height n => LinearIndependent ℚ (F ∘ pre r))
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hk := (mem_filter.mp (s.max'_mem hs)).2
    let j : Size k ↪ A :=
      ⟨fun i => e.symm (pre k i).castSucc, fun i l h =>
        Fin.ext (congrArg (@Fin.val (n+2)) (e.symm.injective h))⟩
    obtain ⟨L,hL,h⟩ := extend_rows j hk
    refine ⟨L,hL,fun r hr i => ?_⟩
    have hl : r ≤ k := s.le_max' r (mem_filter.mpr ⟨mem_univ _,hr⟩)
    exact h (Fin.castLE (Nat.succ_le_succ hl) i)
  · exact ⟨1,isUnit_one,fun r hr => (hs ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩).elim⟩

omit [DecidableEq A] [DecidableEq B] in
theorem shift_minor (L : Matrix A A ℚ) (R : Matrix B B ℚ) (F : Flag n A)
    (r : Height n) (V : Size r → B → ℚ) :
    translate L R (minor F r V) = minor (fun i => F i ᵥ* L) r (fun i => R *ᵥ V i) := by
  funext X
  simp only [translate,minor,← mulVec_mulVec,dotProduct_mulVec,vecMul_vecMul]

omit [DecidableEq B] in
theorem shift_major (L : Matrix A A ℚ) (R : Matrix B B ℚ) (e : A ≃ Row n)
    (V : Matrix B (Row n) ℚ) :
    translate L R (major e V) = L.det • major e (R * V) := by
  funext X
  simp only [translate,major,Pi.smul_apply,smul_eq_mul,Matrix.mul_assoc]
  rw [← submatrix_mul_equiv L _ e.symm e.symm id,det_mul,det_submatrix_equiv_self]

omit [DecidableEq B] in
theorem shift_seed (L : Matrix A A ℚ) (R : Matrix B B ℚ) (h : Seed e B F v p) :
    ∃ q c, Seed e B (fun i => F i ᵥ* L) v q ∧ translate L R p = (c : ℚ) • q := by
  induction h with
  | one => exact ⟨1,1,.one,by rw [one_smul]; rfl⟩
  | minor r V => exact ⟨_,1,.minor _ _,by rw [one_smul,shift_minor]⟩
  | major V => exact ⟨_,_,.major _,shift_major L R e V⟩
  | @mul _ _ p q _ _ ih jh =>
    obtain ⟨p',c,hp,ep⟩ := ih
    obtain ⟨q',d,hq,eq⟩ := jh
    refine ⟨_,c*d,.mul hp hq,?_⟩
    change translate L R p * translate L R q = _
    rw [ep,eq]
    ext; simp [mul_mul_mul_comm]

theorem stable_columns (e : A ≃ Row n) (B : Type) [Fintype B] [DecidableEq B] (v : ShapeIndex n) :
    Invariant (Columns e B v) := by
  intro L R _ _ f hf
  induction hf using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => exact Submodule.add_mem _ ih jh
  | smul a _ _ ih => exact Submodule.smul_mem _ a ih
  | mem f hf =>
    obtain ⟨F,hf⟩ := hf
    obtain ⟨q,c,hq,eq⟩ := shift_seed L R hf
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hq⟩)

theorem standardize (e : A ≃ Row n) (F : Flag n A) :
    ∃ L : Matrix A A ℚ, IsUnit L ∧ ∀ {v} {p : Multi.Fun A B}, Seed e B F v p → p ≠ 0 →
      ∃ q c, Seed e B (standardFlag e) v q ∧ p = (c : ℚ) • translate L 1 q := by
  obtain ⟨L,hL,h⟩ := complete_flag e F
  refine ⟨L,hL,?_⟩
  intro v p hp
  induction hp with
  | one => exact fun _ => ⟨1,1,.one,by rw [one_smul]; rfl⟩
  | minor r V =>
    intro hn
    refine ⟨_,1,.minor r V,?_⟩
    rw [one_smul,shift_minor]
    simp only [standardFlag,single_vecMul,one_smul,one_mulVec]
    funext X
    simp only [minor,row_def,h r (independent_minor hn)]
  | major V =>
    intro _
    refine ⟨_,L.det⁻¹,.major V,?_⟩
    have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det L).mp hL)
    rw [shift_major,Matrix.one_mul,inv_smul_smul₀ hd]
  | @mul _ _ p q _ _ ih jh =>
    intro hn
    obtain ⟨p',c,hp,ep⟩ := ih (left_ne_zero_of_mul hn)
    obtain ⟨q',d,hq,eq⟩ := jh (right_ne_zero_of_mul hn)
    refine ⟨_,c*d,.mul hp hq,?_⟩
    rw [ep,eq]
    funext X
    simp [translate,mul_mul_mul_comm]

end OsculatingCongruences.Schur
