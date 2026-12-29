module
public import OsculatingCongruences.BinaryPolar
public import OsculatingCongruences.RepresentationColumns

/-! The two row spaces at a full-rank rectangular centre. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset MvPolynomial

variable {B α : Type} [Fintype B] {K : ℕ}
  {Z : Matrix (Fin 2) B (Poly α)} {D : Poly α} {y : Functional α}

def rowForm (i : Fin 2) (v : B → ℚ) : Multi.Fun (Fin 2) B := fun M => (M *ᵥ v) i

def rows (Z : Matrix (Fin 2) B (Poly α)) (i : Fin 2) : Submodule ℚ (Poly α) where
  carrier := {p | ∃ v, ∀ x, eval x p = rowForm i v (Z.map (eval x))}
  zero_mem' := ⟨0,by simp [rowForm]⟩
  add_mem' := by
    rintro p q ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,fun x => by simp [hv,hw,rowForm,mulVec_add]⟩
  smul_mem' := by
    rintro c p ⟨v,hv⟩
    exact ⟨c • v,fun x => by simp [smul_eq_C_mul,hv,rowForm,mulVec_smul]⟩

theorem row_poly (Z : Matrix (Fin 2) B (Poly α)) (i : Fin 2) (v : B → ℚ) :
    ∃ p ∈ rows Z i, ∀ x, eval x p = rowForm i v (Z.map (eval x)) := by
  let p := (Z *ᵥ (fun j => C (v j))) i
  have h (x) : eval x p = rowForm i v (Z.map (eval x)) := by simp [p,rowForm,mulVec,dotProduct]
  exact ⟨p,⟨v,h⟩,h⟩

theorem row_one (h : (Z.map constantCoeff).rank = 2) (i : Fin 2) :
    ∃ u ∈ rows Z i, constantCoeff u = 1 := by
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_rank_eq_card.mpr (show (Z.map constantCoeff).rank =
    Fintype.card (Fin 2) by simpa using h) (fun _ => 1)
  obtain ⟨p,hp,he⟩ := row_poly Z i v
  exact ⟨p,hp,by simpa [rowForm,eval_zero,hv] using he 0⟩

theorem row_shared (i : Fin 2) (v : B → ℚ) :
    shared (fun _ : Fin 1 => Pi.single i 1) (0 : Height 0) (rowForm i v) := by
  refine ⟨fun _ => v,?_⟩
  funext M
  rw [minor,det_fin_one]
  simp [rowForm]

theorem row_repeat {i : Fin 2} {v : B → ℚ} (j : ℕ) :
    Factors (shared (fun _ : Fin 1 => Pi.single i 1)) (List.replicate j (0 : Height 0))
      (rowForm i v ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact .one
  | succ j ih =>
    rw [pow_succ',List.replicate_succ]
    exact .cons (row_shared _ _) ih

theorem row_free {i : Fin 2} {v : B → ℚ} (j : ℕ) :
    Factors independent (List.replicate j (0 : Height 0)) (rowForm i v ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact .one
  | succ j ih =>
    rw [pow_succ',List.replicate_succ]
    exact .cons ⟨_,row_shared _ _⟩ ih

theorem linear_lift {f : Multi.Fun (Fin 2) B} (hf : independent (0 : Height 0) f) :
    ∃ p ∈ rows Z 0 ⊔ rows Z 1, ∀ x, eval x p = f (Z.map (eval x)) := by
  obtain ⟨F,V,rfl⟩ := hf
  obtain ⟨p,hp,he⟩ := row_poly Z 0 (V 0)
  obtain ⟨q,hq,hf⟩ := row_poly Z 1 (V 0)
  refine ⟨F 0 0 • p + F 0 1 • q,Submodule.mem_sup.mpr
    ⟨_,(rows Z 0).smul_mem _ hp,_,(rows Z 1).smul_mem _ hq,rfl⟩,fun x => ?_⟩
  rw [minor,det_fin_one]
  simp only [map_add,smul_eq_C_mul,map_mul,eval_C,he,hf,of_apply,dotProduct,
    Fin.sum_univ_two]
  rfl

theorem product_zero (h : ∀ w ∈ rows Z 0 ⊔ rows Z 1, y (D * w^K) = 0)
    {f : Multi.Fun (Fin 2) B} (hf : Factors independent (List.replicate K (0 : Height 0)) f) :
    ∃ p, (∀ x, eval x p = f (Z.map (eval x))) ∧ y (D*p) = 0 := by
  induction K generalizing f D with
  | zero =>
    cases hf
    exact ⟨1,by simp,by simpa using h 0 (Submodule.zero_mem _)⟩
  | succ K ih =>
    rw [List.replicate_succ] at hf
    cases hf with
    | cons hf hg =>
      obtain ⟨p,hp,he⟩ := linear_lift (Z := Z) hf
      obtain ⟨q,hq,hz⟩ := ih (polar_mul h p hp) hg
      exact ⟨p*q,by simp [he,hq],by rw [← mul_assoc]; exact hz⟩

end OsculatingCongruences.Binary
