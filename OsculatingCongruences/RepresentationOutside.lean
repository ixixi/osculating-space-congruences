module
public import OsculatingCongruences.UniformSeparation

/-! A nonzero high test at an arbitrary full-row-rank centre. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Representation
open Jet Jet.Multi Jet.Rect Jet.Rate Witness Matrix

variable {n N T c : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {e : A ≃ Row n} {M : Matrix A B ℚ}

theorem outside {free mid : List (Height n)} (h : Support (Fin N) T e c free mid B)
    (hm : M.rank = Fintype.card A) : power (Fin N) M ∉ lowSpan Orbit T := by
  obtain ⟨P,hp⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  let V := P.submatrix id e.symm
  have he (i j : Row n) : (M * V) (e.symm i) j = if i = j then 1 else 0 := by
    change (M * P) (e.symm i) (e.symm j) = _
    simp [hp,one_apply]
  have hmaj : major e V M = 1 := by
    have hv : (M * V).submatrix e.symm id = 1 := by ext i j; exact he i j
    simp [major,hv]
  let f (i : Height n) : Row n := i.castSucc
  let F : Flag n A := fun i => Pi.single (e.symm (f i)) 1
  have minor_one (r : Height n) : ∃ p : Multi.Fun A B, shared F r p ∧ p M = 1 := by
    let W (j : Size r) := V.col (f (pre r j))
    refine ⟨Multi.minor F r W, ⟨W,rfl⟩, ?_⟩
    suffices Matrix.of (fun i j => F (pre r i) ⬝ᵥ (M *ᵥ W j)) = (1 : Matrix (Size r) (Size r) ℚ)
      from by rw [Multi.minor,this,det_one]
    ext i j
    simp only [Matrix.of_apply,F,single_dotProduct,one_mul,W]
    change (M * V) (e.symm (f (pre r i))) (f (pre r j)) = _
    rw [he]
    simp [f,pre,one_apply]
  have terms (Q : Height n → Multi.Fun A B → Prop)
      (hQ : ∀ r p, shared F r p → Q r p) (l : List (Height n)) :
      ∃ p, Factors Q l p ∧ p M = 1 := by
    induction l with
    | nil => exact ⟨1,.one,rfl⟩
    | cons r l ih =>
      obtain ⟨p,hp,hp'⟩ := minor_one r
      obtain ⟨q,hq,hq'⟩ := ih
      exact ⟨_,.cons (hQ r p hp) hq, by simp [hp',hq']⟩
  obtain ⟨p,hp,hp'⟩ := terms _ (fun _ _ h => h) mid
  obtain ⟨q,hq,hq'⟩ := terms independent (fun _ _ h => ⟨F,h⟩) free
  obtain ⟨φ,hφ,hφ'⟩ := h _ ⟨V,F,p,q,hp,hq,rfl⟩
  intro hb
  simpa [hφ',hmaj,hp',hq'] using hφ _ hb

theorem high_outside {t : ℝ} {e : A ≃ Row (n+1)} (m : Model e B N)
    (he : m.HookSizes) {u : Pieri.Weight n} (hv : FullSize N u)
    (ht : (N:ℝ)*t < score N u) (hm : M.rank = Fintype.card A) :
    power (Fin N) M ∉ lowSpan Orbit (cutoffT t N) := by
  obtain ⟨_,_,_,h⟩ := Uniform.all_shared m he hv ht
  exact outside h hm

end OsculatingCongruences.Representation
