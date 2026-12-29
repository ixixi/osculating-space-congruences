module
public import OsculatingCongruences.TwoRealizationTests
public import OsculatingCongruences.MultiReduction

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Two.Pieri
open Matrix Finset Witness Jet Jet.Rect Jet.Chart

variable {N : ℕ}

open Multi
open scoped Classical
variable {B : Type} [Fintype B]

def inclusion (B : Type) [DecidableEq B] : Matrix (Col B) (Fin 2) ℚ :=
  of fun i j => if i = Sum.inl j then 1 else 0

theorem front_test (B : Type) [Fintype B] (m : ℕ) :
    Test (Equiv.refl (Row 0)) m [] [] (front (B := B) ^ m) := by
  classical
  have h : front (B := B) = major (Equiv.refl (Row 0)) (inclusion B) := by
    ext M
    rw [front,Binary.major_eq]
    congr 1
    ext i j
    simp [inclusion,Matrix.mul_apply]
  exact ⟨inclusion B,fun _ _ => 0,1,1,.one,.one,by rw [one_mul,mul_one,h]⟩

theorem front_entries (m : ℕ) (f : Fin N → Fin 2 × Col B) :
    Test (Equiv.refl (Row 0)) m (List.replicate N (0 : Height 0)) []
      (fun M => front M ^ m * ∏ i, M (f i).1 (f i).2) := by
  induction N with
  | zero => simp; exact front_test B m
  | succ N ih =>
    have h := Multi.prepend (f 0).1 (f 0).2 (ih (f ∘ Fin.succ))
    rw [List.replicate_succ]
    convert h using 1
    ext M
    rw [Fin.prod_univ_succ]
    simp [mul_left_comm]

theorem front_span (m : ℕ) (f : Fin N → (Matrix2 B →ₗ[ℚ] ℚ)) :
    (fun M : Matrix2 B => front M ^ m * ∏ i, f i M) ∈ Submodule.span ℚ
      {p : Multi.Fun (Fin 2) (Col B) | Test (Equiv.refl (Row 0)) m
        (List.replicate N (0 : Height 0)) [] p} := by
  classical
  let c (i : Fin N) (b : Fin 2 × Col B) := f i (Matrix.single b.1 b.2 1)
  have h (i : Fin N) (M : Matrix2 B) : f i M = ∑ b : Fin 2 × Col B, c i b * M b.1 b.2 := by
    rw [Fintype.sum_prod_type,Critical.form_apply]
  have he : (fun M : Matrix2 B => front M ^ m * ∏ i, f i M) =
      ∑ b : Fin N → Fin 2 × Col B, (∏ i, c i (b i)) •
        (fun M : Matrix2 B => front M ^ m * ∏ i, M (b i).1 (b i).2) := by
    funext M
    simp only [h,Fintype.prod_sum,Finset.prod_mul_distrib,Finset.mul_sum,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (front_entries m b))

end OsculatingCongruences.Two.Pieri
