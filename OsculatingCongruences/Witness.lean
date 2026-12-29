module

public import OsculatingCongruences.General
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff

/-! Word matrices, directional jets and full-row-rank transport. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Witness
open Matrix Polynomial Finset

variable {I A B D R : Type} {T k l : ℕ}

/-- Simultaneous permutations of word positions. -/
def Orbit (x : I → A) (y : I → B) (x' : I → A) (y' : I → B) : Prop :=
  ∃ σ : Equiv.Perm I, x' = x ∘ σ ∧ y' = y ∘ σ

def power (I : Type) [Fintype I] [CommSemiring R] (M : Matrix A B R) :
    Matrix (I → A) (I → B) R := Matrix.of fun x y => ∏ i, M (x i) (y i)

theorem power_fixed (I : Type) [Fintype I] [CommSemiring R] (M : Matrix A B R) :
    Fixed Orbit (power I M) := by
  rintro x y _ _ ⟨σ,rfl,rfl⟩
  exact (Equiv.prod_comp σ (fun i => M (x i) (y i))).symm

theorem power_mul (I : Type) [Fintype I] [DecidableEq I] [Fintype B] [CommSemiring R]
    (M : Matrix A B R) (P : Matrix B D R) :
    power I (M * P) = power I M * power I P := by
  ext x y
  simp only [power, of_apply, mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i j => M (x i) j * P j (y i))

theorem power_one (I A : Type) [Fintype I] [DecidableEq I] [DecidableEq A] :
    power I (1 : Matrix A A ℚ) = 1 := by
  ext x y
  by_cases he : x = y
  · subst y
    simp [power]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  simp only [power, Matrix.of_apply, Matrix.one_apply_ne he]
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

theorem fixed_mul [Fintype I] [DecidableEq I] [Fintype B]
    {M : Matrix (I → A) (I → B) ℚ} {P : Matrix (I → B) (I → D) ℚ}
    (hm : Fixed Orbit M) (hp : Fixed Orbit P) : Fixed Orbit (M * P) := by
  rintro x y _ _ ⟨σ,rfl,rfl⟩
  rw [mul_apply, mul_apply, ← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl B))
    (fun z => M (x ∘ σ) z * P z (y ∘ σ))]
  refine sum_congr rfl fun z _ => ?_
  exact congrArg₂ (· * ·) (hm _ _ _ _ ⟨σ,rfl,rfl⟩) (hp _ _ _ _ ⟨σ,rfl,rfl⟩)

/-- Coefficient of z^l on an arbitrary line through M. -/
def pencil (M E : Matrix A B ℚ) : Matrix A B ℚ[X] :=
  of fun a b => C (M a b) + C (E a b) * X

def layer (I : Type) [Fintype I] (M E : Matrix A B ℚ) (l : ℕ) :
    Matrix (I → A) (I → B) ℚ :=
  (power I (pencil M E)).map fun p => p.coeff l

/-- The rational span of line coefficients through the prescribed order. -/
def jet (I : Type) [Fintype I] (M : Matrix A B ℚ) (k : ℕ) :
    Submodule ℚ (Matrix (I → A) (I → B) ℚ) :=
  Submodule.span ℚ {V | ∃ l ≤ k, ∃ E, V = layer I M E l}

theorem layer_mem (I : Type) [Fintype I] (M E : Matrix A B ℚ) (h : l ≤ k) :
    layer I M E l ∈ jet I M k :=
  Submodule.subset_span ⟨l,h,E,rfl⟩

theorem power_mem (I : Type) [Fintype I] (M : Matrix A B ℚ) (k : ℕ) :
    power I M ∈ jet I M k := by
  have h : layer I M 0 0 = power I M := by
    ext x y
    simp [layer, power, pencil, coeff_zero_eq_eval_zero, eval_prod]
  rw [← h]
  exact layer_mem _ _ _ (Nat.zero_le k)

theorem jet_fixed (I : Type) [Fintype I] (M : Matrix A B ℚ) (k : ℕ) :
    jet I M k ≤ fixedSpace Orbit := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,E,rfl⟩ x y x' y' h
  exact congrArg (fun p : ℚ[X] => p.coeff l) (power_fixed I (pencil M E) x y x' y' h)

theorem jet_mono (I : Type) [Fintype I] (M : Matrix A B ℚ) (h : l ≤ k) :
    jet I M l ≤ jet I M k := by
  apply Submodule.span_mono
  rintro _ ⟨r,hr,E,rfl⟩
  exact ⟨r,hr.trans h,E,rfl⟩

variable [Fintype B]

theorem pencil_mul (M E : Matrix A B ℚ) (P : Matrix B D ℚ) :
    pencil (M*P) (E*P) = pencil M E * P.map C := by
  ext x y : 1
  simp only [pencil, of_apply, mul_apply, map_apply, map_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, map_mul]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem layer_mul (I : Type) [Fintype I] [DecidableEq I] (M E : Matrix A B ℚ)
    (P : Matrix B D ℚ) (l : ℕ) :
    layer I (M*P) (E*P) l = layer I M E l * power I P := by
  ext x y
  rw [layer, pencil_mul, power_mul]
  simp only [map_apply, mul_apply, layer, power, of_apply, ← map_prod, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_mul_C]

variable [Fintype I] [DecidableEq I]

theorem jet_mul {M : Matrix A B ℚ} (P : Matrix B D ℚ)
    {V : Matrix (I → A) (I → B) ℚ} (hv : V ∈ jet I M k) :
    V * power I P ∈ jet I (M*P) k := by
  induction hv using Submodule.span_induction with
  | mem V hv =>
    obtain ⟨l,hl,E,rfl⟩ := hv
    rw [← layer_mul]
    exact layer_mem _ _ _ hl
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

theorem low_mul [Fintype A] [Fintype D] (P : Matrix B D ℚ)
    {V : Matrix (I → A) (I → B) ℚ} (hv : V ∈ lowSpan Orbit T) :
    V * power I P ∈ lowSpan Orbit T := by
  induction hv using Submodule.span_induction with
  | mem V hv =>
    exact Submodule.subset_span
      ⟨fixed_mul hv.1 (power_fixed _ _), (rank_mul_le_left _ _).trans hv.2⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

variable [Fintype A] [DecidableEq A]

theorem power_full (I : Type) [Fintype I] [DecidableEq I] {M : Matrix A B ℚ}
    (hm : M.rank = Fintype.card A) :
    (power I M).rank = Fintype.card (I → A) := by
  obtain ⟨P,hp⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  apply mulVec_surjective_iff_rank_eq_card.mp
  apply mulVec_surjective_iff_exists_right_inverse.mpr
  exact ⟨power I P, by rw [← power_mul, hp, power_one]⟩

theorem rank_mul_power {M : Matrix A B ℚ}
    (hm : M.rank = Fintype.card A) (V : Matrix (I → D) (I → A) ℚ) :
    (V * power I M).rank = V.rank := by
  obtain ⟨P,hp⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  refine (rank_mul_le_left _ _).antisymm ?_
  have h := rank_mul_le_left (V * power I M) (power I P)
  rwa [Matrix.mul_assoc, ← power_mul, hp, power_one, Matrix.mul_one] at h

theorem transport {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A)
    (h : ∃ V ∈ jet I (1 : Matrix A A ℚ) l, V ∈ lowSpan Orbit T ∧ T < V.rank)
    (hk : l ≤ k) :
    ∃ V ∈ jet I M k, V ∈ lowSpan Orbit T ∧ T < V.rank := by
  obtain ⟨V,hv,hl,hr⟩ := h
  have hw := jet_mul M hv
  rw [Matrix.one_mul] at hw
  exact ⟨V * power I M, jet_mono _ _ hk hw, low_mul M hl, by rw [rank_mul_power hm]; exact hr⟩

theorem unbounded {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A)
    (ho : power I M ∉ lowSpan Orbit T)
    (hl : LocalSpan (Orbit (I := I) (A := A) (B := B)) T)
    (h : ∃ V ∈ jet I (1 : Matrix A A ℚ) l, V ∈ lowSpan Orbit T ∧ T < V.rank)
    (hk : l ≤ k) : ¬ BoundedRatio Orbit T (jet I M k) := by
  obtain ⟨V,hv,hL,hr⟩ := transport hm h hk
  intro hb
  exact hr.not_ge (intersection_of_bounded (jet_fixed _ _ _)
    ⟨_,power_mem _ _ _,power_full _ hm⟩ ⟨_,power_mem _ _ _,ho⟩ hl hb V hv hL)

end OsculatingCongruences.Witness
