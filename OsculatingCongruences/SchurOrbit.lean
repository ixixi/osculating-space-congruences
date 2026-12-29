module
public import OsculatingCongruences.ClassicalUnits
public import OsculatingCongruences.RepresentationTrace

/-! Rational translates of a matrix coefficient. No base change of the
space of polynomials is needed. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet.Multi Witness Representation
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {N : ℕ}

open MvPolynomial Arithmetic in
theorem span_invertible {M : Mat (Fin N) A A} (h : Fixed Orbit M) :
    M ∈ Submodule.span ℚ {Y | ∃ X : Matrix A A ℚ, IsUnit X ∧ Y = power (Fin N) X} := by
  classical
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := Submodule.span ℚ {Y | ∃ X : Matrix A A ℚ, IsUnit X ∧ Y = power (Fin N) X}),
      Submodule.mem_dualCoannihilator]
  intro φ hφ
  let G := generic A A
  let P := applyPoly φ (power (Fin N) G)
  have he (x : A × A → ℚ) : eval x P = φ (power (Fin N) (G.map (eval x))) := by
    have hm : power (Fin N) (G.map (eval x)) = (power (Fin N) G).map (eval x) := by
      ext a b; simp [power]
    rw [hm]
    exact Lift.apply_matrix (Z := fun _ : Unit => power (Fin N) G) φ () x
  have h0 : G.det * P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, RingHom.map_det,he,map_zero]
    change (G.map (eval x)).det * _ = 0
    by_cases hx : (G.map (eval x)).det = 0
    · rw [hx,zero_mul]
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
    exact mul_eq_zero_of_right _ ((Submodule.mem_dualAnnihilator φ).mp hφ _
      (Submodule.subset_span ⟨_,hu,rfl⟩))
  have hg (X : Matrix A A ℚ) : G.map (eval (fun z => X z.1 z.2)) = X := by
    ext i j; simp [G,Arithmetic.generic]
  have hn : G.det ≠ 0 := by
    intro hz
    have := congrArg (eval (fun z : A × A => (1 : Matrix A A ℚ) z.1 z.2)) hz
    rw [RingHom.map_det,map_zero] at this
    change (G.map (eval (fun z => (1 : Matrix A A ℚ) z.1 z.2))).det = 0 at this
    rw [hg 1,det_one] at this
    exact one_ne_zero this
  have hp := (mul_eq_zero.mp h0).resolve_left hn
  apply on_invariants φ _ M h
  intro X
  simpa only [hp,map_zero,hg] using (he (fun z => X z.1 z.2)).symm

def translate (L : Matrix A A ℚ) (R : Matrix B B ℚ) (f : Jet.Multi.Fun A B) :
    Jet.Multi.Fun A B := fun X => f (L * X * R)

def Invariant (W : Submodule ℚ (Jet.Multi.Fun A B)) :=
  ∀ L R, IsUnit L → IsUnit R → ∀ f ∈ W, translate L R f ∈ W

variable {W : Submodule ℚ (Jet.Multi.Fun A B)}
  {f : Jet.Multi.Fun A B} {Λ : Type} (s : System N Λ) (p : Λ)

def Realized (N : ℕ) (f : Jet.Multi.Fun A B) :=
  ∃ φ : Mat (Fin N) A B →ₗ[ℚ] ℚ, ∀ X, φ (power (Fin N) X) = f X

theorem Invariant.sandwich (hw : Invariant W) (hf : f ∈ W)
    (φ : Mat (Fin N) A B →ₗ[ℚ] ℚ) (he : ∀ X, φ (power (Fin N) X) = f X)
    {Y : Mat (Fin N) A A} {Z : Mat (Fin N) B B} (hy : Fixed Orbit Y) (hz : Fixed Orbit Z) :
    (fun X => φ (Y * power (Fin N) X * Z)) ∈ W := by
  have hl := span_invertible hy
  have hr := span_invertible hz
  clear hy hz
  induction hl using Submodule.span_induction with
  | zero => simp only [Matrix.zero_mul,map_zero]; exact W.zero_mem
  | add _ _ _ _ ih jh =>
    simpa only [Matrix.add_mul,map_add,← Pi.add_def] using W.add_mem ih jh
  | smul a _ _ ih =>
    simpa only [Matrix.smul_mul,map_smul,← Pi.smul_def] using W.smul_mem a ih
  | mem _ hL =>
    obtain ⟨L,hL,rfl⟩ := hL
    induction hr using Submodule.span_induction with
    | zero => simp only [Matrix.mul_zero,map_zero]; exact W.zero_mem
    | add _ _ _ _ ih jh =>
      simpa only [Matrix.mul_add,map_add,← Pi.add_def] using W.add_mem ih jh
    | smul a _ _ ih =>
      simpa only [Matrix.mul_smul,map_smul,← Pi.smul_def] using W.smul_mem a ih
    | mem _ hR =>
      obtain ⟨R,hR,rfl⟩ := hR
      simp only [← power_mul,he]
      exact hw _ _ hL hR _ hf

theorem System.stable_entries : Invariant (entries (s.simple p) A B) := by
  intro L R _ _ f hf
  induction hf using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => exact Submodule.add_mem _ ih jh
  | smul a _ _ ih => exact Submodule.smul_mem _ a ih
  | mem f hf =>
    obtain ⟨P,E,i,rfl⟩ := hf
    refine Submodule.subset_span ⟨⟨_,s.pull p P _ (power_fixed (Fin N) L)⟩,
      ⟨_,s.push p E _ (power_fixed (Fin N) R)⟩,i,?_⟩
    funext X
    simp [translate,entry,power_mul,Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem System.supported {f : Jet.Multi.Fun A B} (hf : f ∈ entries (s.simple p) A B) :
    ∃ φ : Mat (Fin N) A B →ₗ[ℚ] ℚ, (∀ X, φ (power (Fin N) X) = f X) ∧
      ∀ q, p ≠ q → ∀ (i : Fin (s.mult q A)) (j : Fin (s.mult q B)), φ (s.unit q i j) = 0 := by
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨φ,hφ,kφ⟩ := ih
    obtain ⟨ψ,hψ,kψ⟩ := jh
    exact ⟨φ+ψ,by simp [hφ,hψ],fun q h i j => by simp [kφ _ h,kψ _ h]⟩
  | smul a _ _ ih =>
    obtain ⟨φ,hφ,kφ⟩ := ih
    exact ⟨a • φ,by simp [hφ],fun q h i j => by simp [kφ _ h]⟩
  | mem f hf =>
    obtain ⟨P,E,k,rfl⟩ := hf
    refine ⟨entry P E k,fun X => rfl,fun q h i j => ?_⟩
    have hx := s.orthogonal p q h (P.val * (s.inc q i).val) (s.intertwines p P (s.inc q i))
    simp [entry,System.unit,← Matrix.mul_assoc,hx]

variable [Fintype Λ]

theorem System.entries_le (ha : s.Complete A) (hw : Invariant W)
    (hf : f ∈ W) (hne : f ≠ 0) (hs : f ∈ entries (s.simple p) A B) :
    entries (s.simple p) A B ≤ W := by
  obtain ⟨φ,hφ,kk⟩ := s.supported p hs
  have hh : ∃ (a : Fin (s.mult p A)) (b : Fin (s.mult p B)), φ (s.unit p a b) ≠ 0 := by
    by_contra! hz
    apply hne
    funext X
    rw [← hφ,s.expand_power ha]
    simp only [map_sum,map_smul,Pi.zero_apply]
    refine sum_eq_zero (fun q _ => ?_)
    by_cases he : p = q
    · subst q; simp [hz]
    simp [kk _ he]
  obtain ⟨a,b,he⟩ := hh
  apply Submodule.span_le.mpr
  rintro g ⟨P,E,i,rfl⟩
  have h := hw.sandwich hf φ hφ (unit_fixed (s.inc p a) P) (unit_fixed E (s.proj p b))
  apply (W.smul_mem_iff he).mp
  convert h using 1
  funext X
  obtain ⟨c,hc⟩ := acts P E _ (power_fixed (Fin N) X)
  simp only [Pi.smul_apply,entry,LinearMap.coe_mk,AddHom.coe_mk,hc,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one]
  rw [Matrix.mul_assoc (s.inc p a).val, Matrix.mul_assoc (s.inc p a).val,
    ← Matrix.mul_assoc _ E.val,hc]
  simp [System.unit,smul_eq_mul,mul_comm]

end OsculatingCongruences.Schur
