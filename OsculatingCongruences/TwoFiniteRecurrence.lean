module

public import OsculatingCongruences.TwoFiniteBound

/-! The complete homogeneous functions from a factored finite recurrence. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {F : Type} [Field F] {N a : ℕ} {L J : F[X]} {φ : F[X] →ₗ[F] F}
  {l : List F}

/-- Complete homogeneous symmetric functions by adjoining a variable. -/
def complete (l : List F) (j : ℕ) : F :=
  match j, l with
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, y::ys => complete ys (n+1) + y * complete (y::ys) n
termination_by (j,l.length)

def annihilates (L J : F[X]) (φ : F[X] →ₗ[F] F) (l : List F) : Prop :=
  ∀ q, φ ((l.map fun y => J - C y * L).prod * q) = 0

def step (L J : F[X]) (φ : F[X] →ₗ[F] F) (y : F) : F[X] →ₗ[F] F :=
  φ.comp (LinearMap.mul F _ (J-C y * L))

theorem step_annihilates {y : F} (hh : annihilates L J φ (y::l)) :
    annihilates L J (step L J φ y) l := by
  intro q
  change φ ((J - C y * L) * ((l.map fun x => J - C x * L).prod * q)) = 0
  simpa [mul_assoc] using hh q

theorem step_moment (L J : F[X]) (φ : F[X] →ₗ[F] F) (y : F) {i : ℕ} (hi : i < N) :
    moment L J (step L J φ y) (N-1) i =
      moment L J φ N (i+1) - y * moment L J φ N i := by
  have he : (J-C y*L) * (L^(N-1-i) * J^i) =
      L^(N-(i+1))*J^(i+1) - C y * (L^(N-i)*J^i) := by
    rw [show N-(i+1) = N-1-i by omega,show N-i = N-1-i+1 by omega,pow_succ,pow_succ]
    ring
  change φ ((J-C y*L) * (L^(N-1-i) * J^i)) = _
  rw [he,map_sub,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
  rfl

theorem vanish_all (hh : annihilates L J φ l) (hn : ∀ y ∈ l, y ≠ 0)
    (ha : a + l.length ≤ N+1)
    (hz : ∀ i, a ≤ i → i < a+l.length → moment L J φ N i = 0) :
    ∀ i ≤ N, moment L J φ N i = 0 := by
  induction l generalizing N φ with
  | nil =>
    intro i _
    simpa [moment] using hh (L^(N-i) * J^i)
  | cons y l ih =>
    rw [List.length_cons] at ha hz
    have hy := hn y (List.mem_cons_self ..)
    have hh' (i) (hi : i ≤ N-1) : moment L J (step L J φ y) (N-1) i = 0 := by
      refine ih (step_annihilates hh) (fun x hx => hn x (List.mem_cons_of_mem _ hx))
        (by omega) (fun j hj hj' => ?_) i hi
      rw [step_moment _ _ _ _ (by omega),hz _ (by omega) (by omega),
        hz _ hj (by omega),mul_zero,sub_zero]
    have he (i) (hi : i ≤ N) : moment L J φ N i = y^i * moment L J φ N 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := hh' i (by omega)
        rw [step_moment _ _ _ _ (by omega)] at h
        rw [sub_eq_zero.mp h,ih (by omega),pow_succ',mul_assoc]
    have h0 : moment L J φ N 0 = 0 := by
      have h := hz a le_rfl (by omega)
      rw [he a (by omega),mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ hy)
    exact fun i hi => by rw [he i hi,h0,mul_zero]

theorem complete_moments (hh : annihilates L J φ l)
    (hl : l.length ≤ a) (ha : a ≤ N)
    (hz : ∀ i, a+1 ≤ i+l.length → i < a → moment L J φ N i = 0) :
    ∀ j, a+j ≤ N → moment L J φ N (a+j) = complete l j * moment L J φ N a := by
  induction l generalizing N φ a with
  | nil =>
    intro j _
    have h (i : ℕ) : moment L J φ N i = 0 := by
      simpa [moment] using hh (L^(N-i) * J^i)
    rw [h,h,mul_zero]
  | cons y l ih =>
    rw [List.length_cons] at hl hz
    have hh' := step_annihilates hh
    have hi := ih (N := N-1) (a := a-1) hh' (by omega) (by omega) (fun i hi hj => by
      rw [step_moment _ _ _ _ (by omega),hz _ (by omega) (by omega),
        hz _ (by omega) (by omega),mul_zero,sub_zero])
    intro j hj
    induction j with
    | zero => simp [complete]
    | succ j ih =>
      have e : moment L J (step L J φ y) (N-1) (a+j) =
          complete l (j+1) * moment L J φ N a := by
        by_cases h0 : l = []
        · subst l
          rw [complete,zero_mul]
          simpa [moment] using
            hh' (L^(N-1-(a+j)) * J^(a+j))
        have hp : 0 < l.length := List.length_pos_iff.mpr h0
        have h := hi (j+1) (by omega)
        rw [show a-1+(j+1)=a+j by omega,step_moment _ _ _ _ (by omega : a-1 < N),
          show a-1+1=a by omega,hz (a-1) (by omega) (by omega),mul_zero,sub_zero] at h
        exact h
      rw [step_moment _ _ _ _ (by omega)] at e
      rw [← add_assoc,sub_eq_iff_eq_add.mp e,ih (by omega),complete]
      ring

end OsculatingCongruences.TwoFinite
