module
public import OsculatingCongruences.BinarySquareOrder

/-! Binary row tests from square coordinates alone. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Witness Finset Polynomial Two

variable {N T m r : ℕ} {B : Type} [Fintype B] [DecidableEq B]

variable (e : Data N)

/-- A polynomial represented by a linear form on word matrices. -/
def WordForm (n : ℕ) (p : Multi.Fun (Fin 2) B) :=
  ∃ φ : Mat (Fin n) (Fin 2) B →ₗ[ℚ] ℚ, ∀ X, φ (power (Fin n) X) = p X

omit [Fintype B] [DecidableEq B] in
theorem word_one : WordForm 0 (1 : Multi.Fun (Fin 2) B) := by
  exact ⟨entryLinearMap ℚ ℚ Fin.elim0 Fin.elim0,by simp [power]⟩

variable {p q : Multi.Fun (Fin 2) B}

omit [Fintype B] [DecidableEq B] in
theorem WordForm.sub (hp : WordForm N p) (hq : WordForm N q) : WordForm N (p-q) := by
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  exact ⟨φ-ψ,by simp [hφ,hψ]⟩

omit [DecidableEq B] in
theorem WordForm.row (hp : WordForm N p) (a : Fin 2) (x : B → ℚ) :
    WordForm (N+1) (rowForm a x * p) := by
  obtain ⟨φ,hφ⟩ := hp
  let head (b : B) : Mat (Fin (N+1)) (Fin 2) B →ₗ[ℚ] Mat (Fin N) (Fin 2) B :=
    { toFun := fun Y => Y.submatrix (fun i => Fin.cons a i) (fun j => Fin.cons b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (b : B) (M : Matrix (Fin 2) B ℚ) :
      head b (power (Fin (N+1)) M) = M a b • power (Fin N) M := by
    ext i j
    change power (Fin (N+1)) M (Fin.cons a i) (Fin.cons b j) = _
    simp [power,Fin.prod_univ_succ]
  refine ⟨∑ b, x b • φ.comp (head b),fun M => ?_⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,he,map_smul,
    smul_eq_mul,hφ,rowForm,mulVec,dotProduct,Pi.mul_apply,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] in
theorem WordForm.rows (hp : WordForm N p) (a : Fin 2) (x : B → ℚ) (j : ℕ) :
    WordForm (N+j) (rowForm a x ^ j * p) := by
  induction j with
  | zero => simpa
  | succ j ih => simpa only [pow_succ',mul_assoc,Nat.add_assoc] using ih.row a x

omit [DecidableEq B] in
theorem major_eq (M : Matrix (Fin 2) B ℚ) (V : Matrix B (Fin 2) ℚ) :
    major (Equiv.refl (Row 0)) V M = (M * V).det := rfl

omit [DecidableEq B] in
theorem WordForm.det (hp : WordForm N p) (V : Matrix B (Fin 2) ℚ) :
    WordForm (N+2) (major (Equiv.refl (Row 0)) V * p) := by
  let x := fun i => V i 0
  let y := fun i => V i 1
  convert ((hp.row 1 y).row 0 x).sub ((hp.row 1 x).row 0 y) using 1
  funext M
  simp only [major_eq,Matrix.det_fin_two,Pi.mul_apply,Pi.sub_apply,rowForm,mulVec,dotProduct,x,y,
    Matrix.mul_apply]
  ring

omit [DecidableEq B] in
theorem WordForm.dets (hp : WordForm N p) (V : Matrix B (Fin 2) ℚ) (m : ℕ) :
    WordForm (N+2*m) (major (Equiv.refl (Row 0)) V ^ m * p) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',mul_assoc,Nat.mul_succ,← Nat.add_assoc]
    exact ih.det V

omit [DecidableEq B] in
theorem row_torus (i : Fin 2) (v : B → ℚ) (M : Matrix (Fin 2) B ℚ) (t : ℚ) :
    rowForm i v (torus t * M) = (if i = 0 then 1 else t) * rowForm i v M := by
  rw [rowForm,rowForm,← mulVec_mulVec]
  fin_cases i <;> simp [torus,mulVec,dotProduct]

omit [DecidableEq B] in
theorem row_regular (U : Base) (i : Fin 2) (v : B → ℚ) (M : Matrix (Fin 2) B ℚ) :
    ∃ P : ℚ[X], ∀ t, rowForm i v (U * (torus t * M)) = P.eval t := by
  refine ⟨C (U i 0 * rowForm 0 v M) + C (U i 1 * rowForm 1 v M) * X,fun t => ?_⟩
  unfold rowForm
  rw [← mulVec_mulVec]
  change U i ⬝ᵥ ((torus t * M) *ᵥ v) = _
  rw [dotProduct,Fin.sum_univ_two]
  change U i 0 * rowForm 0 v (torus t * M) + U i 1 * rowForm 1 v (torus t * M) = _
  rw [row_torus,row_torus]
  simp [rowForm]
  ring

include e in
/-- Separation of the two end ranges using only binary square coordinates. -/
theorem square_high (hb : Band N T m r) (V : Matrix B (Row 0) ℚ) (x z : B → ℚ)
    (j : ℕ) (hj : j ≤ N-2*m) (hc : j < r+1-m ∨ N-2*m-j < r+1-m) :
    High (Fin N) T (major (Equiv.refl (Row 0)) V ^ m *
      (rowForm 0 x ^ (N-2*m-j) * rowForm 1 z ^ j)) := by
  have hm := hb.le
  have hr := hb.bound
  have hh := (((word_one (B := B)).rows 1 z j).rows 0 x (N-2*m-j)).dets V m
  rw [show 0+j+(N-2*m-j)+2*m = N by omega,mul_one] at hh
  obtain ⟨φ,hφ⟩ := hh
  refine ⟨φ,?_,hφ⟩
  have h : WeightTest m (m+j) φ := by
    constructor
    · intro U M
      obtain ⟨P,hP⟩ := row_regular U 0 x M
      obtain ⟨Q,hQ⟩ := row_regular U 1 z M
      refine ⟨C (U.det*(M*V).det)^m * (P^(N-2*m-j) * Q^j),fun t => ?_⟩
      simp only [hφ,Pi.mul_apply,Pi.pow_apply,major_eq,Matrix.mul_assoc,det_mul,torus_det,
        hP,hQ,eval_mul,eval_pow,eval_C,mul_pow]
      ring
    · intro M t
      simp only [hφ,Pi.mul_apply,Pi.pow_apply,major_eq,Matrix.mul_assoc,det_mul,torus_det,
        row_torus,mul_pow,pow_add]
      simp
      ring
  exact fun _ => h.high e hb (by omega)

end OsculatingCongruences.Binary
