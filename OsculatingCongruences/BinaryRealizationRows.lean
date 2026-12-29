module
public import OsculatingCongruences.BinaryRealizationCorners

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

variable {B : Type} [Fintype B]

abbrev Rect (N : ℕ) (B : Type) := Matrix (Binary N) (Fin N → B) ℚ

def rows (B : Type) (s : Spot N) : Submodule ℚ (Rect N B) where
  carrier := {Y | Fixed Orbit Y ∧ E s * Y = Y}
  zero_mem' := ⟨(fixedSpace Orbit).zero_mem,Matrix.mul_zero _⟩
  add_mem' := by
    intro Y Z hY hZ
    exact ⟨(fixedSpace Orbit).add_mem hY.1 hZ.1,by rw [Matrix.mul_add,hY.2,hZ.2]⟩
  smul_mem' := by
    intro r Y hY
    exact ⟨(fixedSpace Orbit).smul_mem _ hY.1,by rw [Matrix.mul_smul,hY.2]⟩

def gram (B : Type) [Fintype B] (s : Spot N) : rows B s →ₗ[ℚ] Module.Dual ℚ (rows B s) where
  toFun Z :=
    { toFun Y := trace (Y.val * Z.valᵀ)
      map_add' := by intro X Y; simp [Matrix.add_mul]
      map_smul' := by intro r X; simp [Matrix.smul_mul] }
  map_add' := by intro Y Z; ext; simp [Matrix.mul_add]
  map_smul' := by intro r Y; ext; simp [Matrix.mul_smul]

theorem gram_surj (s : Spot N) : Function.Surjective (gram B s) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]) (f := gram B s)).mp
  intro X Y h
  have hz := map_sub (gram B s) X Y
  rw [h,sub_self] at hz
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact Descent.trace_sq (X-Y).val (LinearMap.congr_fun hz (X-Y))

abbrev Piece (B : Type) (s : Spot N) := Fin (Module.finrank ℚ (rows B s))

def basis (B : Type) [Fintype B] (s : Spot N) : Module.Basis (Piece B s) ℚ (rows B s) :=
  Module.finBasis ℚ _

theorem extract_row (s : Spot N) (a : Piece B s) :
    ∃ Z : rows B s, ∀ b : Piece B s, (basis B s b).val * Z.valᵀ * E s =
      if a = b then E s else 0 := by
  obtain ⟨Z,hZ⟩ := gram_surj s ((width s : ℚ) • (basis B s).coord a)
  refine ⟨Z,fun b => ?_⟩
  let Y := basis B s b
  have hY : E s * Y.val = Y.val := Y.property.2
  obtain ⟨q,hq⟩ := E_corner s (fixed_mul (show Fixed Orbit Y.val from Y.property.1)
    (Descent.fixed_transpose Z.property.1))
  rw [← Matrix.mul_assoc,hY] at hq
  have he := congrArg Matrix.trace hq
  rw [trace_mul_cycle,hY,trace_smul,E_trace,smul_eq_mul] at he
  change (gram B s Z) Y = q * (width s : ℚ) at he
  rw [hZ,LinearMap.smul_apply,Module.Basis.coord_apply,smul_eq_mul] at he
  have hp : (width s : ℚ) ≠ 0 := by exact_mod_cast (E_pos s).ne'
  have hu : q = (basis B s).repr Y a := by
    rw [mul_comm] at he
    exact mul_right_cancel₀ hp he.symm
  rw [hq,hu]
  by_cases hab : a = b
  · subst b
    simp [Y]
  simp [Y,hab]

def U (s : Spot N) := (E_factor s).choose
def V (s : Spot N) := (E_factor s).choose_spec.choose

theorem UV (s : Spot N) : U s * V s = E s := (E_factor s).choose_spec.choose_spec.1

theorem VU (s : Spot N) : V s * U s = 1 := (E_factor s).choose_spec.choose_spec.2

theorem VE (s : Spot N) : V s * E s = V s := by rw [← UV,← Matrix.mul_assoc,VU,Matrix.one_mul]

theorem EU (s : Spot N) : E s * U s = U s := by rw [← UV,Matrix.mul_assoc,VU,Matrix.mul_one]

abbrev Key (B : Type) (N : ℕ) := (s : Spot N) × Piece B s

def term (i : Key B N) : Rect N B := (basis B i.1 i.2).val

def coeff (i : Key B N) := (extract_row i.1 i.2).choose.valᵀ * U i.1

theorem term_fixed (i : Key B N) : Fixed Orbit (term i) := (basis B i.1 i.2).property.1

theorem E_term (i : Key B N) : E i.1 * term i = term i := (basis B i.1 i.2).property.2

theorem extract_term (i j : Key B N) :
    V i.1 * term j * coeff i = if i = j then 1 else 0 := by
  obtain ⟨s,a⟩ := i
  obtain ⟨t,b⟩ := j
  by_cases h : s = t
  · subst t
    change V s * (basis B s b).val * ((extract_row s a).choose.valᵀ * U s) = _
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (V s) _ (extract_row s a).choose.valᵀ,← EU s,
      ← Matrix.mul_assoc _ (E s) (U s),
      Matrix.mul_assoc (V s) _ (E s), (extract_row s a).choose_spec]
    by_cases ha : a = b
    · subst b
      simp [VE,VU]
    simp [ha]
  have he : V s * term (B := B) ⟨t,b⟩ = 0 := by
    rw [← VE s,← E_term,Matrix.mul_assoc,← Matrix.mul_assoc (E s),E_disjoint h,
      Matrix.zero_mul,Matrix.mul_zero]
  simp only [he,Matrix.zero_mul,ite_eq_right (show (⟨s,a⟩ : Key B N) ≠ ⟨t,b⟩ by
    intro e; exact h (congrArg Sigma.fst e))]

end OsculatingCongruences.Binary.Construction
