module
public import OsculatingCongruences.BinarySquareUnits
public import OsculatingCongruences.BinaryBand

/-! Testing rectangular matrices by diagonal weights and divisibility. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Witness Finset Polynomial Two

variable {N T m r : ℕ} {B : Type} [Fintype B] [DecidableEq B]
  {Y : Mat (Fin N) (Fin 2) B}

variable (e : Data N)

/-- Polynomial divisibility by the indicated power of the parameter. -/
def PowerDivides (m : ℕ) (f : ℚ → ℚ) := ∃ P : ℚ[X], ∀ t, f t = t^m * P.eval t

theorem PowerDivides.lower {f : ℚ → ℚ} (hf : PowerDivides m f) {i : ℕ} (hi : i < m) {c : ℚ}
    (he : ∀ t : ℚ, f t = t^i * c) : c = 0 := by
  obtain ⟨P,hP⟩ := hf
  have hp : C c * X^i = X^m * P := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_pow,eval_X,eval_C,← hP,he,mul_comm]
  have h := congrArg (fun Q : ℚ[X] => Q.coeff i) hp
  simpa [coeff_C_mul_X_pow,coeff_X_pow_mul',hi.not_ge] using h

theorem PowerDivides.zero (m : ℕ) : PowerDivides m (fun _ => 0) := ⟨0,by simp⟩

theorem PowerDivides.add {f g : ℚ → ℚ} (hf : PowerDivides m f) (hg : PowerDivides m g) :
    PowerDivides m (fun t => f t + g t) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun t => by simp only [eval_add,mul_add,hP,hQ]⟩

theorem PowerDivides.smul {f : ℚ → ℚ} (hf : PowerDivides m f) (a : ℚ) :
    PowerDivides m (fun t => a • f t) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨C a * P,fun t => by simp only [eval_mul,eval_C,hP,smul_eq_mul,mul_left_comm]⟩

/-- Scaling the second row between two linear maps introduces a zero of
order at least `m` in the resulting polynomial. -/
def DivisorTest (m : ℕ) (φ : Mat (Fin N) (Fin 2) B →ₗ[ℚ] ℚ) : Prop :=
  ∀ (U : Base) (M : Matrix (Fin 2) B ℚ),
    PowerDivides m (fun t => φ (power (Fin N) (U * (torus t * M))))

/-- For a truncated interval we also keep track of the diagonal weight. -/
structure WeightTest (m w : ℕ) (φ : Mat (Fin N) (Fin 2) B →ₗ[ℚ] ℚ) : Prop where
  divisor : DivisorTest m φ
  weight : ∀ (M : Matrix (Fin 2) B ℚ) (t : ℚ),
    φ (power (Fin N) (torus t * M)) = t^w * φ (power (Fin N) M)

variable {w : ℕ} {φ : Mat (Fin N) (Fin 2) B →ₗ[ℚ] ℚ}

theorem DivisorTest.regular_fixed (h : DivisorTest m φ) (hY : Fixed Orbit Y)
    {Z : Square N} (hZ : Fixed Orbit Z) :
    PowerDivides m (fun t => φ (Z * (power (Fin N) (torus t) * Y))) := by
  have hz := mem_span_powers hZ
  clear hZ
  induction hz using Submodule.span_induction with
  | mem Z h' =>
    obtain ⟨U,rfl⟩ := h'
    have hy := mem_span_powers hY
    clear hY
    induction hy using Submodule.span_induction with
    | mem X h' =>
      obtain ⟨M,rfl⟩ := h'
      simp only [← power_mul]
      exact h U M
    | zero => simpa using PowerDivides.zero m
    | add Y W _ _ hy hw =>
      simp only [Matrix.mul_add,map_add]
      exact hy.add hw
    | smul a Y _ hy =>
      simp only [Matrix.mul_smul,map_smul]
      exact hy.smul a
  | zero => simpa using PowerDivides.zero m
  | add Y W _ _ hy hw =>
    simp only [Matrix.add_mul,map_add]
    exact hy.add hw
  | smul a Y _ hy =>
    simp only [Matrix.smul_mul,map_smul]
    exact hy.smul a

theorem WeightTest.weight_fixed (h : WeightTest m w φ) (hY : Fixed Orbit Y) (t : ℚ) :
    φ (power (Fin N) (torus t) * Y) = t^w * φ Y := by
  let ψ : Mat (Fin N) (Fin 2) B →ₗ[ℚ] ℚ :=
    { toFun := fun M => φ (power (Fin N) (torus t) * M) - t^w * φ M
      map_add' := fun _ _ => by simp [Matrix.mul_add,mul_add,add_sub_add_comm]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul,mul_sub,mul_left_comm] }
  exact sub_eq_zero.mp (Arithmetic.on_invariants ψ (fun M => by
    simpa only [ψ,LinearMap.coe_mk,AddHom.coe_mk,← power_mul] using
      sub_eq_zero.mpr (h.weight M t)) _ hY)

theorem DivisorTest.low_index (h : DivisorTest m φ) (hY : Fixed Orbit Y)
    (p : Shape N) (hp : p.val < m) (a : Index N p) : φ (e.unit p a a * Y) = 0 := by
  have hr := h.regular_fixed (Descent.fixed_mul (e.fixed p 0 a) hY) (e.fixed p a 0)
  apply hr.lower hp
  intro t
  rw [← Matrix.mul_assoc _ (e.unit p 0 a),unit_weight,Matrix.smul_mul,Matrix.mul_smul,
    map_smul,← Matrix.mul_assoc,unit_product]
  simp

theorem WeightTest.wrong_weight (h : WeightTest m w φ) (hY : Fixed Orbit Y)
    (p : Shape N) (a : Index N p) (ha : p.val+a.val ≠ w) : φ (e.unit p a a * Y) = 0 := by
  have he := h.weight_fixed (Descent.fixed_mul (e.fixed p a a) hY) 2
  rw [← Matrix.mul_assoc,unit_weight,Matrix.smul_mul,map_smul,smul_eq_mul] at he
  apply (mul_eq_mul_right_iff.mp he).resolve_left
  exact fun hh => ha ((pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective hh)

include e in
/-- After killing indices below `m`, only low blocks above that index need checking. -/
theorem DivisorTest.annihilates (h : DivisorTest m φ)
    (hl : ∀ Z : Mat (Fin N) (Fin 2) B, Fixed Orbit Z →
      ∀ p : Shape N, m ≤ p.val → mult N p.val ≤ T →
        ∀ a, φ (e.unit p a a * Z) = 0) (hY : Y ∈ lowSpan Orbit T) : φ Y = 0 := by
  induction hY using Submodule.span_induction with
  | mem Y hy =>
    have h1 : (1 : Square N) = ∑ p, ∑ a, e.unit p a a := by
      rw [unit_assemble e,assemble]
      simp [Matrix.one_apply,ite_smul]
    rw [← Matrix.one_mul Y,h1]
    simp only [Matrix.sum_mul,map_sum]
    refine sum_eq_zero fun p _ => sum_eq_zero fun a _ => ?_
    by_cases hp : p.val < m
    · exact h.low_index e hy.1 p hp a
    by_cases ht : T < mult N p.val
    · rw [unit_high e hy.1 hy.2 p ht,map_zero]
    exact hl Y hy.1 p (le_of_not_gt hp) (le_of_not_gt ht) a
  | zero => exact map_zero _
  | add Y Z _ _ hy hz => rw [map_add,hy,hz,add_zero]
  | smul a Y _ hy => rw [map_smul,hy,smul_zero]

include e in
/-- Only block indices between `m` and both `w` and `N-w` can contribute. -/
theorem WeightTest.high (h : WeightTest m w φ) (hb : Band N T m r) (hw : w ≤ r ∨ N-w ≤ r)
    (hY : Y ∈ lowSpan Orbit T) : φ Y = 0 := by
  refine h.divisor.annihilates e ?_ hY
  intro Z hz p hp ht a
  apply h.wrong_weight e hz p a
  intro ha
  have hj : 2*p.val ≤ N := by have := p.isLt; omega
  exact ht.not_gt ((hb.high p.val hj).mpr ⟨hp,by
    have : a.val < N-2*p.val+1 := a.isLt
    omega⟩)

end OsculatingCongruences.Binary
