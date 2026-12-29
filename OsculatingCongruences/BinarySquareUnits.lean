module
public import OsculatingCongruences.BinaryAlgebra
public import OsculatingCongruences.RepresentationDescent

/-! Matrix units in the square binary representation acting on rectangular matrices. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Witness Finset Polynomial Two

variable {N T : ℕ} {B : Type} [Fintype B] [DecidableEq B]
  {Y : Mat (Fin N) (Fin 2) B}

theorem mem_span_powers {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Y : Mat (Fin N) A B} (h : Fixed Orbit Y) :
    Y ∈ Submodule.span ℚ (Set.range (fun X : Matrix A B ℚ => power (Fin N) X)) := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := Submodule.span ℚ (Set.range (fun X : Matrix A B ℚ => power (Fin N) X))),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  exact Arithmetic.on_invariants φ (fun X => (Submodule.mem_dualAnnihilator φ).mp hφ _
    (Submodule.subset_span (Set.mem_range_self X))) _ h

variable (e : Data N)

theorem assemble_surj {Q : Square N} (hf : Fixed Orbit Q) :
    ∃ F : Blocks N, assemble e.unit F = Q := by
  have h : Q ∈ LinearMap.range (assembly e) := by
    refine (Submodule.span_le.mpr ?_) (mem_span_powers hf)
    rintro _ ⟨M,rfl⟩
    exact ⟨block M,(e.powers M).symm⟩
  exact h

/-- The tuple supported in one summand, with one nonzero matrix entry. -/
def unitAt (p : Shape N) (a b : Index N p) : Blocks N :=
  Pi.single p (Matrix.single a b 1)

theorem unitAt_apply (p : Shape N) (a b : Index N p) :
    assemble e.unit (unitAt p a b) = e.unit p a b := by
  rw [assemble,sum_eq_single_of_mem p (mem_univ _) (fun q _ hq => ?_)]
  · simp [unitAt,Matrix.single_apply,ite_smul,ite_and]
  · simp [unitAt,hq]

theorem unit_product (p : Shape N) (a b c : Index N p) :
    e.unit p a b * e.unit p b c = e.unit p a c := by
  rw [← unitAt_apply,← unitAt_apply,← unitAt_apply,e.multiplicative]
  congr 1
  funext q
  by_cases h : q = p
  · subst q
    simp [unitAt,Matrix.single_mul_single_same]
  simp [unitAt,h]

/-- Scale the second row, including specialization at zero. -/
def torus (t : ℚ) : Base := of fun i j => if i = j then (if i = 0 then 1 else t) else 0

theorem torus_det (t : ℚ) : (torus t).det = t := by simp [torus,det_fin_two]

theorem torus_weight (p : Shape N) (t : ℚ) :
    block (torus t) p = diagonal fun a => t^(p.val+a.val) := by
  ext a b
  simp only [block,torus_det]
  simp [torus,mul_pow]
  rw [← C_pow,coeff_C_mul_X_pow]
  by_cases h : a = b
  · subst a; simp [pow_add]
  simp [h,Fin.val_inj]

theorem unit_weight (p : Shape N) (a b : Index N p) (t : ℚ) :
    power (Fin N) (torus t) * e.unit p a b = t^(p.val+a.val) • e.unit p a b := by
  rw [← unitAt_apply,e.powers,e.multiplicative,assemble_scale]
  congr 1
  funext q
  by_cases h : q = p
  · subst q
    simp only [unitAt,Pi.single_eq_same,torus_weight]
    ext i j
    by_cases hi : a = i
    · subst i
      simp [diagonal_mul]
    simp [diagonal_mul,hi]
  simp [unitAt,h]

omit [DecidableEq B] in
/-- To use only the square rank formula, apply it to the Gram matrix.
No symmetry of the block projectors is assumed. -/
theorem unit_high (hf : Fixed Orbit Y) (hr : Y.rank ≤ T)
    (p : Shape N) (hp : T < mult N p.val) (a : Index N p) : e.unit p a a * Y = 0 := by
  obtain ⟨F,hF⟩ := assemble_surj e (Descent.fixed_mul hf (Descent.fixed_transpose hf))
  have hs : (assemble e.unit F).rank ≤ T := by
    rw [hF]
    exact (rank_mul_le_left _ _).trans hr
  rw [e.rankSum] at hs
  have hz : (F p).rank = 0 := by
    by_contra! h
    have hh : mult N p.val ≤ (F p).rank * mult N p.val :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    exact hp.not_ge (hh.trans ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)).trans hs))
  have h0 : F p = 0 := by
    have he : LinearMap.range (F p).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
    ext i j
    have hi := LinearMap.congr_fun (LinearMap.range_eq_bot.mp he) (Pi.single j 1)
    simpa using congrFun hi i
  have hm : e.unit p a a * (Y * Yᵀ) = 0 := by
    rw [← hF,← unitAt_apply,e.multiplicative]
    have he : (fun q => unitAt p a a q * F q) = (0 : Blocks N) := by
      funext q
      by_cases h : q = p
      · subst q; simp [h0]
      simp [unitAt,h]
    rw [he]
    exact map_zero (assembly e)
  apply Descent.trace_sq
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Y,hm,Matrix.zero_mul,trace_zero]

end OsculatingCongruences.Binary
