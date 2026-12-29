module

public import OsculatingCongruences.CriticalRank
public import OsculatingCongruences.BinaryData


/-! One binary Hermite relation modulo the determinant factor. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary
variable {ι : Type} [Fintype ι] {s : ι → ℕ} {z : ι → ℚ} {m K N : ℕ}

structure Relation (s : ι → ℕ) (z : ι → ℚ) (K : ℕ) (g : ℚ[X]) where
  action : ℚ[X] →ₗ[ℚ] ℚ
  weights : ∃ w : Slot s → ℚ, ∀ p, action p = ∑ t, w t * data z s p t
  vanishes : ∀ p : ℚ[X], p.natDegree ≤ K → action (g*p) = 0
  nonzero : ∃ p : ℚ[X], p.natDegree ≤ K+1 ∧ action p ≠ 0

theorem relation_exists (hz : Function.Injective z) (hs : ∑ i, s i = K+2) (g : ℚ[X]) :
    Nonempty (Relation s z K g) := by
  classical
  let U := degreeLT ℚ (K+1)
  have hU : Module.Finite ℚ U := Module.Finite.equiv (degreeLTEquiv ℚ _).symm
  let P := (data z s).comp ((LinearMap.mul ℚ _ g).comp U.subtype)
  have hl : Module.finrank ℚ (LinearMap.range P) < Module.finrank ℚ (Slot s → ℚ) := by
    apply lt_of_le_of_lt (LinearMap.finrank_range_le P)
    unfold U
    rw [(degreeLTEquiv ℚ _).finrank_eq,Module.finrank_pi,Module.finrank_pi]
    simp [Slot,Fintype.card_sigma,hs]
  obtain ⟨y,hy⟩ : ∃ y, y ∉ LinearMap.range P := by
    by_contra! h
    have ht : LinearMap.range P = ⊤ := top_unique (fun y _ => h y)
    rw [ht,finrank_top] at hl
    exact lt_irrefl _ hl
  obtain ⟨f,hf,hp⟩ := Submodule.exists_le_ker_of_notMem hy
  refine ⟨f.comp (data z s),⟨fun i => f (Pi.single i 1),fun p => dual_coordinates f _⟩,
    fun p hh => ?_,?_⟩
  · have h : p ∈ U := mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hh))
    exact hp (show data z s (g*p) ∈ LinearMap.range P from ⟨⟨p,h⟩,rfl⟩)
  let p := (hermite s hz).symm y
  have hh : data z s p.val = y := (hermite s hz).apply_symm_apply _
  refine ⟨p.val,?_,by rw [LinearMap.comp_apply,hh];exact hf⟩
  have hd := mem_degreeLT.mp p.property
  have hn : p.val ≠ 0 := by
    intro h0
    apply hf
    rw [← hh,h0,map_zero,map_zero]
  rw [degree_eq_natDegree hn] at hd
  have hp' : p.val.natDegree < ∑ i, s i := by exact_mod_cast hd
  omega

theorem layer_sum {R : Base} {φ : ℚ[X] →ₗ[ℚ] ℚ} (h : ∃ w : Slot s → ℚ,
    ∀ p, φ p = ∑ t, w t * data z s p t)
    (N : ℕ) :
    applyTo (power (Fin N) (pencil 1 R)) φ ∈
      Multi.space (Fin N) (fun i => 1+z i • R) s := by
  obtain ⟨w,hw⟩ := h
  rw [applyTo_weights 1 R _ _ hw]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem t.1 (layer_mem _ _ _ (Nat.le_sub_one_of_lt t.2.isLt)))

theorem act_product (φ : ℚ[X] →ₗ[ℚ] ℚ) (R : Base)
    (f : Fin N → Form (Fin 2) (Fin 2)) :
    productForm f (applyTo (power (Fin N) (pencil 1 R)) φ) =
      φ (∏ i, formPoly (f i) (pencil 1 R)) := by
  let F := productForm f
  let W := power (Fin N) (pencil 1 R)
  have he : formPoly F W = ∏ i, formPoly (f i) (pencil 1 R) := by
    apply Polynomial.funext
    intro x
    rw [formPoly_eval,eval_pencil,productForm_power,eval_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [formPoly_eval]
    congr 1
    ext
    simp [pencil]; ring
  rw [← he,form_apply]
  simp only [formPoly,map_sum,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,applyTo_apply]
  rfl

theorem relation_matrix_ne {R : Base} (hr : ∀ c : ℚ, R ≠ c • (1 : Base))
    {g} (h : Relation s z K g) (hN : K+1 ≤ N) :
    applyTo (power (Fin N) (pencil 1 R)) h.action ≠ 0 := by
  intro h0
  have hn : R ∉ Submodule.span ℚ {(1 : Base)} := fun h => by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact hr c hc.symm
  obtain ⟨l,hl,hm⟩ := Submodule.exists_le_ker_of_notMem hn
  let f := (l R)⁻¹ • l
  let p := Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)
  let q := p - R 0 0 • f
  have hf : formPoly f (pencil 1 R) = X := by
    apply Polynomial.funext
    intro x
    have h1 : l 1 = 0 := hm (Submodule.subset_span (Set.mem_singleton _))
    have he : (pencil 1 R).map (eval x) = 1+x • R := by ext; simp [pencil];ring
    rw [formPoly_eval,he,eval_X]
    simp [f,h1,hl,mul_left_comm]
  have hq : formPoly q (pencil 1 R) = 1 := by
    apply Polynomial.funext
    intro x
    have he : (pencil 1 R).map (eval x) = 1+x • R := by ext; simp [pencil];ring
    have hh := congrArg (eval x) hf
    rw [formPoly_eval,he,eval_X] at hh
    rw [formPoly_eval,he,eval_one]
    simp [q,p,hh,mul_comm]
  have hh (j : ℕ) (hj : j ≤ K+1) : h.action (X^j) = 0 := by
    let v (i : Fin N) := if i.val < j then f else q
    have hw := act_product h.action R v
    have hc : (univ.filter fun i : Fin N => i.val < j).card = j := by
      refine Finset.card_eq_of_equiv_fintype ?_ |>.trans (Fintype.card_fin j)
      exact ⟨fun i => ⟨i.val.val,(mem_filter.mp i.2).2⟩,
        fun i => ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩⟩,fun _ => rfl,fun _ => rfl⟩
    rw [h0,map_zero] at hw
    have he (i) : formPoly (v i) (pencil 1 R) = if i.val < j then X else 1 := by
      unfold v
      split <;> assumption
    simp only [he,← Finset.prod_filter,prod_const,hc] at hw
    exact hw.symm
  obtain ⟨p',hp',hne⟩ := h.nonzero
  apply hne
  rw [p'.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp'),map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,hh i (Nat.le_of_lt_succ (mem_range.mp hi)),smul_zero]

end OsculatingCongruences.TwoFinite
