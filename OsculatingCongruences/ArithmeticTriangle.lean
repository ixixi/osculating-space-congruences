module
public import OsculatingCongruences.ArithmeticTests

/-! Integral triangular elimination, without dividing by leading coefficients. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Rect Chart Jet.Multi Witness MvPolynomial

variable {α A B E I : Type} {k n m c T : ℕ}

theorem integer_linear {p : Poly α} (hp : p ∈ polyInts α)
    {y : Functional α} {H : Multiset α → Prop}
    (hy : ∀ s, H s → y (mono s) ∈ multiples m)
    (hz : ∀ d ∈ p.support, H (Finsupp.toMultiset d)) : y p ∈ multiples m := by
  classical
  rw [← support_sum_monomial_coeff p,map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨z,hz'⟩ := as_int (integer_coeff hp d)
  have h := (multiples m).smul_mem z (hy _ (hz d hd))
  rw [Multi.monomial_eq,Finsupp.toMultiset_toFinsupp,zsmul_eq_mul,hz'] at h
  rw [show monomial d (p.coeff d) = p.coeff d • monomial d (1:ℚ) by
    rw [← map_smul,smul_eq_mul,mul_one],map_smul,smul_eq_mul]
  exact h

theorem leads_tail {s : Multiset α} {p : Poly α} (hp : Leads s p)
    (d : α →₀ ℕ) (hd : d ∈ (p - mono s).support) : s.card < (Finsupp.toMultiset d).card := by
  classical
  by_contra! hc
  have ho : OrderLE s.card (lcoeff ℚ d) := by
    intro t ht
    rw [Multi.monomial_eq]
    change (monomial _ (1:ℚ)).coeff d = 0
    rw [coeff_monomial]
    apply ite_eq_right
    intro h
    rw [← h,Multiset.toFinsupp_toMultiset] at hc
    omega
  apply (mem_support_iff.mp hd)
  change lcoeff ℚ d (p - mono s) = 0
  rw [map_sub,hp _ ho,sub_self]

theorem triangular_int {y : Functional α} (hy : OrderLE k y)
    (tests : ∀ s : Multiset α, s.card ≤ k →
      ∃ p ∈ polyInts α, Leads s p ∧ y p ∈ multiples m) (s : Multiset α) :
    y (mono s) ∈ multiples m := by
  by_cases hc : s.card ≤ k
  · obtain ⟨p,hp,hl,ht⟩ := tests s hc
    have hi : mono s ∈ polyInts α := by
      exact Subring.multiset_prod_mem _ _ fun _ h => by
        obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp h
        exact polyInts_X x
    have hh := integer_linear (m := m) (y := y) (H := fun t => s.card < t.card)
      (sub_mem hp hi) (fun t h => triangular_int hy tests t) (leads_tail hl)
    simpa using (multiples m).sub_mem ht hh
  · rw [hy s (lt_of_not_ge hc)]
    exact Submodule.zero_mem _
termination_by k + 1 - s.card
decreasing_by omega

theorem std_integral (e : A ≃ Row n) (a : A) (b : Col n E) :
    std e E a b ∈ polyInts (Letter n E) := by
  cases b with
  | inl i =>
    change square (e a) i ∈ _
    unfold square off
    split_ifs
    · exact one_mem _
    · exact sub_mem (add_mem (add_mem (one_mem _) (polyInts_X _)) (polyInts_X _)) (polyInts_X _)
    · exact polyInts_X _
  | inr b => exact polyInts_X _

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem OverZ.coefficients {p : Multi.Fun A B} (hp : OverZ p)
    (φ : Mat I A B →ₗ[ℚ] ℚ) (hφ : ∀ M, φ (power I M) = p M) :
    applyPoly φ (power I (generic A B)) ∈ polyInts _ := by
  obtain ⟨q,hq,he⟩ := hp _ (generic A B) (fun _ _ => polyInts_X _)
  convert hq using 1
  apply MvPolynomial.funext
  intro x
  rw [he,← hφ]
  have h : power I ((generic A B).map (eval x)) = (power I (generic A B)).map (eval x) := by
    ext i j
    simp [power]
  rw [h,apply_matrix]
  simp [applyPoly,smul_eq_C_mul]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem OverZ.right {D : Type} {p : Multi.Fun A D} (hp : OverZ p) (U : Matrix B D ℤ) :
    OverZ (fun M : Matrix A B ℚ => p (M * ratMat U)) := by
  intro α Z hz
  let V := Z * (ratMat U).map MvPolynomial.C
  have hi (a b) : V a b ∈ polyInts α := by
    rw [show V a b = ∑ j, Z a j * C (ratMat U j b) from rfl]
    exact Subring.sum_mem _ fun j _ => mul_mem (hz _ _) (polyInts_C
      (mem_multiples.mpr ⟨U j b,by simp⟩))
  obtain ⟨u,hu,he⟩ := hp α V hi
  refine ⟨u,hu,fun x => ?_⟩
  rw [he]
  congr 1
  ext a b
  simp [V,mul_apply]

variable [Fintype E] [DecidableEq E]
variable {e : A ≃ Row n} {free mid : List (Height n)}

theorem test_value (hp : Support I T e c free mid (Col n E))
    (U : Matrix B (Col n E) ℤ) (Y : Matrix (I → A) (I → B) ℤ) (hY : Fixed Orbit Y)
    (hG : CommonDivisor (lowSpan Orbit T) Y m)
    (y : Functional (Letter n E)) (he : ratMat Y * power I (ratMat U) = represent I (std e E) y)
    {p : P n E} (ht : (frame E c free mid).Test p) :
    p ∈ polyInts _ ∧ y p ∈ multiples m := by
  obtain ⟨q,hq,hz,hv⟩ := tests_integral e ht
  constructor
  · obtain ⟨u,hu,h⟩ := hz _ (std e E) (std_integral e)
    rwa [show p = u from MvPolynomial.funext fun x => (hv x).trans (h x).symm]
  obtain ⟨φ,hφ,hw⟩ := hp q hq
  let ψ : Mat I A B →ₗ[ℚ] ℚ := {
    toFun := fun M => φ (M * power I (ratMat U))
    map_add' := by intros; rw [Matrix.add_mul,map_add]
    map_smul' := by intros; rw [Matrix.smul_mul,map_smul]; rfl }
  have hψ : ∀ M, ψ (power I M) = q (M * ratMat U) := by
    intro M
    change φ (power I M * _) = _
    rw [← power_mul,hw]
  have h := int_form_dvd Y hY hG ψ (fun _ h => hφ _ (low_mul _ h))
    ((hz.right U).coefficients ψ hψ)
  change φ (ratMat Y * power I (ratMat U)) ∈ _ at h
  rw [he] at h
  have hl : Lift (fun _ : Unit => std e E) q (fun _ => p) := fun _ => hv
  rwa [hl.pairing φ hw (fun _ => y) ()] at h

end OsculatingCongruences.Arithmetic
