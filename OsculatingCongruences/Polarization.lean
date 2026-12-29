module
public import OsculatingCongruences.Witness
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum

/-! Polarization of the directional coefficients of a Kronecker power. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Polarization
open Matrix Polynomial Finset Witness

variable {S I A B : Type} {j k : ℕ}

section InclusionExclusion
variable [Fintype S] [DecidableEq S]

/-- Labels missed by a map from the selected positions. -/
def unused (f : S → Fin j) : Finset (Fin j) :=
  univ.filter fun b => ∀ i, f i ≠ b

omit [DecidableEq S] in
theorem all_used (f : S → Fin j) : unused f = ∅ ↔ Function.Surjective f := by
  classical
  simp [unused,Finset.eq_empty_iff_forall_notMem,Function.Surjective]

theorem avoiding (f : S → Fin j) :
    univ.filter (fun T : Finset (Fin j) => ∀ i ∈ (univ : Finset S), f i ∈ Tᶜ) =
      (unused f).powerset := by
  ext T
  rw [mem_filter,mem_powerset]
  constructor
  · intro h b hb
    refine mem_filter.mpr ⟨mem_univ _,fun i he => ?_⟩
    exact (mem_compl.mp (h.2 i (mem_univ _))) (he.symm ▸ hb)
  · intro h
    refine ⟨mem_univ _,fun i _ => mem_compl.mpr fun hi => ?_⟩
    exact (mem_filter.mp (h hi)).2 i rfl

theorem cancel (f : S → Fin j) (d : S → Fin j → ℚ) :
    (∑ T : Finset (Fin j), (-1:ℚ)^#T *
        ∏ i, (if f i ∈ Tᶜ then d i (f i) else 0)) =
      if unused f = ∅ then ∏ i, d i (f i) else 0 := by
  simp only [Finset.prod_ite_zero,mul_ite,mul_zero]
  rw [← sum_filter,avoiding,← Finset.sum_mul]
  have hc : (∑ T ∈ (unused f).powerset, (-1:ℚ)^#T) =
      if unused f = ∅ then (1:ℚ) else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := unused f))
  rw [hc]
  split <;> simp

/-- Inclusion-exclusion retains exactly the bijections, since the sizes agree. -/
theorem bijection_sum (h : Fintype.card S = j) (d : S → Fin j → ℚ) :
    (∑ e : S ≃ Fin j, ∏ i, d i (e i)) =
      ∑ T : Finset (Fin j), (-1:ℚ)^#T * ∏ i, ∑ b ∈ Tᶜ, d i b := by
  have rep (T : Finset (Fin j)) (i : S) :
      ∑ b ∈ Tᶜ, d i b = ∑ b, if b ∈ Tᶜ then d i b else 0 := by
    rw [← sum_filter]
    simp only [Finset.filter_mem_eq_inter,univ_inter]
  simp only [rep,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun (T : Finset (Fin j)) (f : S → Fin j) =>
    (-1:ℚ)^#T * ∏ i, (if f i ∈ Tᶜ then d i (f i) else 0))]
  simp_rw [cancel]
  rw [← sum_filter]
  refine sum_bij (fun e _ => ⇑e) (fun e _ => ?_) (fun e _ u _ h => Equiv.ext (congrFun h))
    (fun f hf => ?_) (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨mem_univ _,(all_used _).mpr e.surjective⟩
  · have hf' := (all_used f).mp (mem_filter.mp hf).2
    have hb : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨hf',by rw [Fintype.card_fin,h]⟩
    exact ⟨Equiv.ofBijective f hb,mem_univ _,rfl⟩

end InclusionExclusion

variable (I : Type) [Fintype I] [DecidableEq I] (M : Matrix A B ℚ)

/-- Sum over all placements of j labelled directions in distinct positions.
The complementary positions carry the centre. -/
def symm (D : Fin j → Matrix A B ℚ) : Matrix (I → A) (I → B) ℚ :=
  Matrix.of fun x y => ∑ s ∈ powersetCard j (univ : Finset I),
    (∑ e : ↥s ≃ Fin j, ∏ i : ↥s, D (e i) (x i) (y i)) * ∏ i ∈ sᶜ, M (x i) (y i)

/-- Rational span of the symmetrized replacements up to order k. -/
def symmJet (k : ℕ) : Submodule ℚ (Matrix (I → A) (I → B) ℚ) :=
  Submodule.span ℚ {V | ∃ j ≤ k, ∃ D : Fin j → Matrix A B ℚ, V = symm I M D}

/-- A line coefficient counts each selected subset once. -/
theorem layer_apply (D : Matrix A B ℚ) (j : ℕ) (x : I → A) (y : I → B) :
    layer I M D j x y = ∑ s ∈ powersetCard j (univ : Finset I),
      (∏ i : ↥s, D (x i) (y i)) * ∏ i ∈ sᶜ, M (x i) (y i) := by
  simp only [layer,power,pencil,map_apply,of_apply]
  simp_rw [add_comm (C (M _ _))]
  rw [Finset.prod_add,Polynomial.finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib,← map_prod,← map_prod,prod_const,coeff_mul_C,coeff_C_mul_X_pow,
    prod_coe_sort s (fun i => D (x i) (y i)),compl_eq_univ_sdiff]
  simp only [eq_comm (a := j),ite_mul,zero_mul]

theorem diagonal (D : Matrix A B ℚ) (j : ℕ) :
    symm I M (fun _ : Fin j => D) = (j.factorial : ℚ) • layer I M D j := by
  ext x y
  rw [symm,of_apply,Matrix.smul_apply,smul_eq_mul,layer_apply,Finset.mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h : Fintype.card ↥s = j := (Fintype.card_coe _).trans (mem_powersetCard.mp hs).2
  let e : ↥s ≃ Fin j := Fintype.equivOfCardEq (by rw [h,Fintype.card_fin])
  rw [sum_const,card_univ,Fintype.card_equiv e,h,nsmul_eq_mul,mul_assoc]

theorem polarization (D : Fin j → Matrix A B ℚ) :
    symm I M D = ∑ T : Finset (Fin j), (-1:ℚ)^#T • layer I M (∑ i ∈ Tᶜ, D i) j := by
  ext x y
  simp only [symm,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,layer_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := powersetCard j (univ : Finset I))]
  refine sum_congr rfl fun s hs => ?_
  have h : Fintype.card ↥s = j := (Fintype.card_coe _).trans (mem_powersetCard.mp hs).2
  rw [bijection_sum h (fun i b => D b (x i) (y i)),Finset.sum_mul]
  exact sum_congr rfl fun T _ => mul_assoc _ _ _

theorem symm_mem (D : Fin j → Matrix A B ℚ) (h : j ≤ k) :
    symm I M D ∈ jet I M k := by
  rw [polarization]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (layer_mem _ _ _ h)

theorem layer_mem_symmJet (D : Matrix A B ℚ) (h : j ≤ k) :
    layer I M D j ∈ symmJet I M k := by
  have hn : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [← (symmJet I M k).smul_mem_iff hn,← diagonal]
  exact Submodule.subset_span ⟨j,h,_,rfl⟩

/-- Equality holds for all orders, all rational centres and arbitrary alphabets. -/
theorem symmJet_eq_jet (k : ℕ) : symmJet I M k = jet I M k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,D,rfl⟩
    exact symm_mem _ _ _ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,D,rfl⟩
    exact layer_mem_symmJet _ _ _ h

theorem at_zero (D : Fin 0 → Matrix A B ℚ) : symm I M D = power I M := by
  have h : D = fun _ => 0 := funext fun i => Fin.elim0 i
  rw [h,diagonal]
  ext x y
  simp [layer,power,pencil,coeff_zero_eq_eval_zero,eval_prod]

theorem over_order (D : Fin j → Matrix A B ℚ) (h : Fintype.card I < j) :
    symm I M D = 0 := by
  ext x y
  rw [symm,of_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hh := card_le_univ s
  rw [(mem_powersetCard.mp hs).2] at hh
  exact False.elim (h.not_ge hh)

theorem at_top (D : Fin (Fintype.card I) → Matrix A B ℚ) (x : I → A) (y : I → B) :
    symm I M D x y = ∑ e : ↥(univ : Finset I) ≃ Fin (Fintype.card I),
      ∏ i : ↥(univ : Finset I), D (e i) (x i) (y i) := by
  rw [symm,of_apply,Finset.sum_eq_single_of_mem univ (mem_powersetCard.mpr ⟨le_rfl,card_univ⟩)]
  · simp
  · intro s hs hn
    exact False.elim (hn (eq_univ_of_card s (mem_powersetCard.mp hs).2))

theorem at_two (D : Fin 2 → Matrix A B ℚ) :
    symm I M D = layer I M (D 0 + D 1) 2 - layer I M (D 0) 2 - layer I M (D 1) 2 := by
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  have h1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hz : layer I M 0 2 = 0 := by
    ext x y
    simp [layer,power,pencil,← map_prod]
  rw [polarization,← powerset_univ,hu,sum_powerset_insert (by decide),
    show ({1} : Finset (Fin 2)).powerset = {∅,{1}} by decide]
  simp [hu,h1,hz]
  abel

theorem at_two_equal (D : Matrix A B ℚ) :
    symm I M (fun _ : Fin 2 => D) = (2:ℚ) • layer I M D 2 := by
  rw [diagonal]
  norm_num [Nat.factorial]

section AllLabels

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

/-- Which positions receive directions in a completely labelled placement. -/
def positions (e : I ≃ Fin j ⊕ Fin r) : Finset I :=
  univ.filter fun i => (e i).isLeft

omit [DecidableEq I] in
theorem selected (e : I ≃ Fin j ⊕ Fin r) (i : I) :
    i ∈ positions e ↔ (e i).isLeft := by simp [positions]

omit [DecidableEq I] in
def leftPart (s : Finset I) (e : I ≃ Fin j ⊕ Fin r) (h : positions e = s) :
    ↥s ≃ Fin j :=
  (e.subtypeEquiv (p := fun x => x ∈ s) (q := fun a => a.isLeft)
    (fun i => by rw [← h]; exact selected e i)).trans Equiv.sumIsLeft

def rightPart (s : Finset I) (e : I ≃ Fin j ⊕ Fin r) (h : positions e = s) :
    ↥(sᶜ) ≃ Fin r :=
  (e.subtypeEquiv (p := fun x => x ∈ sᶜ) (q := fun a => a.isRight)
    (fun i => by rw [mem_compl,← h,selected,Sum.not_isLeft])).trans Equiv.sumIsRight

omit [DecidableEq I] in
theorem size_positions (e : I ≃ Fin j ⊕ Fin r) : #(positions e) = j := by
  have h := Fintype.card_congr (leftPart _ e rfl)
  rwa [Fintype.card_coe,Fintype.card_fin] at h

def combine (s : Finset I) (u : ↥s ≃ Fin j) (v : ↥(sᶜ) ≃ Fin r) :
    I ≃ Fin j ⊕ Fin r :=
  (Equiv.sumCompl (fun i => i ∈ s)).symm.trans
    (u.sumCongr ((Equiv.subtypeEquivRight (fun _ => mem_compl.symm)).trans v))

theorem combine_left (s : Finset I) (u : ↥s ≃ Fin j) (v : ↥(sᶜ) ≃ Fin r)
    (i : I) (hi : i ∈ s) :
    combine s u v i = .inl (u ⟨i,hi⟩) := by
  rw [combine,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi]
  rfl

theorem combine_right (s : Finset I) (u : ↥s ≃ Fin j) (v : ↥(sᶜ) ≃ Fin r)
    (i : I) (hi : i ∉ s) :
    combine s u v i = .inr (v ⟨i,mem_compl.mpr hi⟩) := by
  rw [combine,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hi]
  rfl

theorem positions_combine (s : Finset I) (u : ↥s ≃ Fin j) (v : ↥(sᶜ) ≃ Fin r) :
    positions (combine s u v) = s := by
  ext i
  rw [selected]
  by_cases h : i ∈ s
  · rw [combine_left _ _ _ _ h]; simp [h]
  · rw [combine_right _ _ _ _ h]; simp [h]

theorem combine_parts (s : Finset I) (e : I ≃ Fin j ⊕ Fin r) (h : positions e = s) :
    combine s (leftPart s e h) (rightPart s e h) = e := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ s
  · rw [combine_left _ _ _ _ hi]
    exact Sum.inl_getLeft (e i) ((selected _ _).mp (h.symm ▸ hi))
  · rw [combine_right _ _ _ _ hi]
    exact Sum.inr_getRight (e i) (Sum.not_isLeft.mp (fun he => hi (h ▸ (selected _ _).mpr he)))

theorem combine_inj (s : Finset I) :
    Function.Injective (fun w : (↥s ≃ Fin j) × (↥(sᶜ) ≃ Fin r) => combine s w.1 w.2) := by
  intro a b h
  refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun i => ?_)
  · have he := DFunLike.congr_fun h i.val
    rw [combine_left _ _ _ _ i.property,combine_left _ _ _ _ i.property] at he
    exact Sum.inl.inj he
  · have he := DFunLike.congr_fun h i.val
    rw [combine_right _ _ _ _ (mem_compl.mp i.property),
      combine_right _ _ _ _ (mem_compl.mp i.property)] at he
    exact Sum.inr.inj he

end AllLabels

/-- All N factors are labelled, including the N-j copies of the centre. -/
def fullSymm (D : Fin j → Matrix A B ℚ) : Matrix (I → A) (I → B) ℚ :=
  Matrix.of fun x y => ∑ e : I ≃ Fin j ⊕ Fin (Fintype.card I - j),
    ∏ i, (Sum.elim D (fun _ => M) (e i)) (x i) (y i)

theorem combine_product (D : Fin j → Matrix A B ℚ) (s : Finset I)
    (u : ↥s ≃ Fin j) (v : ↥(sᶜ) ≃ Fin (Fintype.card I - j))
    (x : I → A) (y : I → B) :
    (∏ i, (Sum.elim D (fun _ => M) (combine s u v i)) (x i) (y i)) =
      (∏ i : ↥s, D (u i) (x i) (y i)) * ∏ i ∈ sᶜ, M (x i) (y i) := by
  rw [← Finset.prod_mul_prod_compl s,← prod_coe_sort]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [combine_left _ _ _ _ i.property]
    rfl
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [combine_right _ _ _ _ (mem_compl.mp hi)]
    rfl

theorem fullSymm_eq (D : Fin j → Matrix A B ℚ) :
    fullSymm I M D = ((Fintype.card I - j).factorial : ℚ) • symm I M D := by
  ext x y
  rw [fullSymm,of_apply,Matrix.smul_apply,smul_eq_mul,symm,of_apply,Finset.mul_sum]
  let r := Fintype.card I - j
  have hp : ∀ e ∈ (univ : Finset (I ≃ Fin j ⊕ Fin r)),
      positions e ∈ powersetCard j (univ : Finset I) :=
    fun e _ => mem_powersetCard.mpr ⟨subset_univ _,size_positions e⟩
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  refine sum_congr rfl fun s hs => ?_
  have hr : Fintype.card ↥(sᶜ) = r := by
    rw [Fintype.card_coe,card_compl,(mem_powersetCard.mp hs).2]
  have hc : Fintype.card (↥(sᶜ) ≃ Fin r) = r.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [hr,Fintype.card_fin])),hr]
  symm
  trans ∑ w : (↥s ≃ Fin j) × (↥(sᶜ) ≃ Fin r),
    (∏ i : ↥s, D (w.1 i) (x i) (y i)) * ∏ i ∈ sᶜ, M (x i) (y i)
  · rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,hc,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul,r]
  · refine sum_bij (fun w _ => combine s w.1 w.2)
      (fun w _ => mem_filter.mpr ⟨mem_univ _,positions_combine _ _ _⟩)
      (fun _ _ _ _ h => combine_inj _ h) (fun e he => ?_) (fun w _ => ?_)
    · have h := (mem_filter.mp he).2
      exact ⟨(leftPart s e h,rightPart s e h),mem_univ _,combine_parts s e h⟩
    · exact (combine_product I M D s _ _ x y).symm

def fullJet (k : ℕ) : Submodule ℚ (Matrix (I → A) (I → B) ℚ) :=
  Submodule.span ℚ {V | ∃ j ≤ k, ∃ D : Fin j → Matrix A B ℚ, V = fullSymm I M D}

theorem fullJet_eq_jet (k : ℕ) : fullJet I M k = jet I M k := by
  rw [← symmJet_eq_jet]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,D,rfl⟩
    rw [fullSymm_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,h,D,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,D,rfl⟩
    have hn : ((Fintype.card I - j).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    change symm I M D ∈ fullJet I M k
    rw [← (fullJet I M k).smul_mem_iff hn,← fullSymm_eq]
    exact Submodule.subset_span ⟨j,h,D,rfl⟩

/-- Averaging instead of summing all placements changes no rational span. -/
theorem average_eq_jet (k : ℕ) :
    Submodule.span ℚ {V | ∃ j ≤ k, ∃ D : Fin j → Matrix A B ℚ,
      V = ((Fintype.card I).factorial : ℚ)⁻¹ • fullSymm I M D} = jet I M k := by
  have hn : ((Fintype.card I).factorial : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
  rw [← fullJet_eq_jet]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,D,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,h,D,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,D,rfl⟩
    apply (Submodule.smul_mem_iff _ hn).mp
    exact Submodule.subset_span ⟨j,h,D,rfl⟩

end OsculatingCongruences.Polarization
