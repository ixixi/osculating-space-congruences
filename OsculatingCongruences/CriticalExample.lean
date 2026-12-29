module

public import OsculatingCongruences.CriticalRank
public import OsculatingCongruences.UniformExample

/-! The two configurations of eight pure powers at N = 10, d = 3, T = 75. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Uniform Representation Many
abbrev Three := Alphabet 0
abbrev ThreeMat := Mat Three Three
def unitLengths (_ : Fin 8) := 1
def unipotent (i : Fin 8) : ThreeMat := centre (Option (Fin 0)) (node i)
def projector : ThreeMat := Matrix.diagonal (fun i => if i = none then 1 else 0)
def dilation (i : Fin 8) : ThreeMat := 1 + node i • projector

theorem unipotent_full (i : Fin 8) : (unipotent i).rank = Fintype.card Three := centre_full _ _

theorem unipotent_distinct : Multi.Distinct unipotent := by
  intro i j hij c h
  have hc := congrArg (fun P : ThreeMat => P none none) h
  simp [unipotent,centre,raise] at hc
  apply hij
  apply node_injective 7
  apply centre_injective (Option (Fin 0))
  simpa [hc.symm,unipotent] using h

theorem unipotent_shear : Shear unipotent := by
  have hr : (raise (D := Option (Fin 0))).rank = 1 := by
    have he : Mixed.turn (Option (Fin 0)) 0 = raise (D := Option (Fin 0)) := by
      ext i j
      rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
        simp [Mixed.turn,vecMulVec_apply,Mixed.left,Mixed.right,raise]
    rw [← he]
    exact Mixed.turn_rank 0
  exact ⟨raise,1,node,fun _ => 1,hr,raise_sq _,rank_one, node_injective 7,
    fun _ => one_ne_zero,fun i => by simp [unipotent,centre]⟩

theorem projector_rank : projector.rank = 1 := by
  rw [projector,rank_diagonal,Fintype.card_subtype]
  simp
  decide

theorem projector_sq : projector * projector ≠ 0 := by
  intro h
  have hh := congrArg (fun P : ThreeMat => P none none) h
  simp [projector] at hh

theorem projector_nonscalar (c : ℚ) : projector ≠ c • (1 : ThreeMat) := by
  intro h
  have h0 := congrArg (fun P : ThreeMat => P none none) h
  have h1 := congrArg (fun P : ThreeMat => P (some none) (some none)) h
  simp [projector] at h0 h1
  linarith

theorem dilation_full (i : Fin 8) : (dilation i).rank = Fintype.card Three := by
  have h : dilation i = Matrix.diagonal (fun a => 1 + node i * if a = none then 1 else 0) := by
    ext a b
    by_cases ha : a = b <;> simp [dilation,projector,one_apply,ha]
  have hp (a : Three) : 1 + node i * (if a = none then 1 else 0) ≠ 0 := by
    unfold node
    split <;> positivity
  rw [h,rank_diagonal,Fintype.card_subtype]
  rw [Finset.filter_true_of_mem (fun a _ => hp a),Finset.card_univ]

theorem dilation_distinct : Multi.Distinct dilation := by
  intro i j hij c h
  have hc := congrArg (fun P : ThreeMat => P (some none) (some none)) h
  simp [dilation,projector] at hc
  have he := congrArg (fun P : ThreeMat => P none none) h
  exact hij (node_injective 7 (by simpa [dilation,projector,hc.symm] using he))

variable {e : Three ≃ Row 1} (m : Model e Three 10) (he : m.HookSizes)
include m he

theorem eight_boundary {Z : Fin 8 → ThreeMat}
    (hr : ∀ i, (Z i).rank = Fintype.card Three) (hd : Multi.Distinct Z) :
    Boundary (Fin 10) Z unitLengths 6 75 := by
  have hp : Multi.Support (Fin 10) 75 e 1
      (0 :: Representation.free 1 4 1) [] Three := example_main m he
  exact boundary_of_support hr hd (fun _ => Nat.one_pos) (by simp [unitLengths])
    (by decide) (by simp [Multi.Gap]) hp

theorem eight_classification (H : SimpleFactors 0 10) (C : ∀ j, Two.Coordinates j)
    {Z : Fin 8 → ThreeMat} (hr : ∀ i, (Z i).rank = Fintype.card Three)
    (hd : Multi.Distinct Z) : Classification (Fin 10) Z unitLengths 6 75 := by
  have h := eight_boundary m he hr hd
  have hw := H.width_of_shape_bound _ he (example_max m he).2
  have hc : 75 < (term (Option (Fin 0)) (Fin 10) (6+1)).rank := by
    rw [term_closed _ _ C,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    rw [show 0+1+2 = 3 by rfl,show 6+1 = 7 by rfl,rank_example]
    decide
  refine h.classify (H.expansion_of_width hw) hc hr (by decide : (0 : Fin 8) ≠ 1) ?_
  exact h.force hr hd (by decide : (0 : Fin 8) ≠ 1) (example_main m he) (example_alt m he)
    (by decide) (by decide) (by decide) (by simp) rfl (by simp [Multi.Gap]) (by decide)

theorem eight_shear (H : SimpleFactors 0 10) (C : ∀ j, Two.Coordinates j) :
    let W := Multi.space (Fin 10) unipotent unitLengths
    ¬ BoundedRatio Orbit 75 W ∧ Module.finrank ℚ ↥(W ⊓ lowSpan Orbit 75) = 1 ∧
      ∀ V ∈ W ⊓ lowSpan Orbit 75, V ≠ 0 → V.rank = 342 := by
  have h := eight_classification m he H C unipotent_full unipotent_distinct
  exact ⟨h.1.mpr unipotent_shear,(h.2.2 unipotent_shear).1,
    fun _ hv hn => (h.rank unipotent_shear C hv hn).trans rank_example⟩

theorem eight_dilation :
    let W := Multi.space (Fin 10) dilation unitLengths
    BoundedRatio Orbit 75 W ∧ W ⊓ lowSpan Orbit 75 = ⊥ := by
  have h := eight_boundary m he dilation_full dilation_distinct
  have hh := semisimple_interval (K := 6) (example_main m he) (example_alt m he)
    (by decide) rfl (M := (1 : ThreeMat)) rank_one projector_rank projector_nonscalar projector_sq
  rw [Matrix.mul_one] at hh
  have ht := h.separate (by decide : (0 : Fin 8) ≠ 1) (node_injective 7)
    (by simp [node]) (r := fun _ => 1) (fun _ => one_ne_zero)
    (fun i => by simp [dilation]) hh
  refine ⟨(h.criterion 0 (dilation_full 0)).mpr ?_,ht⟩
  intro V hv
  change V ∈ Multi.space (Fin 10) dilation unitLengths ⊓ lowSpan Orbit 75 at hv
  rw [ht,Submodule.mem_bot] at hv
  rw [hv,rank_zero]
  decide

def evaluationRank (Z : Fin 8 → ThreeMat) :=
  let W := Multi.space (Fin 10) Z unitLengths
  let L : Submodule ℚ (Tensor (Fin 10) Three Three) := lowSpan Orbit 75
  Module.finrank ℚ ↥(L.dualAnnihilator.map W.subtype.dualMap)

omit m he in
theorem evaluation_rank_sum {Z : Fin 8 → ThreeMat}
    (hr : ∀ i, (Z i).rank = Fintype.card Three) (hd : Multi.Distinct Z) :
    evaluationRank Z + Module.finrank ℚ ↥(Multi.space (Fin 10) Z unitLengths ⊓ lowSpan Orbit 75) =
      8 := by
  let W := Multi.space (Fin 10) Z unitLengths
  have h := Multi.restricted_codim W.subtype (lowSpan Orbit 75) W.subtype_injective
  rw [Submodule.range_subtype] at h
  have hh : Module.finrank ℚ W = 8 := by
    have hf := Multi.dimension (I := Fin 10) (s := unitLengths) (Rate.reindex 0) hr hd
      (by simp [unitLengths]) (fun _ => Nat.one_pos)
    simpa [Three,Alphabet,Many.Letter,unitLengths] using hf
  exact h.trans hh

theorem evaluation_pair (H : SimpleFactors 0 10) (C : ∀ j, Two.Coordinates j) :
    evaluationRank unipotent = 7 ∧ evaluationRank dilation = 8 := by
  have hs := evaluation_rank_sum unipotent_full unipotent_distinct
  have hd := evaluation_rank_sum dilation_full dilation_distinct
  rw [(eight_shear m he H C).2.1] at hs
  rw [(eight_dilation m he).2,finrank_bot] at hd
  omega

theorem seven_independent {Z : Fin 7 → ThreeMat}
    (hr : ∀ i, (Z i).rank = Fintype.card Three) (hd : Multi.Distinct Z) :
    Multi.space (Fin 10) Z (fun _ => 1) ⊓ lowSpan Orbit 75 = ⊥ :=
  Multi.intersection hr hd (by simp [Representation.free]) (by simp [Multi.Gap])
    (example_main m he) (fun _ => Nat.one_pos)

theorem arbitrary_shear (H : SimpleFactors 0 10) (C : ∀ j, Two.Coordinates j)
    {z : Fin 8 → ℚ} (hz : Function.Injective z) :
    let Z := fun i => centre (Option (Fin 0)) (z i)
    let W := Multi.space (Fin 10) Z unitLengths
    ¬ BoundedRatio Orbit 75 W ∧ evaluationRank Z = 7 ∧
      ∀ V ∈ W ⊓ lowSpan Orbit 75, V ≠ 0 → V.rank = 342 := by
  intro Z W
  have hr (i) : (Z i).rank = Fintype.card Three := centre_full _ _
  have hd : Multi.Distinct Z := by
    intro i j hij a h
    have ha := congrArg (fun P : ThreeMat => P none none) h
    simp [Z,centre,raise] at ha
    apply hij
    apply hz
    apply centre_injective (Option (Fin 0))
    simpa [Z,ha.symm] using h
  have hs : Shear Z := by
    have ht : Mixed.turn (Option (Fin 0)) 0 = raise (D := Option (Fin 0)) := by
      ext i j
      rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
        simp [Mixed.turn,vecMulVec_apply,Mixed.left,Mixed.right,raise]
    refine ⟨raise,1,z,fun _ => 1,?_,raise_sq _,rank_one,hz,
      fun _ => one_ne_zero,fun _ => by simp [Z,centre]⟩
    rw [← ht]
    exact Mixed.turn_rank 0
  have h := eight_classification m he H C hr hd
  have he' := evaluation_rank_sum hr hd
  rw [(h.2.2 hs).1] at he'
  exact ⟨h.1.mpr hs,by omega,fun _ hv hn => (h.rank hs C hv hn).trans rank_example⟩

theorem arbitrary_dilation {z : Fin 8 → ℚ} (hz : Function.Injective z)
    (hp : ∀ i, 1 + z i ≠ 0) :
    let Z := fun i => 1 + z i • projector
    let W := Multi.space (Fin 10) Z unitLengths
    BoundedRatio Orbit 75 W ∧ evaluationRank Z = 8 ∧ W ⊓ lowSpan Orbit 75 = ⊥ := by
  intro Z W
  have hr (i) : (Z i).rank = Fintype.card Three := by
    have h : Z i = Matrix.diagonal (fun a => 1 + z i * if a = none then 1 else 0) := by
      ext a b
      by_cases ha : a = b <;> simp [Z,projector,one_apply,ha]
    have hn (a : Three) : 1 + z i * (if a = none then 1 else 0) ≠ 0 := by
      split <;> simp [hp i]
    rw [h,rank_diagonal,Fintype.card_subtype]
    rw [Finset.filter_true_of_mem (fun a _ => hn a),Finset.card_univ]
  have hd : Multi.Distinct Z := by
    intro i j hij c h
    have hc := congrArg (fun P : ThreeMat => P (some none) (some none)) h
    simp [Z,projector] at hc
    have he := congrArg (fun P : ThreeMat => P none none) h
    exact hij (hz (by simpa [Z,projector,hc.symm] using he))
  let w := fun i => (z i - z 0) / (1 + z 0)
  have hw : Function.Injective w := by
    intro i j h
    exact hz (sub_left_inj.mp ((div_left_inj' (hp 0)).mp h))
  have hid : projector * projector = projector := by
    rw [projector,Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    split <;> simp
  have hZ (i) : Z i = (1 : ℚ) • (Z 0 + w i • (projector * Z 0)) := by
    have hj : projector * Z 0 = (1 + z 0) • projector := by
      simp [Z,Matrix.mul_add,hid,add_smul]
    rw [hj,one_smul,smul_smul,show w i * (1+z 0) = z i-z 0 from div_mul_cancel₀ _ (hp 0)]
    simp [Z,sub_smul]
  have h := eight_boundary m he hr hd
  have hh := semisimple_interval (K := 6) (example_main m he) (example_alt m he)
    (by decide) rfl (hr 0) projector_rank projector_nonscalar projector_sq
  have ht := h.separate (by decide : (0 : Fin 8) ≠ 1) hw (by simp [w])
    (r := fun _ => 1) (fun _ => one_ne_zero) hZ hh
  have he' := evaluation_rank_sum hr hd
  rw [ht,finrank_bot,add_zero] at he'
  refine ⟨(h.criterion 0 (hr 0)).mpr ?_,he',ht⟩
  intro V hv
  change V ∈ Multi.space (Fin 10) Z unitLengths ⊓ lowSpan Orbit 75 at hv
  rw [ht,Submodule.mem_bot] at hv
  rw [hv,rank_zero]
  decide

omit m he

theorem rank_terms :
    (Nat.choose 10 7 * binaryRank 7 7 = 120) ∧
    (Nat.choose 10 8 * binaryRank 8 7 = 90) ∧
    (Nat.choose 10 9 * binaryRank 9 7 = 110) ∧
    (Nat.choose 10 10 * binaryRank 10 7 = 22) := by decide +kernel

theorem shearRank_pos {d N u : ℕ} (hu : u ≤ N) : 0 < shearRank d N u := by
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨N,mem_range.mpr (by omega),?_⟩
  simp only [Nat.choose_self,Nat.sub_self,pow_zero,mul_one,one_mul,binaryRank]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨0,by omega⟩,mem_univ _,?_⟩
  simp [Two.mult]
  omega

theorem Boundary.finite_shear {D ι I B Γ : Type} [Fintype D] [DecidableEq D]
    [Fintype ι] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype Γ]
    {Z : ι → Mat (Letter D) B} {s : ι → ℕ} {K T : ℕ} (h : Boundary I Z s K T)
    (hz : Shear Z) (hk : K < Fintype.card I)
    (he : Expansion D I (lowSpan Orbit T) T K Γ) (C : ∀ j, Two.Coordinates j)
    {a b : ι} (hab : a ≠ b) :
    let L := Multi.space I Z s ⊓ lowSpan Orbit T
    Module.finrank ℚ ↥L = 1 ∧
      ∀ V ∈ L, V ≠ 0 → V.rank = shearRank (Fintype.card D+2) (Fintype.card I) (K+1) := by
  intro L
  obtain ⟨V,hv,hvr⟩ := hz.normal.witness he h.total.ge
  rw [term_closed _ _ C] at hvr
  have hne : V ≠ 0 := by
    intro h0
    rw [h0,rank_zero] at hvr
    exact (shearRank_pos hk).ne' hvr.symm
  have ht : L = Submodule.span ℚ {V} := h.defect_one hab hv hne
  rw [ht,finrank_span_singleton hne]
  refine ⟨rfl,fun W hw hn => ?_⟩
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h0 : r ≠ 0 := fun h => hn (by rw [h,zero_smul])
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0),hvr]

end OsculatingCongruences.Critical
