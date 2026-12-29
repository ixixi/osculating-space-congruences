module

public import OsculatingCongruences.TwoFiniteBlocks

/-! A common-row line is necessary and sufficient for a binary critical intersection. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary Representation
variable {B ι : Type} [Fintype B] [Fintype ι] {s : ι → ℕ} {z r : ι → ℚ}
  {m K N T : ℕ} {R : Base} {M : Mat (Fin 2) B} {Z : ι → Mat (Fin 2) B}

/-- An affine chart on the common-row line, with a distinguished full-rank point. -/
structure Chart (Z : ι → Mat (Fin 2) B) where
  M : Mat (Fin 2) B
  R : Base
  z : ι → ℚ
  r : ι → ℚ
  full : M.rank = 2
  nonscalar : ∀ c : ℚ, R ≠ c • (1 : Base)
  nodes : Function.Injective z
  scale : ∀ i, r i ≠ 0
  equation : ∀ i, Z i = r i • (M + z i • (R*M))

theorem binary_boundary {e : Fin 2 ≃ Row 0} (l : Model e B N)
    (hw : ∀ v, Antitone v → (∑ j, v j) = N → l.size v = Two.mult N (v 1))
    (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2) :
    Boundary (Fin N) Z s (N-2*m) T := by
  classical
  have ht := support_binary l hw hi
  let f := List.replicate (N-2*m-1) (0 : Multi.Height 0)
  have hg : Multi.Gap f [] := by simp [Multi.Gap]
  have h : 0 :: f = Representation.free 0 (N-2*m) 0 := by
    simp only [f,Representation.free,List.replicate_zero,List.append_nil,← List.replicate_succ,
      Nat.sub_add_cancel hk]
  exact boundary_of_support (fun i => by simpa using hr i) hd hp hs
    (by simp [f];omega) hg (h.symm ▸ ht)

variable [DecidableEq B]

theorem chart_of_intersection {e : Fin 2 ≃ Row 0} (l : Model e B N)
    (hw : ∀ v, Antitone v → (∑ j, v j) = N → l.size v = Two.mult N (v 1))
    (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2)
    {a b : ι} (hab : a ≠ b)
    (hn : Multi.space (Fin N) Z s ⊓ lowSpan Orbit T ≠ ⊥) : Nonempty (Chart Z) := by
  have h := binary_boundary l hw hi hk hr hd hp hs
  obtain ⟨R,z,r,hz,_,ht,he,hn',_⟩ := h.pencil (fun i => by simpa using hr i) hd hi.1
    (by simp [Representation.free]) (by simp [Multi.Gap]) (support_binary l hw hi) hn
    (by rw [Fintype.card_fin]; have := hi.1;omega) hab
  exact ⟨Z a,R,z,r,hr a,hn',hz,ht,he⟩

omit [DecidableEq B] in
theorem Chart.transport (c : Chart Z) (d : Data N) (hi : Two.Interval N T m)
    (h : Relation s c.z (N-2*m) ((pencil 1 c.R).det^m)) :
    let V := applyTo (power (Fin N) (pencil 1 c.R)) h.action
    V * power (Fin N) c.M ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T ∧
    (V * power (Fin N) c.M).rank = V.rank ∧ V * power (Fin N) c.M ≠ 0 := by
  intro V
  have hf : c.M.rank = Fintype.card (Fin 2) := by simpa using c.full
  refine ⟨⟨?_,low_mul _ (h.low d hi)⟩,rank_mul_power hf _,?_⟩
  · obtain ⟨w,hwe⟩ := h.weights
    dsimp only [V]
    rw [applyTo_weights 1 c.R _ _ hwe,Matrix.sum_mul]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [Matrix.smul_mul]
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem t.1
    rw [c.equation]
    apply jet_scale _ _ (c.scale _)
    have hm := jet_mul c.M (layer_mem (Fin N) (1+c.z t.1 • c.R) c.R
      (Nat.le_sub_one_of_lt t.2.isLt))
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] at hm
    exact hm
  obtain ⟨P,hP⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hf)
  intro he
  have h' := congrArg (fun Y => Y * power (Fin N) P) he
  simp only [Matrix.mul_assoc,← power_mul,hP,power_one,Matrix.mul_one,Matrix.zero_mul] at h'
  exact relation_matrix_ne c.nonscalar h (by have := hi.1; have := hi.2.1;omega) h'

theorem Chart.test (c : Chart Z) (d : Data N) (hi : Two.Interval N T m)
    (hb : Boundary (Fin N) Z s (N-2*m) T) {a b : ι} (hab : a ≠ b)
    (hr : ∀ i, (Z i).rank = 2)
    (h : Relation s c.z (N-2*m) ((pencil 1 c.R).det^m)) :
    let W := Multi.space (Fin N) Z s
    let U := W ⊓ lowSpan Orbit T
    let Y := applyTo (power (Fin N) (pencil 1 c.R)) h.action
    U ≠ ⊥ ∧ Module.finrank ℚ ↥U = 1 ∧
      (∀ V ∈ U, V ≠ 0 → V.rank = Y.rank) ∧ (BoundedRatio Orbit T W ↔ Y.rank ≤ T) := by
  intro W U Y
  obtain ⟨hv,he,hne⟩ := c.transport d hi h
  have hu : U = Submodule.span ℚ {Y * power (Fin N) c.M} := hb.defect_one hab hv hne
  have hall (V : Tensor (Fin N) (Fin 2) B) (hV : V ∈ U) (hn : V ≠ 0) : V.rank = Y.rank := by
    rw [hu] at hV
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hV
    have h0 : r ≠ 0 := fun h => hn (by rw [h,zero_smul])
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)]
    exact he
  refine ⟨fun h => hne (show Y * power (Fin N) c.M ∈ (⊥ : Submodule ℚ _) from h ▸
    (show _ ∈ U from hv)),?_,hall,?_⟩
  · rw [hu]
    exact finrank_span_singleton hne
  exact ⟨fun h => he ▸ (hb.criterion a (by simpa using hr a)).mp h _ hv,fun ht =>
    (hb.criterion a (by simpa using hr a)).mpr (fun V hV => by
      by_cases hn : V = 0
      · rw [hn,rank_zero];omega
      exact (hall V hV hn).trans_le ht)⟩

theorem intersection_iff {e : Fin 2 ≃ Row 0} (l : Model e B N)
    (hw : ∀ v, Antitone v → (∑ j, v j) = N → l.size v = Two.mult N (v 1))
    (d : Data N) (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2)
    {a b : ι} (hab : a ≠ b) :
    (Multi.space (Fin N) Z s ⊓ lowSpan Orbit T ≠ ⊥ ↔ Nonempty (Chart Z)) ∧
      (Nonempty (Chart Z) →
        Module.finrank ℚ ↥(Multi.space (Fin N) Z s ⊓ lowSpan Orbit T) = 1) := by
  have hb := binary_boundary l hw hi hk hr hd hp hs
  have hh (c : Chart Z) : Multi.space (Fin N) Z s ⊓ lowSpan Orbit T ≠ ⊥ ∧
      Module.finrank ℚ ↥(Multi.space (Fin N) Z s ⊓ lowSpan Orbit T) = 1 := by
    obtain ⟨h⟩ := relation_exists c.nodes hs ((pencil 1 c.R).det^m)
    have h' := c.test d hi hb hab hr h
    exact ⟨h'.1,h'.2.1⟩
  exact ⟨⟨chart_of_intersection l hw hi hk hr hd hp hs hab,
    fun ⟨c⟩ => (hh c).1⟩,fun ⟨c⟩ => (hh c).2⟩

end OsculatingCongruences.TwoFinite
