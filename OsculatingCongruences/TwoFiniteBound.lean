module

public import OsculatingCongruences.TwoFiniteMoments
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A sharp upper bound on all binary critical intersections. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary Representation
variable {F ι B : Type} [Field F] [CharZero F] [Fintype ι] [Fintype B]
  {s : ι → ℕ} {z : ι → ℚ} {m N T : ℕ} {R : Base} {α β : F}
  {Z : ι → Mat (Fin 2) B}

theorem split_tails (hm : 2*m ≤ N) (f : ℕ → ℕ)
    (hf : ∀ i, m ≤ i → i+m ≤ N → f i = 0) :
    (∑ i ∈ range (N+1), f i) = ∑ i ∈ range m, (f i + f (N-i)) := by
  have he : (∑ i ∈ range (N+1-m), f i) = ∑ i ∈ range m, f i := by
    symm
    apply Finset.sum_subset (range_mono (by omega))
    intro i hi hj
    exact hf i (by rw [mem_range] at hj;omega) (by have := mem_range.mp hi;omega)
  rw [sum_add_distrib,show N+1 = N+1-m+m by omega,sum_range_add,he]
  congr 1
  rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun i hi => congrArg f (by have := mem_range.mp hi;omega)

theorem Roots.bound [DecidableEq F] (hr : Roots R α β)
    (hn : ∀ t : ℚ, R ≠ t • (1 : Base)) (hm : 2*m ≤ N)
    (h : Relation s z (N-2*m) ((pencil 1 R).det ^ m)) :
    (applyTo (power (Fin N) (pencil 1 R)) h.action).rank ≤ binaryRank N (N-2*m+1) := by
  rw [hr.rank_formula hn h,binary_telescope hm,Finset.mul_sum]
  rw [split_tails hm _ (fun i hi hj => by rw [hr.middle h hi hj,ite_eq_left rfl])]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Nat.choose_symm (show i ≤ N by have := mem_range.mp hi;omega)]
  split_ifs <;> omega

theorem Chart.upper (c : Chart Z) (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hb : Boundary (Fin N) Z s (N-2*m) T)
    (d : Data N) (hi : Two.Interval N T m) :
    ∃ V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T,
      V ≠ 0 ∧ V.rank ≤ binaryRank N (N-2*m+1) := by
  classical
  rcases roots_or_square (AlgebraicClosure ℚ) c.R with ⟨a,ha⟩|⟨α,β,hr'⟩
  · obtain ⟨u,hu⟩ := c.shift hr hd ha
    obtain ⟨V,hV,h⟩ := shear_chart u hu hb.total d hi
    refine ⟨V,hV,?_,h.le⟩
    intro he
    rw [he,Matrix.rank_zero,binary_telescope hi.2.1] at h
    have hp : 0 < ∑ i ∈ range m, N.choose i :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr hi.1,by simp⟩
    omega
  obtain ⟨h⟩ := relation_exists c.nodes hb.total ((pencil 1 c.R).det^m)
  obtain ⟨hv,he,hn⟩ := c.transport d hi h
  exact ⟨_,hv,hn,he.trans_le (hr'.bound c.nonscalar hi.2.1 h)⟩

variable [DecidableEq B]

theorem rank_upper {e : Fin 2 ≃ Row 0} (l : Model e B N)
    (hw : ∀ v, Antitone v → (∑ j, v j) = N → l.size v = Two.mult N (v 1))
    (d : Data N) (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2)
    {a b : ι} (hab : a ≠ b)
    (V : Tensor (Fin N) (Fin 2) B) (hv : V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T) :
    V.rank ≤ binaryRank N (N-2*m+1) := by
  by_cases he : V = 0
  · rw [he,rank_zero];omega
  have hn : Multi.space (Fin N) Z s ⊓ lowSpan Orbit T ≠ ⊥ :=
    fun h0 => he (show V ∈ (⊥ : Submodule ℚ _) from h0 ▸ hv)
  obtain ⟨c⟩ := chart_of_intersection l hw hi hk hr hd hp hs hab hn
  have hb := binary_boundary l hw hi hk hr hd hp hs
  obtain ⟨Y,hy,hn',hh⟩ := c.upper hr hd hb d hi
  have hu : Multi.space (Fin N) Z s ⊓ lowSpan Orbit T = Submodule.span ℚ {Y} :=
    hb.defect_one hab hy hn'
  rw [hu] at hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h0 : r ≠ 0 := fun h => he (by rw [h,zero_smul])
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)]
  exact hh

theorem binary_example {e : Fin 2 ≃ Row 0} (l : Model e B 8)
    (hw : ∀ v, Antitone v → (∑ j, v j) = 8 → l.size v = Two.mult 8 (v 1))
    (d : Data 8) (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = 8)
    {a b : ι} (hab : a ≠ b) : BoundedRatio Orbit 2 (Multi.space (Fin 8) Z s) := by
  have hi : Two.Interval 8 2 1 := by
    refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi he
      have h : i ≤ 4 := by omega
      interval_cases i <;> decide
    intro i hi
    interval_cases i
    decide
  have hb := binary_boundary l hw hi (by decide) hr hd hp hs
  apply (hb.criterion a (by simpa using hr a)).mpr
  exact fun V hv => (rank_upper l hw d hi (by decide) hr hd hp hs hab V hv).trans_eq
    rank_binary_example

end OsculatingCongruences.TwoFinite
