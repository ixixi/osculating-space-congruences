module

public import OsculatingCongruences.BinaryRealization
public import OsculatingCongruences.TwoFiniteShear
public import OsculatingCongruences.CriticalExample
public import OsculatingCongruences.SchurModel

/-! Binary shear expansions at arbitrary thresholds, including a high label
away from a low central label. The construction uses the actual rational units. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Line
open Matrix Finset Polynomial Witness Many TwoFinite Critical

variable {N K T : ℕ}

/-- No hypothesis on the central block is needed. -/
def Width (N T K : ℕ) : Prop :=
  ∀ p : Two.Shape N, T < Two.mult N p.val → N - 2*p.val ≤ K

/-- The hypothesis with the manuscript's partition labels and hook formula. -/
theorem width_iff : Width N T K ↔
    ∀ a : Schur.Label 2 N, T < Schur.degree N a.rows → a.val 0 - a.val 1 ≤ K := by
  constructor
  · intro hw a ha
    rw [Schur.binary_degree] at ha
    have h1 := a.property.1 (show (0:Fin 2) ≤ 1 by decide)
    have h2 := a.property.2
    rw [Fin.sum_univ_two] at h2
    have h := hw ⟨a.val 1,by omega⟩ ha
    change N - 2 * a.val 1 ≤ K at h
    omega
  · intro hw p hp
    have := p.isLt
    let v : Fin 2 → ℕ := ![N-p.val,p.val]
    have hv : Antitone v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at *; omega
    have hs : ∑ i, v i = N := by rw [Fin.sum_univ_two]; change N-p.val+p.val = N; omega
    let a : Schur.Label 2 N := ⟨v,hv,hs⟩
    have h := hw a (by rw [Schur.binary_degree]; exact hp)
    change N-p.val-p.val ≤ K at h
    omega

theorem width_of_interval {m : ℕ} (hi : Two.Interval N T m) : Width N T (N-2*m) := by
  intro p hp
  have : m ≤ p.val := le_of_not_gt (fun h => hp.not_ge (hi.2.2.2 _ h))
  omega

abbrev Index (N : ℕ) :=
  Σ p : Two.Shape N, Two.Index N p × Two.Index N p

def words (N : ℕ) : Words Empty (Fin N) ≃ Two.Binary N :=
  (Equiv.refl (Fin N)).arrowCongr bij.symm

def unit (i : Index N) : Matrix (Words Empty (Fin N)) (Words Empty (Fin N)) ℚ :=
  ((realization N).unit i.1 i.2.1 i.2.2).submatrix (words N) (words N)

def weight (i : Index N) (z : ℚ) : ℚ :=
  (i.2.2.val.choose i.2.1.val : ℚ) * z ^ (i.2.2.val - i.2.1.val)

theorem fixed (i : Index N) : Fixed Orbit (unit i) := by
  rintro x y _ _ ⟨σ,rfl,rfl⟩
  exact (realization N).fixed _ _ _ _ _ _ _ ⟨σ,rfl,rfl⟩

theorem rank (i : Index N) : (unit i).rank = Two.mult N i.1.val := by
  rw [unit, Matrix.rank_submatrix, (realization N).unitRank]

theorem weight_eq (i : Index N) (z : ℚ) :
    weight i z = block (1 + z • J) i.1 i.2.1 i.2.2 := by
  simp [weight, block, det_fin_two, J, add_comm (C z), coeff_X_add_C_pow, mul_comm]

theorem reindex (z : ℚ) :
    power (Fin N) (centre Empty z) =
      (power (Fin N) (1 + z • J)).submatrix (words N) (words N) := by
  ext x y
  have h (a b : Letter Empty) :
      centre Empty z a b = (1 + z • J) (bij.symm a) (bij.symm b) := by
    obtain ⟨a,rfl⟩ := bij.surjective a
    obtain ⟨b,rfl⟩ := bij.surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    fin_cases a <;> fin_cases b <;> simp [centre,raise,bij,J]
  simp only [power, Matrix.of_apply, Matrix.submatrix_apply]
  refine prod_congr rfl fun i _ => ?_
  exact h (x i) (y i)

theorem assemble (z : ℚ) :
    power (Fin N) (centre Empty z) = ∑ i : Index N, weight i z • unit i := by
  rw [reindex, (realization N).powers, Two.assemble, Fintype.sum_sigma]
  ext x y
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    weight_eq, unit]

theorem pad {j : ℕ} (h : j ≤ K) :
    ∃ a b : Fin K → ℚ, ∀ z : ℚ, z^j = ∏ k, (a k + b k * z) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨fun i => if i.val < j then 0 else 1, fun i => if i.val < j then 1 else 0, ?_⟩
  intro z
  rw [Fin.prod_univ_add]
  simp

def expansion (hw : Width N T K) :
    Expansion Empty (Fin N) (lowSpan Orbit T) T K (Index N) where
  block := unit
  weight := weight
  expand z := (sample_power _ _ z).trans (assemble z)
  low i h := Submodule.subset_span ⟨fixed i, h⟩
  high i h := by
    rw [rank] at h
    have := hw i.1 h
    have hb := i.2.2.isLt
    obtain ⟨a,b,hab⟩ := pad (j := i.2.2.val - i.2.1.val) (K := K) (by omega)
    exact ⟨_,a,b,fun z => congrArg ((i.2.2.val.choose i.2.1.val : ℚ) * ·) (hab z)⟩

/-- The same finite family works at all rational arguments. -/
theorem line_of_width (hw : Width N T K) :
    ∃ (m : ℕ) (E : Fin m → Matrix (Words Empty (Fin N)) (Words Empty (Fin N)) ℚ)
        (w : Fin m → ℚ → ℚ),
      (∀ j, Fixed Orbit (E j)) ∧
      (∀ z : ℚ, power (Fin N) (centre Empty z) = ∑ j, w j z • E j) ∧
      ∀ j, T < (E j).rank → ∃ (c : ℚ) (x y : Fin K → ℚ),
        ∀ z : ℚ, w j z = c * ∏ i, (x i + y i * z) := by
  let f := (Fintype.equivFin (Index N)).symm
  refine ⟨_,fun j => unit (f j),fun j => weight (f j),fun j => fixed _,?_,?_⟩
  · intro z
    exact (assemble z).trans (f.sum_comp (fun i => weight i z • unit i)).symm
  · exact fun j => (expansion hw).high (f j)

/-- A finite high label without the central label. -/
theorem six :
    Width 6 5 2 ∧ (¬ ∃ m, Two.Interval 6 5 m) ∧
    Nonempty (Expansion Empty (Fin 6) (lowSpan Orbit 5) 5 2 (Index 6)) := by
  have hw : Width 6 5 2 := by unfold Width; decide
  refine ⟨hw,?_,⟨expansion hw⟩⟩
  rintro ⟨m,_,hm,h,_⟩
  exact (by decide : ¬ 5 < Two.mult 6 3) (h 3 (by omega) (by decide))

/-- This supplies the expansion and the binary coordinates in the shear
rank theorem directly from the width inequality. -/
theorem finite_shear {ι B : Type} [Fintype ι] [Fintype B] [DecidableEq B]
    {Z : ι → Mat (Letter Empty) B} {s : ι → ℕ} (h : Boundary (Fin N) Z s K T)
    (hz : Shear Z) (hk : K < N) (hw : Width N T K) {a b : ι} (hab : a ≠ b) :
    let L := Jet.Multi.space (Fin N) Z s ⊓ lowSpan Orbit T
    Module.finrank ℚ ↥L = 1 ∧ ∀ V ∈ L, V ≠ 0 → V.rank = shearRank 2 N (K+1) := by
  simpa using h.finite_shear hz (by simpa using hk) (expansion hw)
    (fun j => (realization j).toCoordinates) hab

end OsculatingCongruences.Binary.Line
