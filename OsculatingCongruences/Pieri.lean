module
public import OsculatingCongruences.PieriRules

/-! Construct the many-letter tests from graded representation data. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Pieri
open Rate Rect Chart Witness Matrix Finset

variable {n N : ℕ} {B : Type} {t : ℝ}

abbrev Alphabet (n : ℕ) := Many.Letter (Option (Fin n))
abbrev Blocks (n N : ℕ) (B : Type) [Fintype B] :=
  SplitBlocks (Orbit (I := Fin N) (A := Alphabet n) (B := Row (n+1) ⊕ B))

def chart (n : ℕ) (B : Type) := (standard (n+1) B).submatrix (reindex n) id

variable [Fintype B]

/-- A block coordinate of the degree-N word matrix, restricted to the chart. -/
def coordinate (s : Blocks n N B) (i : Fin s.count) (k : Fin (s.width i)) : P (n+1) B :=
  ∑ y, s.right i y k • ∑ x, s.left i k x • ∏ j : Fin N, chart n B (x j) (y j)

theorem evaluate (s : Blocks n N B) (i : Fin s.count) (k : Fin (s.width i))
    (y : Functional (Letter (n+1) B)) :
    y (coordinate s i k) =
      (s.left i * represent (Fin N) (chart n B) y * s.right i) k k := by
  simp only [coordinate,map_sum,map_smul,smul_eq_mul,Matrix.mul_apply,represent,of_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The remaining inputs are independent of the fixed rate, test shape and jet order.
The Cauchy condition is a polynomial span in each homogeneous type separately. -/
structure Data (n N : ℕ) (B : Type) [Fintype B] extends Rules n B where
  split : Blocks n N B
  label : Fin split.count → Weight n
  valid : ∀ i, FullSize N (label i)
  positive : ∀ i, 0 < split.width i
  dimension : ∀ i, Real.log (split.width i) = score N (label i)
  cauchy : ∀ v, (∑ i, v i) = N → space v ≤ Submodule.span ℚ
    {p | ∃ i, part (label i) = v ∧ p = coordinate split i ⟨0,positive i⟩}

variable (d : Data n N B) (a : Certificate n N t)

def Data.support (i : Fin d.split.count) :=
  Reach (base a) (short a) (long a) (part (d.label i))

def Data.atom (i : Fin d.split.count) :=
  coordinate d.split i ⟨0,d.positive i⟩

def Data.accepted : Submodule ℚ (P (n+1) B) :=
  Submodule.span ℚ {p | ∃ i, d.support a i ∧ p = d.atom i}

theorem Data.span :
    d.reached (base a) (short a) (long a) ≤ d.accepted a := by
  apply Submodule.span_le.mpr
  rintro p ⟨v,hv,hp⟩
  refine Submodule.span_le.mpr ?_ (d.cauchy v (hv.size a) hp)
  rintro q ⟨i,hi,hq⟩
  refine Submodule.subset_span ⟨i,?_,hq⟩
  unfold support
  rwa [hi]

theorem Data.linear {p : P (n+1) B} (h : p ∈ d.accepted a) :
    ∃ w : Fin d.split.count → ℚ,
      (∀ i, w i ≠ 0 → d.support a i) ∧ p = ∑ i, w i • d.atom i := by
  unfold accepted at h
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    refine ⟨fun j => if j = i then 1 else 0,?_,by simp [ite_smul]⟩
    intro j hj
    by_cases he : j = i
    · rwa [he]
    · simp [he] at hj
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨u,hu,rfl⟩ := hp
    obtain ⟨v,hv,rfl⟩ := hq
    refine ⟨fun i => u i + v i,fun i hi => ?_,by simp [add_smul,sum_add_distrib]⟩
    by_cases h : u i = 0
    · exact hv i (by simpa [h] using hi)
    · exact hu i h
  | smul r x _ hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    refine ⟨fun i => r * u i,fun i hi => hu i (right_ne_zero_of_mul hi),?_⟩
    simp only [Finset.smul_sum,mul_smul]

def Data.coeff (w : Fin d.split.count → ℚ) (i : Fin d.split.count) :
    Matrix (Fin (d.split.width i)) (Fin (d.split.width i)) ℚ :=
  Matrix.single ⟨0,d.positive i⟩ ⟨0,d.positive i⟩ (w i)

theorem Data.pairing (w : Fin d.split.count → ℚ)
    (y : Functional (Letter (n+1) B)) :
    y (∑ i, w i • d.atom i) = ∑ i, pairingBlock (d.coeff w i)
      (d.split.left i * represent (Fin N) (chart n B) y * d.split.right i) := by
  simp [map_sum,atom,evaluate,pairingBlock,coeff,Matrix.single_apply,ite_mul,ite_and]

/-- The same coefficients work for every chart functional, of any order. -/
theorem Data.expand {p : P (n+1) B} (hp : (frame B (full a) (free a) (mid a)).Test p) :
    ∃ w : (i : Fin d.split.count) → Matrix (Fin (d.split.width i)) (Fin (d.split.width i)) ℚ,
      (∀ i, w i ≠ 0 → d.support a i) ∧
      ∀ y : Functional (Letter (n+1) B),
        y p = ∑ i, pairingBlock (w i)
          (d.split.left i * represent (Fin N) (chart n B) y * d.split.right i) := by
  obtain ⟨w,hw,rfl⟩ := d.linear a (d.span a (d.toRules.tests a hp))
  refine ⟨d.coeff w,fun i hi => hw i ?_,d.pairing w⟩
  intro hz
  exact hi (by simp [coeff,hz])

def Data.tests : Tests (Fin N) (Alphabet n) B (n+1) where
  rows := reindex n
  c := full a
  free := free a
  mid := mid a
  split := d.split
  support := d.support a
  expand p hp := by
    obtain ⟨w,hw,h⟩ := d.expand a hp
    exact ⟨w,hw,fun y _ => h y⟩

theorem Data.capacity : (d.tests a).capacity = a.K := by
  change (free a).length + (mid a).length = a.K
  rw [Pieri.middle,Pieri.capacity]

theorem Data.middle : (d.tests a).mid.length = a.middle := Pieri.middle a

theorem Data.supported :
    ∀ i, (d.tests a).support i → a.s.occurs ((d.tests a).split.width i) := by
  intro i hi
  exact Reach.occurs a (d.valid i) (d.positive i) (d.dimension i) hi

end OsculatingCongruences.Jet.Pieri
