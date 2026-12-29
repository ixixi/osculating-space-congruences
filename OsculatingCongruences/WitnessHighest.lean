module

public import OsculatingCongruences.WitnessTranslate
public import OsculatingCongruences.JetWidth

/-! Specialize general highest-weight coefficients at a fixed rate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Witness

open Jet Jet.Rate Matrix Translate Finset Many

variable {n N k : ℕ} {t : ℝ}

abbrev Alphabet (n : ℕ) := Letter (Option (Fin n))

/-- Height of a column after removing the full columns of the partition. -/
def height (u : Fin (n+3) → ℕ) (j : Fin (width (first n) (last n) u)) :=
  #(univ.filter (fun i => part u (last n) + j.val < part u i))

theorem height_le (u : Fin (n+3) → ℕ) (j : Fin (width (first n) (last n) u)) :
    height u j ≤ n+3 := by
  simpa [height] using card_filter_le (univ : Finset (Fin (n+3)))
    (fun i => part u (last n) + j.val < part u i)

def initialRows (u : Fin (n+3) → ℕ) (j : Fin (width (first n) (last n) u))
    (i : Fin (height u j)) : Alphabet n :=
  (reindex n).symm (Fin.castLE (height_le u j) i)

/-- A translate of the product of principal minors indexed by all columns. -/
def highestProduct (u : Fin (n+3) → ℕ) (P Q X : Square (Alphabet n)) : ℚ :=
  (P * X * Q).det ^ part u (last n) *
    ∏ j, ((P * X * Q).submatrix (initialRows u j) (initialRows u j)).det

/-- Representation data independent of the threshold and the jet order.
The spanning condition is an identity of functions on all rational matrices. -/
structure Highest (n N : ℕ) where
  split : WordSplit (Fin N) (Option (Fin n))
  positive : ∀ a, 0 < split.width a
  shape : Fin split.count → Fin (n+3) → ℕ
  size : ∀ a, FullSize N (shape a)
  hook : ∀ a, Real.log (split.width a) = score N (shape a)
  generated : ∀ a, component split positive a ∈ Submodule.span ℚ
    {f | ∃ P Q, f = highestProduct (shape a) P Q}

namespace Highest

variable (h : Highest n N) (a : Certificate n N t)

theorem width_le (b : Fin h.split.count) (hb : cutoffT t N < h.split.width b) :
    width (first n) (last n) (h.shape b) ≤ a.K :=
  a.bound (h.size b) ((high_iff (h.positive b) (h.hook b)).mp hb)

theorem generated_high (b : Fin h.split.count) (hb : cutoffT t N < h.split.width b) :
    component h.split h.positive b ∈ space (Alphabet n) a.K := by
  suffices Submodule.span ℚ {f | ∃ P Q, f = highestProduct (h.shape b) P Q} ≤
      space (Alphabet n) a.K from this (h.generated b)
  apply Submodule.span_le.mpr
  rintro _ ⟨P,Q,rfl⟩
  exact translate P Q _ _ _ _ (h.width_le a b hb)

def specialize : MinorExpansion (Fin N) (Option (Fin n)) (cutoffT t N) a.K :=
  MinorExpansion.ofSpan h.split h.positive (h.generated_high a)

variable {B : Type} [Fintype B] [DecidableEq B]

include h in
theorem cutoff (F : Tests (Fin N) (Alphabet n) B (n+1))
    (hc : F.capacity = a.K) (hm : F.mid.length = a.middle)
    (hs : ∀ i, F.support i → a.s.occurs (F.split.width i))
    (S : SplitBlocks (Orbit (I := Fin N) (A := Alphabet n) (B := B)))
    {M : Matrix (Alphabet n) B ℚ} (hr : M.rank = Fintype.card (Alphabet n)) :
    BoundedRatio Orbit (cutoffT t N) (jet (Fin N) M k) ↔ k ≤ a.K :=
  a.cutoff F hc hm hs S (h.specialize a) hr

include h in
theorem pure (F : Tests (Fin N) (Alphabet n) (Alphabet n) (n+1))
    (hc : F.capacity = a.K) (hm : F.mid.length = a.middle)
    (hs : ∀ i, F.support i → a.s.occurs (F.split.width i)) :
    ¬ BoundedRatio Orbit (cutoffT t N) (pureSpace (Option (Fin n)) (Fin N) a.K) :=
  a.pure F hc hm hs (h.specialize a)

end Highest
theorem initialRows_injective (u : Fin (n+3) → ℕ)
    (j : Fin (width (first n) (last n) u)) : Function.Injective (initialRows u j) :=
  (reindex n).symm.injective.comp (Fin.castLE_injective _)

theorem highest_one (u : Fin (n+3) → ℕ) : highestProduct u 1 1 1 = 1 := by
  simp only [highestProduct,one_mul,det_one,one_pow]
  exact prod_eq_one fun i _ => by rw [submatrix_one _ (initialRows_injective u i),det_one]

abbrev CoeffSpace (n : ℕ) := Submodule ℚ (Square (Alphabet n) → ℚ)

def shift (U V : Square (Alphabet n)) :
    (Square (Alphabet n) → ℚ) →ₗ[ℚ] (Square (Alphabet n) → ℚ) where
  toFun f X := f (U * X * V)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Stable (C : CoeffSpace n) : Prop :=
  ∀ U V, IsUnit U → IsUnit V → ∀ f ∈ C, shift U V f ∈ C

def translates (u : Fin (n+3) → ℕ) : CoeffSpace n :=
  Submodule.span ℚ {f | ∃ P Q, f = highestProduct u P Q}

theorem translates_stable (u : Fin (n+3) → ℕ) : Stable (translates u) := by
  intro U V _ _ f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨P,Q,rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨P * U,V * Q,?_⟩
    funext X
    change highestProduct u P Q (U * X * V) = highestProduct u (P * U) (V * Q) X
    simp only [highestProduct, Matrix.mul_assoc]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul r f _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- Standard input for each matrix coefficient space under left and right translation. -/
structure SimpleFactors (n N : ℕ) where
  split : WordSplit (Fin N) (Option (Fin n))
  positive : ∀ a, 0 < split.width a
  shape : Fin split.count → Fin (n+3) → ℕ
  size : ∀ a, FullSize N (shape a)
  hook : ∀ a, Real.log (split.width a) = score N (shape a)
  family : Fin split.count → CoeffSpace n
  entry : ∀ a, component split positive a ∈ family a
  seed : ∀ a, highestProduct (shape a) 1 1 ∈ family a
  stable : ∀ a, Stable (family a)
  simple : ∀ a, ∀ W ≤ family a, Stable W → W ≠ ⊥ → family a ≤ W

namespace SimpleFactors

variable (e : SimpleFactors n N)

theorem generated (a : Fin e.split.count) : e.family a ≤ translates (e.shape a) := by
  let W := e.family a ⊓ translates (e.shape a)
  have hs : Stable W := by
    intro U V hu hv f hf
    exact ⟨e.stable a _ _ hu hv _ hf.1,translates_stable _ _ _ hu hv _ hf.2⟩
  have h : highestProduct (e.shape a) 1 1 ∈ W :=
    ⟨e.seed a,Submodule.subset_span ⟨1,1,rfl⟩⟩
  have hne : W ≠ ⊥ := by
    intro hw
    rw [hw,Submodule.mem_bot] at h
    have he := congrFun h 1
    rw [highest_one,Pi.zero_apply] at he
    exact one_ne_zero he
  exact (e.simple a W inf_le_left hs hne).trans inf_le_right

def highest : Highest n N where
  split := e.split
  positive := e.positive
  shape := e.shape
  size := e.size
  hook := e.hook
  generated a := e.generated a (e.entry a)

end SimpleFactors
end OsculatingCongruences.Witness
