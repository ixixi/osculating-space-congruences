module

public import OsculatingCongruences.JetCutoff
public import OsculatingCongruences.ManyGrowth

/-! Specialization of coordinate minors to the line of centres. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Witness
open Matrix Many Finset

variable {I D E B : Type} [DecidableEq D] {K T n N k : ℕ}

theorem centre_det [Fintype D] (z : ℚ) : (centre D z).det = 1 := by
  let M := (1 : Matrix (Letter D) (Letter D) ℚ)
  have he : centre D z = M.updateRow none (M none + z • M (some none)) := by
    ext i j
    rw [Matrix.updateRow_apply]
    by_cases hi : i = none
    · subst i
      simp [centre, raise, M, Matrix.one_apply, eq_comm]
    simp [centre, raise, M, hi]
  rw [he, Matrix.det_updateRow_add_smul_self M (by simp), Matrix.det_one]

/-- No invertibility of the minor at the identity is required. -/
theorem centre_minor {r : ℕ} (a b : Fin r → Letter D) (ha : Function.Injective a) :
    ∃ x y : ℚ, ∀ z : ℚ, ((centre D z).submatrix a b).det = x + y*z := by
  let S := (1 : Matrix (Letter D) (Letter D) ℚ).submatrix a b
  by_cases h : ∃ i, a i = none
  · obtain ⟨i,hi⟩ := h
    let v := fun j => if b j = some none then (1 : ℚ) else 0
    have he (z : ℚ) : (centre D z).submatrix a b = S.updateRow i (S i + z • v) := by
      ext j l
      rw [Matrix.updateRow_apply]
      by_cases hj : j = i
      · subst j
        simp [S,v,centre,raise,hi]
        rw [hi]
      have hne : a j ≠ none := fun eq => hj (ha (eq.trans hi.symm))
      simp [S,centre,raise,hj,hne]
    exact ⟨S.det,(S.updateRow i v).det,fun z => by
      rw [he,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,mul_comm]⟩
  push Not at h
  have he (z : ℚ) : (centre D z).submatrix a b = S := by
    ext i j
    simp [centre,raise,S,h i]
  exact ⟨S.det,0,fun z => by rw [he,zero_mul,add_zero]⟩

variable [Fintype D] [Fintype I] [DecidableEq I]

/-- Data on arbitrary square matrices, before restriction to any curve.
The index a labels a simple summand and an entry of its multiplicity block.
For entries with large simple dimension, the coordinate functions are
expanded in products of minors. An empty minor pads a shorter product. -/
structure MinorExpansion (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (T K : ℕ) where
  split : SplitBlocks (Orbit (I := I) (A := Letter D) (B := Letter D))
  positive : ∀ a, 0 < split.width a
  terms : Fin split.count → ℕ
  coeff : (a : Fin split.count) → Fin (terms a) → Matrix (Letter D) (Letter D) ℚ → ℚ
  entries : ∀ a X, split.left a * power I X * split.right a =
    (∑ j, coeff a j X) • (1 : Matrix (Fin (split.width a)) (Fin (split.width a)) ℚ)
  minors : ∀ a, T < split.width a → ∀ j, ∃ (c : ℚ) (q : ℕ) (r : Fin K → ℕ)
    (s t : ∀ i, Fin (r i) → Letter D), (∀ i, Function.Injective (s i)) ∧
    ∀ X, coeff a j X = c * X.det ^ q * ∏ i, (X.submatrix (s i) (t i)).det

namespace MinorExpansion

variable (e : MinorExpansion I D T K)

theorem reconstruct (X : Matrix (Letter D) (Letter D) ℚ) :
    power I X = ∑ a, ∑ j, e.coeff a j X • e.split.unit a := by
  obtain ⟨c,h⟩ := e.split.expand (power I X) (power_fixed I X)
  rw [h]
  refine sum_congr rfl fun a _ => ?_
  have he := e.entries a X
  rw [h, e.split.extractRational] at he
  let i : Fin (e.split.width a) := ⟨0,e.positive a⟩
  have hci : c a = ∑ j, e.coeff a j X := by
    simpa using congrArg (fun M => M i i) he
  rw [hci, sum_smul]

theorem affine (a : Fin e.split.count) (ha : T < e.split.width a) (j : Fin (e.terms a)) :
    ∃ (c : ℚ) (x y : Fin K → ℚ), ∀ z : ℚ,
      e.coeff a j (centre D z) = c * ∏ i, (x i + y i * z) := by
  obtain ⟨c,q,r,s,t,hi,h⟩ := e.minors a ha j
  choose x y hxy using fun i => centre_minor (s i) (t i) (hi i)
  refine ⟨c,x,y,fun z => ?_⟩
  rw [h, centre_det, one_pow, mul_one]
  simp_rw [hxy]

def specialize : Expansion D I (lowSpan Orbit T) T K (Σ a, Fin (e.terms a)) where
  block j := e.split.unit j.1
  weight j z := e.coeff j.1 j.2 (centre D z)
  expand z := by
    rw [sample_power, e.reconstruct, Fintype.sum_sigma]
  low j h := Submodule.subset_span ⟨e.split.fixed _,h⟩
  high j h := e.affine _ (h.trans_le (e.split.rank_unit_le _)) _

end MinorExpansion

variable [Fintype E] [DecidableEq E]

/-- A finite profile certifying the required weight count. -/
structure Interior (I E : Type) [Fintype I] [Fintype E] [DecidableEq E] (T K : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  p : E → ℕ
  M : ℕ
  total : a+b+c + ∑ i, p i = Fintype.card I
  width : a = c+K
  loss : a+1 ≤ M*b
  middle : 144*M*M ≤ b-1
  edge : 144*M*M ≤ c
  large : T < Nat.multinomial univ (histogram a b c p)

theorem Interior.count (h : Interior I E T K) :
    T < Fintype.card (Weight (Option E) I (K+1)) :=
  h.large.trans_le (word_bound h.p h.total h.width h.loss h.middle h.edge)

theorem many_cutoff_of_profile [Fintype B] [DecidableEq B]
    (F : Jet.Tests I (Letter (Option E)) B n) (hc : F.capacity = K) (hg : F.gap)
    (s : Jet.Profile (n+2) N)
    (hs : ∀ a, F.support a → s.occurs (F.split.width a))
    (ht : Real.log T < Real.log N.factorial + Jet.Hook.logHook (Jet.pairs (n+2)) s.row)
    (S : SplitBlocks (Orbit (I := I) (A := Letter (Option E)) (B := B)))
    (e : MinorExpansion I (Option E) T K) (h : Interior I E T K)
    {M : Matrix (Letter (Option E)) B ℚ} (hr : M.rank = Fintype.card (Letter (Option E))) :
    BoundedRatio Orbit T (jet I M k) ↔ k ≤ K :=
  Jet.many_cutoff F hc hg s hs ht S e.specialize h.count hr

theorem pure_failure_of_profile
    (F : Jet.Tests I (Letter (Option E)) (Letter (Option E)) n)
    (hg : F.gap) (ht : F.high T)
    (e : MinorExpansion I (Option E) T K) (h : Interior I E T K) :
    ¬ BoundedRatio Orbit T (pureSpace (Option E) I K) :=
  Jet.pure_failure F hg ht e.split e.specialize h.count

end OsculatingCongruences.Witness
