module
public import OsculatingCongruences.ArithmeticTransport

/-! Arithmetic specialization to a rectangular integral Smith decomposition. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset Descent

variable {A B I : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {n N T r δ : ℕ} {d : Row n → ℤ} {X : Matrix A B ℤ}

/-- A primitive row basis and a split surjection suffice. The diagonal
entries need not satisfy any divisibility conditions. -/
structure Decomposition (X : Matrix A B ℤ) (d : Row n → ℤ) where
  P : Matrix A (Row n) ℤ
  U : Matrix (Row n) A ℤ
  R : Matrix (Row n) B ℤ
  V : Matrix B (Row n) ℤ
  pu : P * U = 1
  up : U * P = 1
  rv : R * V = 1
  eq : X = P * diagonal d * R
  nonzero : ∀ i, d i ≠ 0

theorem Decomposition.left (h : Decomposition X d) : Through (diagonal d) X :=
  ⟨h.P,h.R,h.eq⟩

theorem Decomposition.right (h : Decomposition X d) : Through X (diagonal d) := by
  refine ⟨h.U,h.V,?_⟩
  simp only [h.eq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.up,one_mul,Matrix.mul_assoc,h.rv,mul_one]

theorem Decomposition.clears (h : Decomposition X d) (hd : ∀ i, d i ∣ (δ:ℤ)) :
    ∃ R : Matrix B A ℤ, X * R = (δ:ℤ) • 1 := by
  choose q hq using hd
  have he : diagonal d * diagonal q = (δ:ℤ) • (1 : Matrix (Row n) (Row n) ℤ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa using (hq i).symm
    simp [hij]
  refine ⟨h.V * diagonal q * h.U,?_⟩
  simp only [h.eq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (h.P * diagonal d),
    h.rv,Matrix.mul_one,Matrix.mul_assoc h.P,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h.pu]

/-- Both valuations, with word multiplicities retained by the two counts. -/
theorem smith_valuations {p : ℕ} [hp : Fact p.Prime] (h : Decomposition X d)
    {m : SquareModel n N} {a v : ShapeIndex n}
    (ha : Monotone a) (he : ∀ i, (d i).natAbs.factorization p = a i)
    (hl : (univ.filter fun x : Fin N → Row n => mass a x < r).card ≤ T)
    (hr : T < (univ.filter fun x : Fin N → Row n => mass a x ≤ r).card)
    (hv : Antitone v) (hs : (∑ i, v i) = N) (ht : T < m.size v)
    (hm : ∀ u, Antitone u → (∑ i, u i) = N → T < m.size u → cost a v ≤ cost a u) :
    ratMat (power (Fin N) X) ∉ lowSpan Orbit T ∧
    (F Orbit T (power (Fin N) X)).factorization p = r ∧
    (G (lowSpan Orbit T) (power (Fin N) X)).factorization p = cost a v := by
  obtain ⟨q,hq,hu⟩ := split_exponent h.nonzero p
  simp_rw [he] at hq
  obtain ⟨hf,hg⟩ := through_moduli (Fin N) T h.right h.left
  rw [hf,hg]
  exact ⟨fun hx => (envelope hv hs ht h.nonzero).1 (h.right.low hx),
    pure_precision hq hu hl hr,pure_cost ha hq hu hv hs ht hm⟩

end OsculatingCongruences.Arithmetic
