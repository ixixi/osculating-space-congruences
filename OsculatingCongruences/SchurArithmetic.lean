module
public import OsculatingCongruences.SchurConclusion
public import OsculatingCongruences.ArithmeticSmithChain

/-! Uniform integral bounds and the two minima on one fixed Smith diagonal. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Rect Jet.Multi Jet.Rate Jet.Uniform Representation Witness Filter Arithmetic
variable {n m N T K k : ℕ} {t : ℝ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {X : Matrix A B ℤ} {d : Row n → ℤ}

def Statistics (N T p : ℕ) (X : Matrix A B ℤ) (α : ShapeIndex n) :=
  let Y := power (Fin N) X
  let r := (F Orbit T Y).factorization p
  ratMat Y ∉ lowSpan Orbit T ∧
  (univ.filter fun x : Fin N → Row n => Descent.mass α x < r).card ≤ T ∧
  T < (univ.filter fun x : Fin N → Row n => Descent.mass α x ≤ r).card ∧
  IsLeast {z | ∃ a : Label (n+2) N, T < degree N a.rows ∧ cost α a.val = z}
    ((G (lowSpan Orbit T) Y).factorization p)

namespace SpechtTheorem

theorem smith_fixed (h : Decomposition X d) (hc : Chain d)
    (ht : ∃ a : Label (n+2) N, T < degree N a.rows) (p : ℕ) [Fact p.Prime] :
    Statistics N T p X (fun i => (d i).natAbs.factorization p) := by
  let m := SpechtTheorem.square n N
  have he (a : Label (n+2) N) : m.size a.val = degree N a.rows := by
    change (SpechtTheorem.data (n+2) N).extendSize a.val = _
    rw [(SpechtTheorem.data (n+2) N).extendSize_eq a,(SpechtTheorem.data (n+2) N).degree_eq (SpechtTheorem.dimensions (n+2) N)]
  obtain ⟨a,ha⟩ := ht
  have hm : ∃ v, Antitone v ∧ (∑ i,v i) = N ∧ T < m.size v :=
    ⟨a.val,a.property.1,a.property.2,by rw [he];exact ha⟩
  have hh := valuations h (hc.monotone h.nonzero p) hm
  have hc' (α : ShapeIndex n) : highCosts m T α =
      {z | ∃ a : Label (n+2) N, T < degree N a.rows ∧ cost α a.val = z} := by
    ext z
    constructor
    · rintro ⟨v,hv,hs,ht,hz⟩
      let a : Label (n+2) N := ⟨v,hv,hs⟩
      exact ⟨a,by rw [← he]; exact ht,hz⟩
    rintro ⟨b,hb,hz⟩
    exact ⟨_,b.property.1,b.property.2,by rw [he];exact hb,hz⟩
  unfold Valuations at hh
  rw [hc'] at hh
  exact hh

theorem smith (e : A ≃ Row n) (hx : (ratMat X).rank = Fintype.card A)
    (ht : ∃ a : Label (n+2) N, T < degree N a.rows) :
    ∃ d : Row n → ℤ, Chain d ∧ Nonempty (Decomposition X d) ∧
      (∀ δ : ℕ, (∃ R : Matrix B A ℤ, X*R = (δ:ℤ) • 1) ↔ (d (Fin.last (n+1))).natAbs ∣ δ) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], Statistics N T p X (fun i => (d i).natAbs.factorization p) := by
  obtain ⟨d,hc,⟨h⟩⟩ := chain_exists e hx
  exact ⟨d,hc,⟨h⟩,h.smith_denominator hc,SpechtTheorem.smith_fixed h hc ht⟩

open Real in
theorem gap (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ ρ < 1 ∧ θ = log (((n:ℝ)+1)*(1-ρ)/ρ) ∧ 0 < θ ∧
    t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ e : ℕ, |(e:ℝ) - gapCoeff n θ * log N| ≤ C ∧
      ExactGap n N (cutoffT t N) e := by
  obtain ⟨ρ,θ,h1,h2,h3,h4,h5,C,h⟩ := fixed_gap n ht ht'
  exact ⟨ρ,θ,h1,h2,h3,h4,h5,C,h.mono (fun N hN => hN (SpechtTheorem.square n N) (SpechtTheorem.square_hook n N))⟩

theorem no_bound (hn : 0 < n) (ht : 0 < t) (ht' : t < Real.log ((n+2:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, NoBound n N (cutoffT t N) :=
  (fixed_nonuniform hn ht ht').mono (fun N hN => hN (SpechtTheorem.square n N) (SpechtTheorem.square_hook n N))

end SpechtTheorem

variable [DecidableEq B]

def Integral (N T K : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] :=
  ∀ (M : Matrix A B ℤ) (R : Matrix B A ℤ) (δ : ℕ), 0 < δ → M*R = (δ:ℤ) • 1 →
    ∀ k, k ≤ K → ∀ Y : Matrix (Fin N → A) (Fin N → B) ℤ,
      ratMat Y ∈ jet (Fin N) (ratMat M) k → Y ≠ 0 →
      let f := F Orbit T Y
      let g := G (lowSpan Orbit T) Y
      ratMat Y ∉ lowSpan Orbit T ∧ content Y ∣ f ∧ f ∣ g ∧ g ∣ δ^N * content Y ∧
      g / f ∣ δ^N ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ¬p ∣ δ →
        f.factorization p = (content Y).factorization p ∧
        g.factorization p = (content Y).factorization p

theorem integral {e : A ≃ Row n} {l r : List (Height n)} {c : ℕ}
    (hg : Gap l r) (hp : Support (Fin N) T e c l r (Col n B))
    (hk : K ≤ l.length + r.length) : Integral N T K A B := by
  intro M R δ hδ hR k hl Y hY hn
  have hs := hl.trans hk
  obtain ⟨ho,hf,hg',hb⟩ := chain hg hp hs hδ hR hY hn
  rw [Fintype.card_fin] at hb
  exact ⟨ho,hf,hg',hb,by simpa using ratio_dvd hg hp hs hδ hR hY hn,
    fun _ _ h => good_prime h (content_pos hn) hf hg' hb⟩

theorem binary_integral (hi : Two.Interval N T m) : Integral N T (N-2*m) (Fin 2) B :=
  integral (by simp [Gap])
    (Binary.tail_support (Binary.realization N) hi.2.1 hi.2.2.1 (Equiv.refl (Row 0)))
    (by simp [Representation.free])

theorem SpechtTheorem.integral_design (d : Design n N t) :
    Integral N (cutoffT t N) d.K (Alphabet n) B := by
  have hb : Fintype.card (Alphabet n) ≤ Fintype.card (Col (n+1) B) := by
    rw [Fintype.card_congr (Rate.reindex n),Fintype.card_sum]
    exact Nat.le_add_right _ _
  have hs := support_many (SpechtTheorem.model (n := n+1) (Rate.reindex n) hb N) (SpechtTheorem.model_hook _ _ _) d
  exact integral d.full_gap hs (by simp only [List.length_cons]; have := d.size;omega)

theorem SpechtTheorem.uniform_integral
    {c : ℝ} (hc : c < Real.log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ Real.exp (N*c) →
      ∃ K, IsMaximum n N T K (degree N) ∧
        ∀ (B : Type) [Fintype B] [DecidableEq B], Integral N T K (Alphabet n) B ∧
          (Fintype.card (Alphabet n) ≤ Fintype.card B → Uniform.Complete N T K (Alphabet n) B) := by
  filter_upwards [thresholds hc,eventually_gt_atTop 0] with N h hn
  intro T ht he
  obtain ⟨t,rfl,⟨d⟩⟩ := h T ht he
  obtain ⟨hm,hc⟩ := SpechtTheorem.design d hn ht
  exact ⟨d.K,hm,fun B _ _ => ⟨SpechtTheorem.integral_design d,hc B⟩⟩

end OsculatingCongruences.Schur
