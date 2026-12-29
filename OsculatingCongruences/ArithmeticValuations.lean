module
public import OsculatingCongruences.ArithmeticBasis

/-! Order statistics and minima from the original hypotheses. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset Descent

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {n N T p : ℕ} {X : Matrix A B ℤ} {d : Row n → ℤ} {m : SquareModel n N}

theorem Decomposition.denominator (h : Decomposition X d) (δ : ℕ) :
    (∃ R : Matrix B A ℤ, X*R = (δ:ℤ) • 1) ↔
      (univ.lcm fun i => (d i).natAbs) ∣ δ := by
  constructor
  · rintro ⟨R,hR⟩
    have he : diagonal d * (h.R * R * h.P) = (δ:ℤ) • 1 := by
      have hz := congrArg (fun Y => h.U * Y * h.P) hR
      simp only [h.eq,← Matrix.mul_assoc,h.up,Matrix.one_mul,Matrix.mul_smul,
        Matrix.mul_one,Matrix.smul_mul] at hz
      simpa only [← Matrix.mul_assoc] using hz
    apply Finset.lcm_dvd
    intro i _
    rw [← Int.natAbs_natCast δ,Int.natAbs_dvd_natAbs]
    have hi := congrArg (fun M => M i i) he
    refine ⟨(h.R * R * h.P) i i,?_⟩
    simpa [diagonal_mul] using hi.symm
  · intro hd
    apply h.clears
    intro i
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact (Finset.dvd_lcm (mem_univ i)).trans hd

theorem good_prime [hp : Fact p.Prime] {δ c f g N : ℕ}
    (hδ : ¬p ∣ δ) (hc : 0 < c) (hf : c ∣ f) (hg : f ∣ g) (hb : g ∣ δ^N * c) :
    f.factorization p = c.factorization p ∧ g.factorization p = c.factorization p := by
  have hd : ¬p ∣ δ^N := fun h => hδ (hp.out.dvd_of_dvd_pow h)
  have hδ' : δ^N ≠ 0 := fun h => hd (by rw [h]; exact dvd_zero _)
  have hn := mul_ne_zero hδ' hc.ne'
  have hn' := ne_zero_of_dvd_ne_zero hn hb
  have hn'' := ne_zero_of_dvd_ne_zero hn' hg
  have h1 := (Nat.factorization_le_iff_dvd hc.ne' hn'').mpr hf p
  have h2 := (Nat.factorization_le_iff_dvd hn'' hn').mpr hg p
  have h3 := (Nat.factorization_le_iff_dvd hn' hn).mpr hb p
  rw [Nat.factorization_mul hδ' hc.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd,zero_add] at h3
  omega

theorem order_exists {D : Type} [Fintype D] (b : D → ℕ) (ht : T < Fintype.card D) :
    ∃ r, (univ.filter fun i => b i < r).card ≤ T ∧ T < (univ.filter fun i => b i ≤ r).card := by
  have hex : ∃ r, T < (univ.filter fun i => b i ≤ r).card := by
    refine ⟨∑ j, b j,?_⟩
    rw [filter_true_of_mem (fun i hi => single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hi),
      card_univ]
    exact ht
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  by_cases hz : Nat.find hex = 0
  · simp [hz]
  have h := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  rw [filter_congr (q := fun i => b i < Nat.find hex) (fun i _ => by omega),not_lt] at h
  exact h

def highCosts (m : SquareModel n N) (T : ℕ) (a : ShapeIndex n) : Set ℕ :=
  {s | ∃ v, Antitone v ∧ (∑ i, v i) = N ∧ T < m.size v ∧ cost a v = s}

def Valuations (m : SquareModel n N) (T p : ℕ) (X : Matrix A B ℤ) (a : ShapeIndex n) :=
  let Y := power (Fin N) X
  let r := (F Orbit T Y).factorization p
  ratMat Y ∉ lowSpan Orbit T ∧
  (univ.filter fun x : Fin N → Row n => mass a x < r).card ≤ T ∧
  T < (univ.filter fun x : Fin N → Row n => mass a x ≤ r).card ∧
  IsLeast (highCosts m T a) ((G (lowSpan Orbit T) Y).factorization p)

theorem valuations [Fact p.Prime] (h : Decomposition X d)
    (ha : Monotone (fun i => (d i).natAbs.factorization p))
    (ht : ∃ v, Antitone v ∧ (∑ i,v i) = N ∧ T < m.size v) :
    Valuations m T p X (fun i => (d i).natAbs.factorization p) := by
  classical
  let a (i) := (d i).natAbs.factorization p
  obtain ⟨u,hu,hs,hg⟩ := ht
  have hex : ∃ s, s ∈ highCosts m T a := ⟨_,u,hu,hs,hg,rfl⟩
  obtain ⟨v,hv,hsize,hv',hc⟩ := Nat.find_spec hex
  have hmin (w) (hw : Antitone w) (hsw : (∑ i,w i) = N) (htw : T < m.size w) :
      cost a v ≤ cost a w := hc.le.trans (Nat.find_min' hex ⟨w,hw,hsw,htw,rfl⟩)
  have ho := (envelope hv hsize hv' h.nonzero).1
  have hh := rank_gt_of_outside ((fixed_ratMat_iff _).mpr (power_fixed _ _)) ho
  obtain ⟨r,hl,hr⟩ := order_exists (fun x : Fin N → Row n => mass a x)
    (hh.trans_le (rank_le_card_height _))
  obtain ⟨hy,hf,hg'⟩ := smith_valuations (p := p) h ha (fun _ => rfl)
    hl hr hv hsize hv' hmin
  unfold Valuations
  dsimp only
  rw [hf,hg']
  exact ⟨hy,hl,hr,⟨v,hv,hsize,hv',rfl⟩,fun _ hw => hc.le.trans (Nat.find_min' hex hw)⟩

theorem full_valuations (e : A ≃ Row n) (hX : (ratMat X).rank = Fintype.card A)
    (p : ℕ) [Fact p.Prime] (ht : ∃ v, Antitone v ∧ (∑ i,v i) = N ∧ T < m.size v) :
    ∃ d : Row n → ℤ, Nonempty (Decomposition X d) ∧
      Monotone (fun i => (d i).natAbs.factorization p) ∧
      Valuations m T p X (fun i => (d i).natAbs.factorization p) := by
  obtain ⟨d,ha,⟨h⟩⟩ := decomposition_exists e hX p
  exact ⟨d,⟨h⟩,ha,valuations h ha ht⟩

end OsculatingCongruences.Arithmetic
