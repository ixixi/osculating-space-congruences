module
public import OsculatingCongruences.SchurModel
public import OsculatingCongruences.BinaryConclusion
public import OsculatingCongruences.CriticalMinimum
public import OsculatingCongruences.ArithmeticApplied
public import OsculatingCongruences.AsymptoticRows
public import OsculatingCongruences.UniformArbitrary

/-! The final thresholds use no chosen blocks, probes, flags or numerical certificates. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Rect Jet.Rate Jet.Uniform Witness Filter Critical
variable {n N T K k : ℕ} {t : ℝ} {B : Type} [Fintype B] [DecidableEq B]

theorem max_congr {f g : (Fin (n+3) → ℕ) → ℕ} (h : IsMaximum n N T K f)
    (he : ∀ v, FullSize N v → f v = g v) : IsMaximum n N T K g := by
  obtain ⟨⟨v,hv,ht,hk⟩,hm⟩ := h
  exact ⟨⟨v,hv,(he v hv) ▸ ht,hk⟩,fun w hw h' => hm w hw (by rwa [he w hw])⟩

namespace SpechtTheorem

theorem obstruction (hN : 0 < N) (hT : 1 ≤ T) (hmax : IsMaximum n N T K (degree N))
    {M : Mat (Alphabet n) B} (hr : M.rank = Fintype.card (Alphabet n)) (hk : K < k) :
    (∃ V ∈ jet (Fin N) M (K+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) M k) := by
  have hb : Fintype.card (Alphabet n) ≤ Fintype.card B := hr ▸ rank_le_card_width M
  exact Mixed.maximum_obstruction (SpechtTheorem.model (n := n+1) (Rate.reindex n) hb N)
    (SpechtTheorem.model_hook _ _ _) (SpechtTheorem.factors n N) hN hT
    (max_congr hmax (fun v hv => (SpechtTheorem.formula v hv).symm))
    (fun j => (Binary.realization j).toCoordinates) hr hk

theorem design (d : Design n N t) (hN : 0 < N) (hT : 1 ≤ cutoffT t N) :
    IsMaximum n N (cutoffT t N) d.K (degree N) ∧
    ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Alphabet n) ≤ Fintype.card B →
      Uniform.Complete N (cutoffT t N) d.K (Alphabet n) B := by
  have hm := d.maximum (degree N) SpechtTheorem.hook
  refine ⟨hm,?_⟩
  intro B _ _ hb
  exact combine (fun _ _ _ _ => d.separate (SpechtTheorem.model (n := n+1) (Rate.reindex n) hb N)
    (SpechtTheorem.model_hook _ _ _)) (fun _ hr _ => SpechtTheorem.obstruction hN hT hm hr)

theorem uniform {c : ℝ} (hc : c < Real.log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ Real.exp (N*c) →
      ∃ K, IsMaximum n N T K (degree N) ∧
        ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Alphabet n) ≤ Fintype.card B →
          Uniform.Complete N T K (Alphabet n) B := by
  filter_upwards [thresholds hc,eventually_gt_atTop 0] with N h hn
  intro T ht he
  obtain ⟨t,rfl,⟨d⟩⟩ := h T ht he
  exact ⟨d.K,SpechtTheorem.design d hn ht⟩

def CriticalResult (n N T K : ℕ) (B : Type) [Fintype B] [DecidableEq B] :=
  Uniform.Complete N T K (Alphabet n) B ∧ PureMinimum n N T K B ∧
  ∀ (ι : Type) [Fintype ι] (Z : ι → Mat (Alphabet n) B) (s : ι → ℕ),
    (∀ i, (Z i).rank = Fintype.card (Alphabet n)) → Multi.Distinct Z →
    (∀ i, 0 < s i) → (∑ i, s i = K+2) → (∃ i j : ι, i ≠ j) →
    Classification (Fin N) Z s K T ∧
    (∀ V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T, V ≠ 0 →
      T < V.rank ∧ V.rank = shearRank (n+3) N (K+1))

theorem adjacent (a : Adjacent n N t) (hN : 0 < N) (hT : 1 ≤ cutoffT t N) :
    IsMaximum n N (cutoffT t N) a.main.K (degree N) ∧
    ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Alphabet n) ≤ Fintype.card B →
      CriticalResult n N (cutoffT t N) a.main.K B := by
  let d := positive a.main (by have := a.short;omega)
  obtain ⟨hm,hs⟩ := SpechtTheorem.design d hN hT
  refine ⟨hm,?_⟩
  intro B _ _ hb
  let m := SpechtTheorem.model (n := n+1) (Rate.reindex n) hb N
  have he : m.HookSizes := SpechtTheorem.model_hook _ _ _
  let S := (SpechtTheorem.factors n N).highest
  refine ⟨hs B hb,adjacent_minimum a m he S hb,?_⟩
  rintro ι _ Z s hr hd hp hsum ⟨i,j,hij⟩
  have hc := adjacent_classification a m he S hr hd hp hsum hij
  refine ⟨hc,fun V hv hn => ?_⟩
  have hz := hc.2.1.mp (show Multi.space (Fin N) Z s ⊓ lowSpan Orbit (cutoffT t N) ≠ ⊥ by
    intro h;rw [h,Submodule.mem_bot] at hv;exact hn hv)
  exact hc.large hz (fun j => (Binary.realization j).toCoordinates) hv hn a.main.words

open Topology in
theorem varying (ht : 0 < t) (ht' : t < Real.log ((n+3:ℕ):ℝ))
    {τ : ℕ → ℕ} (hτ : ∀ᶠ N in atTop, 1 ≤ τ N)
    (hl : Tendsto (fun N => Real.log (τ N)/N) atTop (𝓝 t)) :
    ∀ᶠ N : ℕ in atTop, ∃ K, IsMaximum n N (τ N) K (degree N) ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Alphabet n) ≤ Fintype.card B →
        CriticalResult n N (τ N) K B := by
  filter_upwards [adjacent_varying n ht ht' hl,hτ,eventually_gt_atTop 0] with N h hn hN
  obtain ⟨a⟩ := h
  have hc : cutoffT (Real.log (τ N)/N) N = τ N := by
    rw [cutoffT,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity),
      Real.exp_log (by exact_mod_cast hn : (0:ℝ) < τ N),Nat.floor_natCast]
  exact ⟨a.main.K,by simpa only [hc] using SpechtTheorem.adjacent a hN (by rwa [hc])⟩

theorem fixed (ht : 0 < t) (ht' : t < Real.log ((n+3:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ K, IsMaximum n N (cutoffT t N) K (degree N) ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Alphabet n) ≤ Fintype.card B →
        CriticalResult n N (cutoffT t N) K B := by
  filter_upwards [adjacent_eventually n ht ht',eventually_gt_atTop 0] with N h hn
  obtain ⟨a⟩ := h
  exact ⟨a.main.K,SpechtTheorem.adjacent a hn (Nat.floor_pos.mpr (Real.one_le_exp
    (by positivity)))⟩

end SpechtTheorem
end OsculatingCongruences.Schur
