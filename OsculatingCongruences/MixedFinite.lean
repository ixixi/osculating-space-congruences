module

public import OsculatingCongruences.MixedTheorem

/-! Finite obstruction for any nonempty high set, including binary alphabets. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Mixed
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Many Rate Representation

variable {n N T K k i : ℕ} {B : Type} [Fintype B]

theorem maximum_obstruction {r : Alphabet n ≃ Row (n+1)} (m : Model r B N)
    (hm : m.HookSizes) (H : SimpleFactors n N) (hN : 0 < N) (hT : 1 ≤ T)
    (hmax : IsMaximum n N T K (fun v => m.size (part v)))
    (e : ∀ u, Two.Coordinates u) {M : Mat (Alphabet n) B}
    (hr : M.rank = Fintype.card (Alphabet n)) (hk : K < k) :
    (∃ V ∈ jet (Fin N) M (K+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) M k) := by
  apply finite_obstruction H hT _ hm hmax e hr _ hk
  obtain ⟨v,hv,ht,_⟩ := hmax.1
  let t := Real.log T / N
  have h0 : (0:ℝ) < T := by exact_mod_cast hT
  have he : cutoffT t N = T := by
    rw [cutoffT,show t = _ from rfl,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity),
      Real.exp_log h0,Nat.floor_natCast]
  rw [← he]
  have hp := hm v hv
  exact high_outside m hm hv ((high_iff hp.1 hp.2).mp (he ▸ ht)) hr

open Jet.Multi in
theorem first_binary_support {r : Fin 2 ≃ Row 0} (m : Model r B N)
    (hd : ∀ v, Antitone v → (∑ j, v j) = N → m.size v = Two.mult N (v 1))
    (hi : 2*i ≤ N) (ht : T < Two.mult N i) :
    Multi.Support (Fin N) T r i [] (List.replicate (N-2*i) 0) B := by
  intro p hp
  obtain ⟨V,F,q,w,hq,hw,rfl⟩ := hp
  cases hw
  rw [mul_one,mul_comm]
  let v : ShapeIndex 0 := fun j => boxes (List.replicate (N-2*i) 0) j + i
  have hs : Seed r B F v (q * major r V ^ i) := Seed.mul (seed_shared hq) (seed_power V i)
  have ha := seed_anti hs
  have h0 : v 0 = N-2*i+i := by simp [v,boxes]
  have h1 : v 1 = i := by simp [v,boxes]
  have he : (∑ j, v j) = N := by rw [Fin.sum_univ_two,h0,h1];omega
  apply valid_seed m ha he (by rwa [hd v ha he,h1])
  exact Submodule.subset_span ⟨F,hs⟩

theorem binary_obstruction {r : Fin 2 ≃ Row 0} (m : Model r B N)
    (hd : ∀ v, Antitone v → (∑ j, v j) = N → m.size v = Two.mult N (v 1))
    (hT : 1 ≤ T) (hi : 2*i ≤ N) (ht : T < Two.mult N i)
    (hl : ∀ j, j < i → Two.mult N j ≤ T)
    (e : Two.Coordinates N) (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    {M : Mat (Fin 2) B} (hr : M.rank = 2) (hk : N-2*i < k) :
    (∃ V ∈ jet (Fin N) M (N-2*i+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) M k) := by
  have hp : 0 < i := Nat.pos_of_ne_zero (fun h => (by
    rw [h,Two.mult] at ht
    omega))
  have hr' : M.rank = Fintype.card (Fin 2) := by simpa using hr
  have ho := outside (first_binary_support m hd hi ht) hr'
  have h := binary_witness e hf hp hi ht hl
  exact ⟨transport hr' h le_rfl,Witness.unbounded hr' ho (Descent.localSpan _ _ _ _) h hk⟩

end OsculatingCongruences.Mixed
