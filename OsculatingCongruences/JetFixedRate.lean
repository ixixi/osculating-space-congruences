module
public import OsculatingCongruences.Rate
public import OsculatingCongruences.JetAsymptotic

/-! Numerical certificates at fixed exponential rate, independent of the column alphabet. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate
open Real Filter Topology Many Witness Matrix Finset

variable {n N k : ℕ} {t : ℝ}

def first (n : ℕ) : Fin (n+3) := 0
def last (n : ℕ) : Fin (n+3) := Fin.last (n+2)
def second (n : ℕ) : Fin (n+3) := ⟨1,by omega⟩
def penult (n : ℕ) : Fin (n+3) := ⟨n+1,by omega⟩

/-- Assign counts to input words. The terminal letter occurs most often. -/
def frequencyOrder (n : ℕ) : Letter (Option (Fin n)) ≃ Fin (n+3) :=
  (Equiv.optionCongr ((Equiv.optionCongr (finSuccEquiv' 0).symm).trans
    (finSuccEquiv' 0).symm)).trans (finSuccEquiv' (last n)).symm

/-- Use the same first and last letters for the chart, the shear and all principal minors. -/
def reindex (n : ℕ) : Letter (Option (Fin n)) ≃ Fin (n+3) :=
  (frequencyOrder n).trans (Equiv.swap (first n) (last n))

theorem frequency_none (n : ℕ) : frequencyOrder n none = last n := by
  simp [frequencyOrder,-Equiv.optionCongr_symm,-Equiv.optionCongr_trans]

theorem frequency_terminal (n : ℕ) : frequencyOrder n (some none) = first n := by
  simp [frequencyOrder,-Equiv.optionCongr_symm,-Equiv.optionCongr_trans,first,last]

theorem reindex_none (n : ℕ) : reindex n none = first n := by
  simp [reindex,frequency_none]

theorem reindex_terminal (n : ℕ) : reindex n (some none) = last n := by
  simp [reindex,frequency_terminal]

theorem frequency_eq (n : ℕ) :
    frequencyOrder n = (reindex n).trans (Equiv.swap (first n) (last n)) := by
  ext i
  simp [reindex]

theorem hist_reindex (v : Fin (n+3) → ℕ) :
    ∃ w : Fin n → ℕ, histogram (v (first n)) (v (second n)) (v (last n)) w = v ∘ frequencyOrder n := by
  refine ⟨fun i => v (frequencyOrder n (some (some (some i)))),?_⟩
  funext j
  rcases j with _ | (_ | (_ | i))
  · simp [histogram,frequencyOrder,-Equiv.optionCongr_symm,-Equiv.optionCongr_trans]
  · simp [histogram,frequencyOrder,-Equiv.optionCongr_symm,-Equiv.optionCongr_trans,first,last]
  · simp [histogram,frequencyOrder,-Equiv.optionCongr_symm,-Equiv.optionCongr_trans,second,last,Fin.succAbove_last]
  · rfl

theorem reindex_mult (v : Fin (n+3) → ℕ) :
    Nat.multinomial univ (v ∘ frequencyOrder n) = Nat.multinomial univ v := by
  unfold Nat.multinomial
  simp only [Function.comp_apply]
  rw [(frequencyOrder n).sum_comp v]
  have := (frequencyOrder n).prod_comp (fun i => (v i).factorial)
  rw [this]

theorem high_iff {d f : ℕ} {v : Fin d → ℕ} (hf : 0 < f)
    (he : log f = score N v) : cutoffT t N < f ↔ (N:ℝ)*t < score N v := by
  rw [cutoffT,Nat.floor_lt (exp_pos _).le,← he]
  exact (lt_log_iff_exp_lt (by exact_mod_cast hf : (0:ℝ) < f)).symm

variable {u : ℕ → Fin (n+3) → ℕ} {r : Fin (n+3) → ℝ}

theorem eventual_count (ht : 0 < t)
    (ho : ∀ᶠ N in atTop, Optimal N (first n) (last n) t (u N))
    (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i)))
    (hp : ∀ i, 0 < r i)
    (hl : r (last n) < r (first n)) :
    ∀ᶠ N in atTop, cutoffT t N < Fintype.card
      (Weight (Option (Fin n)) (Fin N) (width (first n) (last n) (u N)+1)) := by
  have hc := part_tendsto (ho.mono (fun _ h => h.1)) hr
  obtain ⟨m,hm⟩ := exists_nat_gt (r (first n) / r (second n))
  have hm' := (div_lt_iff₀ (hp _)).mp hm
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := ((hc (first n)).add h1).eventually_lt ((hc (second n)).const_mul (m:ℝ))
    (by rwa [add_zero])
  have h3 := (hc (last n)).eventually_lt (hc (first n)) hl
  have h4 := (Shape.unscale (hc (second n)) (hp _)).eventually
    (eventually_ge_atTop ((144*m*m+1:ℕ) : ℝ))
  have h5 := (Shape.unscale (hc (last n)) (hp _)).eventually
    (eventually_ge_atTop ((144*m*m:ℕ) : ℝ))
  filter_upwards [ho,h2,h3,h4,h5,eventually_gt_atTop 0] with N hN hA hC hB hE hpos
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  field_simp at hA hC
  let v := part (u N)
  obtain ⟨w,hw⟩ := hist_reindex v
  have ha : v (first n)+1 ≤ m * v (second n) := by exact_mod_cast hA.le
  have hb : 144*m*m+1 ≤ v (second n) := by exact_mod_cast hB
  have he : 144*m*m ≤ v (last n) := by exact_mod_cast hE
  have hd : v (last n) ≤ v (first n) := by exact_mod_cast hC.le
  have hh : Interior (Fin N) (Fin n) (cutoffT t N) (width (first n) (last n) (u N)) := by
    refine ⟨v (first n),v (second n),v (last n),w,m,?_,?_,ha,by omega,he,?_⟩
    · simp only [← histogram_sum,hw,Function.comp_apply,(frequencyOrder n).sum_comp v,Fintype.card_fin]
      exact hN.1.total
    · exact (Nat.add_sub_of_le hd).symm
    · rw [hw,reindex_mult]
      exact hN.count ht
  exact hh.count

/-- All numerical data used in the many-letter argument. -/
structure Certificate (n N : ℕ) (t : ℝ) where
  s : Profile (n+3) N
  hp : s.p = first n
  hq : s.q = last n
  optimal : Optimal N (first n) (last n) t s.row
  maximal : Shape.Maximal (first n) (last n) s.row
  large : log (cutoffT t N) < score N s.row
  groups : (n+3)^2 * width (second n) (penult n) s.row ≤ width (first n) (last n) s.row
  words : cutoffT t N < Fintype.card
    (Weight (Option (Fin n)) (Fin N) (width (first n) (last n) s.row + 1))

theorem eventual_certificate (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N in atTop, Nonempty (Certificate n N t) := by
  have hp : (first n).val = 0 := rfl
  have hq : (last n).val+1 = n+3 := rfl
  obtain ⟨u,hu⟩ := exists_optimal hp hq ht ht'
  have ho := hu.mono fun _ h => h.1
  have hs := ho.mono fun _ h => h.1
  have hm := hu.mono fun _ h => h.2
  obtain ⟨r,hr,hpos,hl,hi,hmid⟩ := profile hp hq ht ht' ho
  have hlt := endpoints hp hq ht ht'
  have he : r (second n) = r (penult n) :=
    hmid _ _ (by simp [second,first]) (by simp [Fin.lt_def,second,last])
      (by simp [Fin.lt_def,first,penult]) (by simp [Fin.lt_def,last,penult])
  filter_upwards [hu,profiles hp hq hlt.ne hs hm hr hpos hl hi,
    group_count hs hr (hl _ hlt) he, eventual_count ht ho hr hpos (hl _ hlt)]
      with N hN hP hG hW
  obtain ⟨s,hs',hp',hq'⟩ := hP
  rw [← hs'] at hN hG hW
  exact ⟨⟨s,hp',hq',hN.1,hN.2,hN.1.large ht,hG,hW⟩⟩

namespace Certificate

variable (a : Certificate n N t)
def K := width (first n) (last n) a.s.row
def middle := width (second n) (penult n) a.s.row

variable {B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem groups_sufficient (F : Tests (Fin N) (Letter (Option (Fin n))) B (n+1))
    (hc : F.capacity = a.K) (hm : F.mid.length = a.middle) : F.gap := by
  have hg : (n+3)^2 * F.mid.length ≤ F.free.length + F.mid.length := by
    change _ ≤ F.capacity
    rw [hc,hm]
    exact a.groups
  unfold Tests.gap
  apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  rw [Nat.sub_mul,one_mul]
  exact Nat.sub_le_iff_le_add.mpr hg

theorem cutoff (F : Tests (Fin N) (Letter (Option (Fin n))) B (n+1))
    (hc : F.capacity = a.K) (hm : F.mid.length = a.middle)
    (hs : ∀ i, F.support i → a.s.occurs (F.split.width i))
    (S : SplitBlocks (Orbit (I := Fin N) (A := Letter (Option (Fin n))) (B := B)))
    (e : MinorExpansion (Fin N) (Option (Fin n)) (cutoffT t N) a.K)
    {M : Matrix (Letter (Option (Fin n))) B ℚ} (hr : M.rank = Fintype.card (Letter (Option (Fin n)))) :
    BoundedRatio Orbit (cutoffT t N) (jet (Fin N) M k) ↔ k ≤ a.K :=
  many_cutoff F hc (a.groups_sufficient F hc hm) a.s hs a.large S e.specialize a.words hr

theorem pure (F : Tests (Fin N) (Letter (Option (Fin n))) (Letter (Option (Fin n))) (n+1))
    (hc : F.capacity = a.K) (hm : F.mid.length = a.middle)
    (hs : ∀ i, F.support i → a.s.occurs (F.split.width i))
    (e : MinorExpansion (Fin N) (Option (Fin n)) (cutoffT t N) a.K) :
    ¬ BoundedRatio Orbit (cutoffT t N) (pureSpace (Option (Fin n)) (Fin N) a.K) :=
  pure_failure F (a.groups_sufficient F hc hm) (F.high_of_shape a.s hs a.large)
    e.split e.specialize a.words

end Certificate
end OsculatingCongruences.Jet.Rate
