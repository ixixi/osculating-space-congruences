module

public import OsculatingCongruences.CriticalClassification
public import OsculatingCongruences.UniformNeighbor

/-! Classification for all critical multiplicities at a fixed positive rate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Many Rate Uniform Representation Filter

variable {n N : ℕ} {t : ℝ} {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι]
  {e : Alphabet n ≃ Row (n+1)} {Z : ι → Mat (Alphabet n) B} {s : ι → ℕ}

theorem width_lt (a : Adjacent n N t) : a.main.K < N := by
  have h : part a.main.s.row (first n) ≤ N := (single_le_sum (f := part a.main.s.row)
    (fun _ _ => Nat.zero_le _) (mem_univ (first n))).trans_eq a.main.optimal.1.total
  have hl := a.full
  unfold Pieri.full at hl
  have hh := part_anti a.main.optimal.1.1 (Fin.le_last (first n))
  change part a.main.s.row (last n) ≤ part a.main.s.row (first n) at hh
  unfold Certificate.K width
  omega

theorem adjacent_classification (a : Adjacent n N t) (m : Model e B N)
    (he : m.HookSizes) (H : Highest n N)
    (hr : ∀ i, (Z i).rank = Fintype.card (Alphabet n)) (hd : Multi.Distinct Z)
    (hpos : ∀ i, 0 < s i) (hs : ∑ i, s i = a.main.K+2)
    {i j : ι} (hij : i ≠ j) :
    Classification (Fin N) Z s a.main.K (cutoffT t N) := by
  let d := positive a.main (by have := a.short; omega)
  have hp := a.supports m he
  have hf : 0 :: d.tail = Pieri.free a.main := by
    simp only [d,positive,Design.tail,freeCols,Pieri.free]
    rw [← List.cons_append,← List.replicate_succ,
      Nat.sub_add_cancel (show 1 ≤ Pieri.short a.main by have := a.short; omega)]
  have h := boundary_of_support hr hd hpos hs d.size d.gap (hf.symm ▸ hp)
  refine h.classify (H.specialize a.main).specialize
    (a.main.words.trans_le (term_rank _ _ _)) hr hij ?_
  obtain ⟨alt,_,_,hμ⟩ := a.alternative m he
  have hg : Multi.Gap (Pieri.free a.main) (Pieri.mid a.main) := by
    rw [← hf]
    exact d.full_gap
  have hk := Pieri.capacity a.main
  rw [← Pieri.middle,Pieri.free,List.length_append,List.length_replicate,
    List.length_replicate] at hk
  exact h.force hr hd hij hp hμ (by have := a.enough;omega) (by have := a.long;omega)
    a.full a.two_column hk hg (by simpa using width_lt a)

theorem fixed_classification (n : ℕ) (ht : 0 < t) (ht' : t < Real.log ((n+3:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ a : Certificate n N t,
      ∀ {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι]
        {e : Alphabet n ≃ Row (n+1)} (m : Model e B N), m.HookSizes → Highest n N →
        ∀ (Z : ι → Mat (Alphabet n) B) (s : ι → ℕ),
          (∀ i, (Z i).rank = Fintype.card (Alphabet n)) → Multi.Distinct Z →
          (∀ i, 0 < s i) → (∑ i, s i = a.K+2) → (∃ i j : ι, i ≠ j) →
          Classification (Fin N) Z s a.K (cutoffT t N) := by
  filter_upwards [adjacent_eventually n ht ht'] with N h
  obtain ⟨a⟩ := h
  refine ⟨a.main,?_⟩
  rintro B ι _ _ _ e m he H Z s hr hd hpos hs ⟨i,j,hij⟩
  exact adjacent_classification a m he H hr hd hpos hs hij

open Topology in
theorem varying_classification (n : ℕ) (ht : 0 < t) (ht' : t < Real.log ((n+3:ℕ):ℝ))
    {T : ℕ → ℕ} (hT : ∀ᶠ N in atTop, 1 ≤ T N)
    (hl : Tendsto (fun N => Real.log (T N)/N) atTop (𝓝 t)) :
    ∀ᶠ N : ℕ in atTop, ∃ a : Certificate n N (Real.log (T N)/N),
      ∀ {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι]
        {e : Alphabet n ≃ Row (n+1)} (m : Model e B N), m.HookSizes → Highest n N →
        ∀ (Z : ι → Mat (Alphabet n) B) (s : ι → ℕ),
          (∀ i, (Z i).rank = Fintype.card (Alphabet n)) → Multi.Distinct Z →
          (∀ i, 0 < s i) → (∑ i, s i = a.K+2) → (∃ i j : ι, i ≠ j) →
          Classification (Fin N) Z s a.K (T N) := by
  filter_upwards [adjacent_varying n ht ht' hl,hT,eventually_gt_atTop 0] with N h hn hN
  obtain ⟨a⟩ := h
  refine ⟨a.main,?_⟩
  rintro B ι _ _ _ e m he H Z s hr hd hpos hs ⟨i,j,hij⟩
  have hc : cutoffT (Real.log (T N)/N) N = T N := by
    rw [cutoffT,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity),
      Real.exp_log (by exact_mod_cast hn : (0:ℝ) < T N),Nat.floor_natCast]
  simpa only [hc] using adjacent_classification a m he H hr hd hpos hs hij

end OsculatingCongruences.Critical
