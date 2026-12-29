module
public import OsculatingCongruences.PieriColumns

/-! Counts for the two vertical-strip rules, before projecting to a dimension estimate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Pieri
open Rate Finset

variable {n N A B : ℕ} {t : ℝ} {u v : Weight n}

def single (v : Weight n) (j i : Fin (n+3)) := v i + if i = j then 1 else 0
def except (v : Weight n) (j i : Fin (n+3)) := v i + if i = j then 0 else 1

/-- The two counts record the chosen row and the omitted row, respectively. -/
def Reach (u : Weight n) (A B : ℕ) (v : Weight n) : Prop :=
  ∃ a b : Weight n, (∑ i, a i) = A ∧ (∑ i, b i) = B ∧
    ∀ i, v i + b i = u i + a i + B

theorem Reach.initial (u : Weight n) : Reach u 0 0 u :=
  ⟨0,0,by simp,by simp,by simp⟩

theorem single_sum (v : Weight n) (j : Fin (n+3)) : ∑ i, single v j i = (∑ i, v i) + 1 := by
  simp [single,sum_add_distrib]

theorem Reach.choose (h : Reach u A B v) (j : Fin (n+3)) : Reach u (A+1) B (single v j) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨single a j,b,by rw [single_sum,ha],hb,fun i => ?_⟩
  have := h i
  simp only [single]; omega

theorem Reach.omitRow (h : Reach u A B v) (j : Fin (n+3)) : Reach u A (B+1) (except v j) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨a,single b j,ha,by rw [single_sum,hb],fun i => ?_⟩
  have := h i
  simp only [single,except]; split_ifs <;> omega

theorem Reach.total (h : Reach u A B v) :
    (∑ i, v i) + B = (∑ i, u i) + A + (n+3)*B := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  simpa only [sum_add_distrib,ha,hb,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hh

variable (c : Certificate n N t)

theorem initial_shape : Reach (base c) (short c) (long c) (part c.s.row) := by
  refine ⟨fun i => if i = first n then short c else 0,
    fun i => if i = last n then long c else 0,by simp,by simp,fun i => ?_⟩
  dsimp only
  rw [decompose c i]
  split_ifs <;> omega

theorem Reach.size (h : Reach (base c) (short c) (long c) v) : ∑ i, v i = N := by
  have hh := h.total.trans (initial_shape c).total.symm
  exact (Nat.add_right_cancel hh).trans c.optimal.1.total

theorem Reach.moves (hv : StrictAnti v)
    (h : Reach (base c) (short c) (long c) (part v)) :
    ∃ a b : Fin (n+3) → ℤ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∑ i, a i) = (short c : ℤ) ∧ (∑ i, b i) = (long c : ℤ) ∧
      Moves c.s.p c.s.q a b (fun i => c.s.row i) (fun i => v i) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨fun i => a i,fun i => b i,fun i => Int.natCast_nonneg _,fun i => Int.natCast_nonneg _,
    by dsimp only; exact_mod_cast ha,by dsimp only; exact_mod_cast hb,fun i => ?_⟩
  dsimp only
  rw [← Nat.cast_sum,← Nat.cast_sum,ha,hb,c.hp,c.hq]
  have := h i
  have hd := decompose c i
  have := part_eq c.optimal.1.1 i
  have := part_eq hv i
  split_ifs at hd ⊢ <;> omega

theorem Reach.occurs {w : ℕ} (hv : FullSize N v) (hw : 0 < w) (hf : Real.log w = score N v)
    (h : Reach (base c) (short c) (long c) (part v)) : c.s.occurs w := by
  obtain ⟨a,b,ha,hb,_,_,hm⟩ := h.moves c hv.1
  refine ⟨v,a,b,ha,hb,hm,hv.bounds,fun i => ?_,fun z hz => ?_,hw,hf⟩
  · rw [c.hp,c.hq]
    exact ⟨hv.1.antitone (Fin.le_last _),hv.1.antitone (Fin.zero_le _)⟩
  · have he : v z.2 + 1 ≤ v z.1 := hv.1 (mem_filter.mp hz).2
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast he

end OsculatingCongruences.Jet.Pieri
