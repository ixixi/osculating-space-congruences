module
public import OsculatingCongruences.AsymptoticCost

/-! The distinguished-letter cost and its logarithmic correction. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

open Representation
variable {n : ℕ} {v : ShapeIndex n} {t θ : ℝ}

theorem two_choose (k : ℕ) : 2 * (k.choose 2:ℝ) = k * ((k:ℝ)-1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hh := Nat.descFactorial_eq_factorial_mul_choose (k+1) 2
    norm_num [Nat.descFactorial_succ,Nat.factorial] at hh
    have he := congrArg (Nat.cast : ℕ → ℝ) hh
    push_cast at he ⊢
    linarith

def firstCost (n : ℕ) (i : Fin (n+2)) : ℝ := if i = 0 then 0 else 1

theorem first_beta (n : ℕ) : beta (firstCost n) = (n+2:ℝ)*(n+1)/4 := by
  let S : Finset (Fin (n+2)) := univ.erase 0
  have ht : tied (firstCost n) = (S ×ˢ S).filter (fun z => z.1 < z.2) := by
    ext ⟨i,j⟩
    rw [tied,Finset.mem_filter, Shape.pairs, Finset.mem_filter]
    simp only [S,firstCost,Finset.mem_filter,Finset.mem_product,Finset.mem_erase,mem_univ,true_and,and_true]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj]
  have hs : S.card = n+1 := by simp [S,card_erase_of_mem]
  rw [beta,ht,card_product_filter_lt,hs]
  have h := two_choose (n+1)
  push_cast at h ⊢
  linarith

theorem first_value (hv : FullSize N v) :
    value (firstCost n) v = ((N - part v 0:ℕ):ℝ) := by
  have hs : part v 0 ≤ N := (single_le_sum (f := part v) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_eq hv.total
  have he : ∑ i, (part v i:ℝ) = N := by exact_mod_cast hv.total
  rw [Nat.cast_sub hs]
  unfold value
  rw [Fin.sum_univ_succ] at he ⊢
  simp [firstCost]
  linarith

theorem first_data {r : Fin (n+2) → ℝ} (h : Gibbs (firstCost n) r t θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ θ = log (((n:ℝ)+1)*(1-ρ)/ρ) ∧
      t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1) ∧ mean (firstCost n) r = ρ := by
  let q := (n:ℝ) + 1
  have hq : 0 < q := by unfold q; positivity
  have he (i : Fin (n+1)) : r i.succ = r 1 := (h.eqv i.succ 1).mpr (by simp [firstCost])
  have hr := h.sum
  rw [Fin.sum_univ_succ] at hr
  simp [he] at hr
  have hρ := mul_pos hq (h.pos 1)
  have h0 : r 0 = 1 - q*r 1 := by unfold q; linarith
  refine ⟨q*r 1,hρ,by linarith [h.pos 0],?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := h.affine
    change θ = log (q*(1-q*r 1)/(q*r 1))
    rw [← h0,mul_div_mul_left _ _ hq.ne',log_div (h.pos 0).ne' (h.pos 1).ne',ha,ha]
    simp [firstCost]
  · rw [←h.ent,entropy,Fin.sum_univ_succ,←h0,log_mul hq.ne' (h.pos 1).ne']
    simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    unfold q
    ring
  · rw [mean,Fin.sum_univ_succ]
    simp [firstCost,he,q]

theorem height_law (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < log (((n:ℝ)+1)*(1-ρ)/ρ) ∧
      t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1) ∧
      HeightLaw n t ρ (log (((n:ℝ)+1)*(1-ρ)/ρ)) := by
  have hc : Monotone (firstCost n) := by
    intro i j hij
    unfold firstCost
    by_cases hj : j = 0
    · have hi := hij.trans_eq hj
      simp [hj, le_antisymm hi (Fin.zero_le _)]
    simp [hj]
    split <;> norm_num
  have hp (i) (hi : i ≠ (0 : Fin (n+2))) : firstCost n 0 < firstCost n i := by simp [firstCost,hi]
  obtain ⟨r,θ,h⟩ := gibbs hc hp ht ht'
  obtain ⟨ρ,hρ,hρ',he,ht₀,hm⟩ := first_data h
  refine ⟨ρ,hρ,hρ',he ▸ h.angle,ht₀,?_⟩
  rw [← he]
  obtain ⟨C,_,_,_,hb⟩ := linear_cost h (hp 1 one_ne_zero)
  refine ⟨C,?_⟩
  filter_upwards [hb] with N hN
  obtain ⟨u,hu⟩ := hN.1
  have he' : shifted (part u) = u := funext (part_eq hu.1.1)
  refine ⟨part u,part_anti hu.1.1,hu.1.total,he'.symm ▸ hu.2.1,?_,?_⟩
  · intro v hv hs hl
    have hw := shift_valid hv hs
    have hh := hu.2.2 _ hw hl
    rw [first_value hu.1,first_value hw,unshift] at hh
    exact_mod_cast hh
  have h' := (hN.2 u hu).1
  rw [error,first_value hu.1,hm,first_beta,div_div] at h'
  exact h'

end OsculatingCongruences.Jet.Cost
