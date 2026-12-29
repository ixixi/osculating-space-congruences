module
public import OsculatingCongruences.AsymptoticSpecial

/-! The largest width at any fixed positive rate, including two rows. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

variable {n : ℕ} {v : Fin (n+2) → ℕ} {x t : ℝ}

def wcost (n : ℕ) (i : Fin (n+2)) : ℝ :=
  (if i = Fin.last (n+1) then 1 else 0) - (if i = 0 then 1 else 0)

theorem ends (n : ℕ) : (0 : Fin (n+2)) < Fin.last (n+1) := by simp [Fin.lt_def]

theorem wbeta (n : ℕ) :
    beta (wcost n) = ((n+2:ℝ)^2-3*(n+2)+4)/4 := by
  let q := Fin.last (n+1)
  have h : (0 : Fin (n+2)) < q := ends n
  let S := ((univ : Finset (Fin (n+2))).erase 0).erase q
  have he (i j : Fin (n+2)) (hij : i < j) :
      wcost n i = wcost n j ↔ i ∈ S ∧ j ∈ S := by
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    have hi : i ≠ q := (hij.trans_le (Fin.le_last j)).ne
    change (if i = q then (1:ℝ) else 0) - _ = (if j = q then (1:ℝ) else 0) - _ ↔ _
    by_cases h₁ : i = 0 <;> by_cases h₂ : j = q <;> simp [S,h₁,h₂,hi,hj,h.ne,h.ne']
    norm_num
  have ht : tied (wcost n) = (S ×ˢ S).filter (fun z => z.1 < z.2) := by
    ext ⟨i,j⟩
    rw [tied,mem_filter,Shape.pairs,mem_filter,mem_filter]
    simp only [mem_univ,true_and,mem_product]
    by_cases hi : i < j
    · simp [hi,he _ _ hi]
    simp [hi]
  have hs : S.card = n := by
    unfold S
    rw [card_erase_of_mem (by simp [h.ne']),card_erase_of_mem (mem_univ _)]
    simp
  rw [beta,ht,card_product_filter_lt,hs]
  push_cast
  linarith [two_choose n]

theorem wvalue (hv : FullSize N v) :
    value (wcost n) v = -(width 0 (Fin.last (n+1)) v:ℝ) := by
  rw [value,width,Nat.cast_sub (part_anti hv.1 (Fin.zero_le _))]
  simp [wcost,sub_mul,ite_mul,sum_sub_distrib]

theorem wlaw (n : ℕ) (hx : 0 < x) (hu : x < 1) (he : entropy (tilt 0 (Fin.last (n+1)) x) = t) :
    Gibbs (wcost n) (tilt 0 (Fin.last (n+1)) x) t (-log x) := by
  let q := Fin.last (n+1)
  have h : (0 : Fin (n+2)) < q := ends n
  refine ⟨⟨tilt_pos _ _ hx,tilt_sum _ _ hx.le,tilt_anti rfl rfl hx.le hu.le⟩,
    neg_pos.mpr (log_neg hx hu),he,log x - log (normalizer 0 q x),fun i => ?_⟩
  have hp := normalizer_pos (0:Fin (n+2)) q hx.le
  have hw : 0 < weight 0 q x i := by unfold weight; split_ifs <;> positivity
  rw [tilt,log_div hw.ne' hp.ne']
  unfold weight wcost
  change log (if i = 0 then (1:ℝ) else if i = q then x ^ 2 else x) - _ = _
  dsimp [q] at *
  split_ifs <;> first | grind | (rw [log_pow]; push_cast; ring) | (rw [log_one]; ring)

theorem wmean (n : ℕ) (x : ℝ) :
    mean (wcost n) (tilt 0 (Fin.last (n+1)) x) = -(1-x^2)/(1+n*x+x^2) := by
  have h := ends n
  have he (i) : weight 0 (Fin.last (n+1)) x i = x +
      (if i = 0 then 1-x else 0) + (if i = Fin.last (n+1) then x^2-x else 0) := by
    unfold weight
    split_ifs <;> grind
  have hz : normalizer 0 (Fin.last (n+1)) x = 1+n*x+x^2 := by
    simp [normalizer,he,sum_add_distrib]
    ring
  simp [mean,wcost,sub_mul,ite_mul,sum_sub_distrib,tilt,hz,weight,h.ne']
  ring

theorem max_width (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ x C D ε : ℝ, 0 < x ∧ x < 1 ∧ entropy (tilt 0 (Fin.last (n+1)) x) = t ∧ 0 < ε ∧
      ∀ᶠ N in atTop, ∀ v, Optimal N 0 (Fin.last (n+1)) t v →
        |(width 0 (Fin.last (n+1)) v:ℝ) - N*((1-x^2)/(1+n*x+x^2)) +
          ((n+2:ℝ)^2-3*(n+2)+4)/(4*log (1/x))*log N| ≤ C ∧
        (∀ i, (shift N (v i) (tilt 0 (Fin.last (n+1)) x i))^2 ≤ D) ∧
        (∀ z ∈ pairs (n+2), ε ≤ diff N (tilt 0 (Fin.last (n+1)) x) v z) := by
  obtain ⟨x,hx,hu,he,_⟩ := boundary 0 (Fin.last (n+1)) ht ht'
  have hp := ends n
  have hl : wcost n 0 < wcost n (Fin.last (n+1)) := by simp [wcost,hp.ne,hp.ne']
  obtain ⟨C,D,ε,hε,hb⟩ := linear_cost (wlaw n hx hu he) hl
  refine ⟨x,C,D,ε,hx,hu,he,hε,?_⟩
  filter_upwards [hb] with N hN v hv
  have hm : Minimizes N (wcost n) t v := by
    refine ⟨hv.1,hv.2.1,fun u hw ht₀ => ?_⟩
    have hh := hv.2.2 u hw ht₀
    rw [shifted_width hv.1.1 hp.le,shifted_width hw.1 hp.le] at hh
    rw [wvalue hv.1,wvalue hw,neg_le_neg_iff]
    exact_mod_cast Nat.le_of_add_le_add_right hh
  obtain ⟨ha,hh⟩ := hN.2 v hm
  refine ⟨?_,hh⟩
  rw [error,wvalue hv.1,wmean n x,wbeta,div_div,←abs_neg] at ha
  rw [one_div,log_inv]
  convert ha using 2
  ring

end OsculatingCongruences.Jet.Cost
