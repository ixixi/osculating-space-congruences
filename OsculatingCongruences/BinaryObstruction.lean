module
public import OsculatingCongruences.BinaryCasimir
public import OsculatingCongruences.BinaryBand

/-! The product killing all high two-row blocks has rank greater than the cutoff. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Witness Finset Two

variable {N m r T : ℕ} {e : Data N}

theorem central_low (e : Data N) (h : Band N T m r) :
    central e (kill N (Icc m r)) ∈ lowSpan Orbit T := by
  unfold central assemble
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => ?_
  by_cases ht : T < mult N p.val
  · have hm := (h.high p.val (by have := p.isLt; omega)).mp ht
    have hz : kill N (Icc m r) p.val = 0 :=
      prod_eq_zero (mem_Icc.mpr hm) (sub_self _)
    simp [hz]
  apply Submodule.smul_mem
  exact Submodule.subset_span
    ⟨e.fixed p a b,(e.unitRank p a b).trans_le (le_of_not_gt ht)⟩

theorem central_rank (e : Data N) (h : Band N T m r) (ht : 1 ≤ T) :
    (N-2*m+3) * mult N (m-1) ≤ (central e (kill N (Icc m r))).rank := by
  have hm := h.le
  have hb := h.bound
  have hp := h.pos ht
  let p : Shape N := ⟨m-1,by omega⟩
  have hz : kill N (Icc m r) p.val ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (eigen_strict ?_ ?_).ne
    · have := (mem_Icc.mp hj).1
      change m-1 < j
      omega
    · have := (mem_Icc.mp hj).2
      omega
  have he : (kill N (Icc m r) p.val • (1 : Block N p)).rank = N-2*m+3 := by
    rw [rank_of_det_ne_zero (by rw [det_smul,det_one,mul_one]; exact pow_ne_zero _ hz)]
    rw [Fintype.card_fin]
    change N-2*(m-1)+1 = N-2*m+3
    omega
  rw [central,e.rankSum]
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p))
  rw [he]

theorem central_obstruction (he : Multiplicative e) (h : Band N T m r) (ht : 1 ≤ T) :
    ∃ V ∈ jet (Fin N) (1 : Base) (2*(r+1-m)), V ∈ lowSpan Orbit T ∧ T < V.rank := by
  have hk := kill_jet he (Icc m r)
  rw [Nat.card_Icc] at hk
  refine ⟨_,hk,central_low _ h,?_⟩
  refine lt_of_lt_of_le h.first (le_trans ?_ (central_rank e h ht))
  have hm := h.le
  have hb := h.bound
  have hp := h.pos ht
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact (mult_bound (by omega)).trans (Nat.mul_le_mul_right _ (by omega))

end OsculatingCongruences.Binary
