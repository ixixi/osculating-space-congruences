module
public import OsculatingCongruences.BinarySquareTail
public import OsculatingCongruences.BinaryLower
public import OsculatingCongruences.BinaryObstruction
public import OsculatingCongruences.WitnessCutoff

/-! The sharp rectangular two-row threshold from square binary data. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet.Multi Witness

variable {N T m r k : ℕ} {B : Type} [Fintype B] {X : Matrix (Fin 2) B ℚ}

theorem square_support (e : Data N) (h : Band N T m r) : RowSupport B N T m r := by
  classical
  exact square_high e h

theorem direct_lower (e : Data N) (h : Band N T m r) (hk : k ≤ cutoff N m r)
    (hr : X.rank = 2) {Y : Mat (Fin N) (Fin 2) B}
    (hy : Y ∈ jet (Fin N) X k) (hl : Y ∈ lowSpan Orbit T) : Y = 0 :=
  (square_support e h).lower h.le hk hr hy hl

theorem direct_bounded (e : Data N) (h : Band N T m r) (hk : k ≤ cutoff N m r)
    (hr : X.rank = 2) : BoundedRatio Orbit T (jet (Fin N) X k) :=
  (square_support e h).bounded h.le hk hr

theorem RowSupport.outside (hs : RowSupport B N T m r) (hm : m ≤ r)
    (hr : X.rank = 2) : power (Fin N) X ∉ lowSpan Orbit T := by
  intro hl
  have hz := hs.lower hm (Nat.zero_le _) hr (power_mem _ _ _) hl
  have hf := power_full (Fin N) (by simpa using hr : X.rank = Fintype.card (Fin 2))
  rw [hz,rank_zero] at hf
  exact (Fintype.card_pos (α := Fin N → Fin 2)).ne hf

theorem RowSupport.mixed (hs : RowSupport B N T m r) (e : Data N) (ht : 1 ≤ T)
    (h : Band N T m r) (hr : X.rank = 2) (hk : N-2*m < k) :
    (∃ V ∈ jet (Fin N) X (N-2*m+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) X k) := by
  have hi := (Nat.mul_le_mul_left 2 h.le).trans h.bound
  have hl (j : ℕ) (hj : j < m) : Two.mult N j ≤ T := by
    by_contra! hh
    exact hj.not_ge ((h.high j (by omega)).mp hh).1
  have hr' : X.rank = Fintype.card (Fin 2) := by simpa using hr
  have hv := binary_witness e.toCoordinates e.fixed (h.pos ht) hi h.first hl
  exact ⟨transport hr' hv le_rfl,Witness.unbounded hr' (hs.outside h.le hr)
    (Descent.localSpan _ _ _ _) hv hk⟩

/-- Mixed coefficient obstruction at the first high index, even when the high
interval stops before the centre. -/
theorem direct_mixed (e : Data N) (ht : 1 ≤ T) (hm : 2*m ≤ N) (hh : T < Two.mult N m)
    (hl : ∀ i, i < m → Two.mult N i ≤ T) (hr : X.rank = 2) (hk : N-2*m < k) :
    (∃ V ∈ jet (Fin N) X (N-2*m+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) X k) := by
  obtain ⟨j,r,h⟩ := band_exists ⟨m,hm,hh⟩
  have he : j = m := le_antisymm ((h.high m hm).mp hh).1
    (le_of_not_gt fun hj => h.first.not_ge (hl j hj))
  subst j
  exact (square_support e h).mixed e ht h hr hk

/-- The first failure has an explicit witness whose rank exceeds the threshold. -/
theorem RowSupport.upper (hs : RowSupport B N T m r) (e : Data N) (ht : 1 ≤ T) (h : Band N T m r)
    (hr : X.rank = 2) (hk : cutoff N m r < k) :
    (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) X k) := by
  by_cases hK : N-2*m ≤ 2*(r+1-m)-1
  · rw [cutoff,min_eq_left hK] at hk ⊢
    exact hs.mixed e ht h hr hk
  · have hr' : X.rank = Fintype.card (Fin 2) := by simpa using hr
    have ho := hs.outside h.le hr
    have hv := central_obstruction e.multiplicative h ht
    have eq : cutoff N m r + 1 = 2*(r+1-m) := by have := h.le; unfold cutoff; omega
    rw [eq]
    exact ⟨transport hr' hv le_rfl, Witness.unbounded hr' ho (Descent.localSpan _ _ _ _) hv
      (by omega)⟩

theorem RowSupport.sharp (hs : RowSupport B N T m r) (e : Data N) (ht : 1 ≤ T) (h : Band N T m r)
    (hr : X.rank = 2) (k : ℕ) :
    (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
    (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) := by
  refine ⟨⟨fun hb => le_of_not_gt fun hk => (hs.upper e ht h hr hk).2 hb,
    fun hk => hs.bounded h.le hk hr⟩,⟨fun hz => ?_,fun hk => ?_⟩⟩
  · by_contra! hk
    obtain ⟨V,hv,hl,hrank⟩ := (hs.upper e ht h hr hk).1
    have hh : V ∈ jet (Fin N) X k ⊓ lowSpan Orbit T :=
      ⟨jet_mono _ _ hk hv,hl⟩
    rw [hz,Submodule.mem_bot] at hh
    rw [hh,rank_zero] at hrank
    omega
  · exact bot_unique (fun Y hy => (Submodule.mem_bot ℚ).mpr (hs.lower h.le hk hr hy.1 hy.2))

/-- The high band is chosen before the centre and the order. -/
theorem threshold_of_support (hs : ∀ m r, Band N T m r → RowSupport B N T m r)
    (e : Data N) (ht : 1 ≤ T)
    (h : ∃ i, 2*i ≤ N ∧ T < Two.mult N i) :
    ∃ m r, Band N T m r ∧ ∀ X : Matrix (Fin 2) B ℚ, X.rank = 2 →
      (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
      ∀ k, (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
        (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) := by
  obtain ⟨m,r,hb⟩ := band_exists h
  exact ⟨m,r,hb,fun _ hr => ⟨((hs m r hb).upper e ht hb hr (Nat.lt_succ_self _)).1,
    (hs m r hb).sharp e ht hb hr⟩⟩

theorem direct_upper (e : Data N) (ht : 1 ≤ T) (h : Band N T m r)
    (hr : X.rank = 2) (hk : cutoff N m r < k) :
    (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) X k) :=
  (square_support e h).upper e ht h hr hk

/-- Exact cutoff from square data, including vanishing of the intersection. -/
theorem direct_sharp (e : Data N) (ht : 1 ≤ T) (h : Band N T m r)
    (hr : X.rank = 2) (k : ℕ) :
    (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
    (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) :=
  (square_support e h).sharp e ht h hr k

/-- No rectangular representation data are required at any column dimension. -/
theorem direct_finite_threshold (e : Data N) (ht : 1 ≤ T)
    (h : ∃ i, 2*i ≤ N ∧ T < Two.mult N i) :
    ∃ m r, Band N T m r ∧ ∀ X : Matrix (Fin 2) B ℚ, X.rank = 2 →
      (∃ V ∈ jet (Fin N) X (cutoff N m r+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
      ∀ k, (BoundedRatio Orbit T (jet (Fin N) X k) ↔ k ≤ cutoff N m r) ∧
        (jet (Fin N) X k ⊓ lowSpan Orbit T = ⊥ ↔ k ≤ cutoff N m r) :=
  threshold_of_support (fun _ _ => square_support e) e ht h

end OsculatingCongruences.Binary
