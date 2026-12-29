module
public import OsculatingCongruences.BinaryRows

/-! The high two-row indices form a band. Up to its length minus one,
an arbitrary number of independent columns can be freed. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset

variable {B : Type} [Fintype B] {N m r T j : ℕ}

structure Band (N T m r : ℕ) : Prop where
  le : m ≤ r
  bound : 2*r ≤ N
  high : ∀ i, 2*i ≤ N → (T < Two.mult N i ↔ m ≤ i ∧ i ≤ r)

theorem band_exists (h : ∃ i, 2*i ≤ N ∧ T < Two.mult N i) : ∃ m r, Band N T m r := by
  let S := (range (N+1)).filter fun i => 2*i ≤ N ∧ T < Two.mult N i
  have hs : S.Nonempty := by
    obtain ⟨i,hi,ht⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hi,ht⟩⟩
  have hl := min'_mem S hs
  have hr := max'_mem S hs
  have h1 := (mem_filter.mp hl).2
  have h2 := (mem_filter.mp hr).2
  refine ⟨S.min' hs,S.max' hs,min'_le S _ hr,h2.1,fun i hi => ⟨fun ht => ?_,?_⟩⟩
  · have hh : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hi,ht⟩
    exact ⟨min'_le S i hh,le_max' S i hh⟩
  · rintro ⟨hmi,hir⟩
    exact (Two.mult_interval hmi hir h2.1).elim (h1.2.trans_le) (h2.2.trans_le)

theorem Band.first (h : Band N T m r) : T < Two.mult N m :=
  (h.high m ((Nat.mul_le_mul_left _ h.le).trans h.bound)).mpr ⟨le_rfl,h.le⟩

theorem Band.pos (h : Band N T m r) (ht : 1 ≤ T) : 0 < m := by
  have hh := h.first
  by_contra! hz
  rw [show m = 0 by omega,Two.mult] at hh
  omega

def cutoff (N m r : ℕ) := min (N-2*m) (2*(r+1-m)-1)

theorem central_cutoff (h : Band N T m (N/2)) : cutoff N m (N/2) = N-2*m := by
  have hh := h.le
  exact min_eq_left (by omega)

abbrev RectModel (B : Type) [Fintype B] (N : ℕ) := Model (Equiv.refl (Row 0)) B N

def Sizes (M : RectModel B N) :=
  ∀ v, Antitone v → (∑ i,v i) = N → M.size v = Two.mult N (v 1)

theorem Band.support {M : RectModel B N} (hd : Sizes M) (h : Band N T m r)
    (hj : j < r+1-m) (hj' : j ≤ N-2*m) :
    Support (Fin N) T (Equiv.refl (Row 0)) m (List.replicate j 0)
      (List.replicate (N-2*m-j) 0) B := by
  have hm := h.le
  have hb := h.bound
  have he (v : ShapeIndex 0)
      (hv : Reach (fun i => boxes (List.replicate (N-2*m-j) 0) i + m) j 0 v) :
      (∑ i,v i) = N ∧ m ≤ v 1 ∧ v 1 ≤ r := by
    obtain ⟨x,y,hx,hy,eq⟩ := hv
    have h0 := eq 0
    have h1 := eq 1
    simp [boxes,Fin.sum_univ_two,Row] at hx hy h0 h1 ⊢
    omega
  rw [show List.replicate j (0 : Height 0) = free 0 j 0 by simp [free]]
  refine M.support (fun v hv => (he v hv).1) ?_
  intro v ha hv
  obtain ⟨hs,hm',hr⟩ := he v hv
  rw [hd _ ha hs]
  exact (h.high _ (by omega)).mpr ⟨hm',hr⟩

end OsculatingCongruences.Binary
