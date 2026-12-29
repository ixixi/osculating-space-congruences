module
public import OsculatingCongruences.PieriFlag

/-! Iterate one-step exterior Pieri inclusions on the actual chart polynomials. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Pieri
open Rate Rect

variable {n N A B : ℕ} {E : Type} {t : ℝ}

def strip (r : Height n) (i : Fin (n+3)) : ℕ := if i.val ≤ r.val then 1 else 0

/-- Images of type spaces and highest-weight spaces on the chart. In particular
the inputs concern homogeneous pieces before restriction, with no jet bound. -/
structure Rules (n : ℕ) (E : Type) where
  space : Weight n → Submodule ℚ (P (n+1) E)
  flag : FrameRows n → Weight n → Submodule ℚ (P (n+1) E)
  includeFlag : ∀ g v, flag g v ≤ space v
  one : ∀ g, 1 ∈ flag g 0
  det : ∀ g, fullMinor (n+1) E ∈ flag g (fun _ => 1)
  minor : ∀ F r V, (∀ j, V j ∈ columns n E) →
    (initial F r V).det ∈ flag F (strip r)
  mul : ∀ g u v, ∀ p ∈ flag g u, ∀ q ∈ flag g v, p*q ∈ flag g (u+v)
  addBox : ∀ v, ∀ p ∈ space (strip 0), ∀ q ∈ space v,
    p*q ∈ Submodule.span ℚ {z | ∃ j, z ∈ space (single v j)}
  addStrip : ∀ v, ∀ p ∈ space (strip (Fin.last (n+1))), ∀ q ∈ space v,
    p*q ∈ Submodule.span ℚ {z | ∃ j, z ∈ space (except v j)}

variable (d : Rules n E) {p q z : P (n+1) E} {u : Weight n}

theorem Rules.slot_mem (g : Color (n+1)) (r : Height n) (h : p ∈ slot g r) :
    p ∈ d.flag (flagRows g) (strip r) := by
  obtain ⟨V,hV,rfl⟩ := slot_initial g r h
  exact d.minor _ _ V hV

theorem Rules.common (g : Color (n+1)) (l : List (Height n))
    (h : Product (l.map (slot g)) p) : p ∈ d.flag (flagRows g) (rows l) := by
  induction l generalizing p with
  | nil =>
    cases h
    exact d.one (flagRows g)
  | cons r l ih =>
    cases h with
    | cons hp hq =>
      have he : rows (r::l) = strip r + rows l := by
        ext i
        simp [strip,rows]
      rw [he]
      exact d.mul _ _ _ _ (d.slot_mem g r hp) _ (ih hq)

theorem Rules.power (g : FrameRows n) (k : ℕ) :
    (fullMinor (n+1) E)^k ∈ d.flag g (fun _ => k) := by
  induction k with
  | zero => rw [pow_zero]; exact d.one g
  | succ k ih => rw [pow_succ]; exact d.mul g _ _ _ ih _ (d.det g)

theorem Rules.start (c : Certificate n N t) (g : Color (n+1))
    (h : Product ((mid c).map (slot g)) p) :
    (fullMinor (n+1) E)^(full c) * p ∈ d.space (base c) := by
  have hp := d.common g _ h
  rw [common_rows] at hp
  rw [mul_comm]
  exact d.includeFlag _ _ (d.mul _ _ _ p hp _ (d.power (flagRows g) (full c)))

theorem Rules.free_minor (r : Height n) (h : p ∈ freeSlot r) : p ∈ d.space (strip r) := by
  obtain ⟨g,hg⟩ := h
  exact d.includeFlag _ _ (d.slot_mem g r hg)

def Rules.reached (u : Weight n) (A B : ℕ) : Submodule ℚ (P (n+1) E) :=
  Submodule.span ℚ {x | ∃ v, Reach u A B v ∧ x ∈ d.space v}

theorem Rules.advance {A' B' : ℕ} (h : q ∈ d.reached u A B)
    (step : ∀ v, Reach u A B v → ∀ x ∈ d.space v, p*x ∈ d.reached u A' B') :
    p*q ∈ d.reached u A' B' := by
  unfold reached at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,hx⟩ := hx
    exact step v hv x hx
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem Rules.choose (hp : p ∈ freeSlot 0) (hq : q ∈ d.reached u A B) :
    p*q ∈ d.reached u (A+1) B := by
  apply d.advance hq
  intro v hv x hx
  refine Submodule.span_le.mpr ?_ (d.addBox v p (d.free_minor 0 hp) x hx)
  rintro z ⟨j,hj⟩
  exact Submodule.subset_span ⟨_,hv.choose j,hj⟩

theorem Rules.omitRow (hp : p ∈ freeSlot (Fin.last (n+1))) (hq : q ∈ d.reached u A B) :
    p*q ∈ d.reached u A (B+1) := by
  apply d.advance hq
  intro v hv x hx
  refine Submodule.span_le.mpr ?_ (d.addStrip v p (d.free_minor _ hp) x hx)
  rintro z ⟨j,hj⟩
  exact Submodule.subset_span ⟨_,hv.omitRow j,hj⟩

theorem Rules.strips (hp : Product (List.replicate B (freeSlot (Fin.last (n+1)))) p)
    (hq : q ∈ d.space u) : p*q ∈ d.reached u 0 B := by
  induction B generalizing p with
  | zero =>
    cases hp
    rw [one_mul]
    exact Submodule.subset_span ⟨_,Reach.initial _,hq⟩
  | succ k ih =>
    rw [List.replicate_succ] at hp
    cases hp with
    | cons h1 h2 =>
      rw [mul_assoc]
      exact d.omitRow h1 (ih h2)

theorem Rules.allFree (hp : Product (List.replicate A (freeSlot 0) ++
    List.replicate B (freeSlot (Fin.last (n+1)))) p)
    (hq : q ∈ d.space u) : p*q ∈ d.reached u A B := by
  induction A generalizing p with
  | zero => exact d.strips hp hq
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at hp
    cases hp with
    | cons h1 h2 =>
      rw [mul_assoc]
      exact d.choose h1 (ih h2)

theorem Rules.tests (c : Certificate n N t)
    (h : (frame E (full c) (free c) (mid c)).Test z) :
    z ∈ d.reached (base c) (short c) (long c) := by
  obtain ⟨g,p,q,hp,hq,rfl⟩ := h
  simp only [frame,free,List.map_append,List.map_replicate] at hq
  change (fullMinor (n+1) E)^(full c) * (p*q) ∈ _
  rw [← mul_assoc,mul_comm]
  exact d.allFree hq (d.start c g hp)

end OsculatingCongruences.Jet.Pieri
