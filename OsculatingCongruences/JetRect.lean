module
public import OsculatingCongruences.JetMinor
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

/-! A common row flag for arbitrarily many extra columns. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rect

open MvPolynomial Matrix
abbrev Row (n : ℕ) := Fin (n+2)
abbrev Color (n : ℕ) :=
  ((i : Row n) × {j : Row n // j ≠ i}) ⊕ {i : Row n // i ≠ 0}
abbrev Letter (n : ℕ) (E : Type) := Color n ⊕ (Row n × E)

variable {n : ℕ} {E : Type}

def other (i : Row n) : {j : Row n // j ≠ i} :=
  if h : i = 0 then ⟨1, by rw [h]; exact Fin.zero_ne_one.symm⟩ else ⟨0, Ne.symm h⟩

def color : Letter n E → Color n
  | .inl g => g
  | .inr (i, _) => .inl ⟨i, other i⟩

theorem count (n : ℕ) : Fintype.card (Color n) = (n + 2)^2 - 1 := by
  have h (i : Row n) : Fintype.card {j : Row n // j ≠ i} = n+1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (n+2)^2 = (n+2)*(n+1)+(n+1)+1 by ring, Nat.add_sub_cancel]

def src : Color n → Row n
  | .inl a => a.1
  | .inr i => i.1

def alt : Color n → Row n
  | .inl a => a.2.1
  | .inr _ => 0

theorem distinct (g : Color n) : src g ≠ alt g := by
  cases g with
  | inl a => exact a.2.2.symm
  | inr i => exact i.2

def spare (g : Color n) := Finset.univ \ ({src g, alt g} : Finset (Row n))

theorem spare_card (g : Color n) : Fintype.card ↥(spare g) = n := by
  rw [Fintype.card_coe, spare, Finset.card_univ_sdiff, Finset.card_pair (distinct g),
    Fintype.card_fin]
  omega

def tailRow (g : Color n) (i : Fin n) : Row n :=
  ((Fintype.equivFinOfCardEq (spare_card g)).symm i).val

theorem tail_injective (g : Color n) : Function.Injective (tailRow g) :=
  Subtype.val_injective.comp (Fintype.equivFinOfCardEq (spare_card g)).symm.injective

theorem avoids (g : Color n) (i : Fin n) :
    tailRow g i ≠ src g ∧ tailRow g i ≠ alt g := by
  have h : tailRow g i ∈ spare g :=
    ((Fintype.equivFinOfCardEq (spare_card g)).symm i).property
  simpa [spare] using h

abbrev P (n : ℕ) (E : Type) := Poly (Letter n E)

def off (i j : Row n) (h : j ≠ i) : P n E := X (.inl (.inl ⟨i, j, h⟩))

/-- Chart with (0,0)-entry one. The contrast variables are themselves rank-one
linear forms, obtained by adding two rows and subtracting two columns. -/
def square (i j : Row n) : P n E :=
  if h : j = i then
    if a : i = 0 then 1 else
      1 + X (.inl (.inr ⟨i, a⟩)) + off i 0 (Ne.symm a) - off 0 i a
  else off i j h

theorem at_center (i j : Row n) :
    constantCoeff (square (E := E) i j) = if j = i then 1 else 0 := by
  unfold square
  split_ifs <;> simp [off]

def fromHead (g : Color n) (v : Row n → P n E) : P n E :=
  match g with
  | .inl a => v a.1
  | .inr i => v i.1 + v 0

def column : Letter n E → Row n → P n E
  | .inl (.inl a), r => square r a.2.val
  | .inl (.inr i), r => square r i.val - square r 0
  | .inr (_, e), r => X (.inr (r, e))

theorem top (x : Letter n E) : fromHead (color x) (column x) = X x := by
  rcases x with (⟨i,j,h⟩ | ⟨i,h⟩) | ⟨i,e⟩
  · simp [fromHead, column, color, square, h, off]
  · simp [fromHead, column, color, square, h, h.symm, off]
    ring
  · rfl

theorem head_constant (g : Color n) (i : Row n) :
    constantCoeff (fromHead g (fun r => square (E := E) r i)) =
      (if i = src g then 1 else 0) + (if i = alt g ∧ g.isRight then 1 else 0) := by
  cases g <;> simp [fromHead, src, alt, at_center] <;> split_ifs <;> simp_all

theorem tail_column (x : Letter n E) (i : Fin n) :
    constantCoeff (column x (tailRow (color x) i)) = 0 := by
  have h := (avoids (color x) i).2.symm
  have h' := (avoids (color x) i).1.symm
  rcases x with (⟨a,b,hb⟩ | ⟨a,ha⟩) | ⟨a,e⟩
  · rw [column, at_center]; exact ite_eq_right h
  · rw [column, map_sub, at_center, at_center]; exact (congrArg₂ (· - ·) (ite_eq_right h') (ite_eq_right h)).trans (sub_zero _)
  · simp [column]

/-- Size r+1, with r in 0,...,d-2. Prefixes of one fixed list give all row flags. -/
def cut (g : Color n) (r : Fin (n+1)) (i : Fin r.val) : Row n :=
  tailRow g (Fin.castLE (Nat.le_of_lt_succ r.isLt) i)

theorem cut_injective (g : Color n) (r : Fin (n+1)) : Function.Injective (cut g r) :=
  (tail_injective g).comp (Fin.castLE_injective _)

def compressed (g : Color n) (r : Fin (n+1)) (v : Row n → P n E) :
    Matrix (Fin (r.val+1)) (Fin (r.val+1)) (P n E) :=
  Matrix.of fun i j =>
    let w : Row n → P n E := Fin.cases v (fun t a => square a (cut g r t)) j
    Fin.cases (fromHead g w) (fun t => w (cut g r t)) i

theorem head_zero (g : Color n) (r : Fin (n+1)) (v : Row n → P n E) (j : Fin r.val) :
    constantCoeff (compressed g r v 0 j.succ) = 0 := by
  have h : cut g r j ≠ src g ∧ cut g r j ≠ alt g := avoids g _
  simp only [compressed, of_apply, Fin.cases_succ, Fin.cases_zero, head_constant]
  simp [h]

theorem rest (g : Color n) (r : Fin (n+1)) (v : Row n → P n E) :
    constantCoeff.mapMatrix ((compressed g r v).submatrix Fin.succ Fin.succ) = 1 := by
  ext i j
  change constantCoeff (compressed g r v i.succ j.succ) = _
  simp only [compressed, of_apply, Fin.cases_succ, at_center, (cut_injective g r).eq_iff,
    Matrix.one_apply]
  simp [eq_comm]

theorem const_test (g : Color n) (r : Fin (n+1)) :
    Leads 0 (compressed g r (fun i => square (E := E) i (src g))).det := by
  apply principal
  ext i j
  change constantCoeff (compressed g r _ i j) = _
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp only [compressed, of_apply, Fin.cases_zero, head_constant]
      simp [distinct]
    | succ j => rw [head_zero]; rw [Matrix.one_apply, ite_eq_right (Fin.succ_ne_zero j).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have h : src g ≠ cut g r i := Ne.symm (avoids g _).1
      simp [compressed, at_center, h]
    | succ j =>
      have h := congrArg (fun A : Matrix _ _ ℚ => A i j)
        (rest g r (fun a => square (E := E) a (src g)))
      simp only [Matrix.one_apply, Fin.succ_inj] at h ⊢
      exact h

theorem var_test (x : Letter n E) (r : Fin (n+1)) :
    Leads {x} (compressed (color x) r (column x)).det := by
  have h : compressed (color x) r (column x) 0 0 = X x := by
    simp only [compressed, of_apply, Fin.cases_zero, top]
  refine corner _ x h ?_ ?_ (rest _ _ _)
  · intro j
    cases j using Fin.cases with
    | zero => rw [h, constantCoeff_X]
    | succ j => exact head_zero _ _ _ _
  · intro i
    cases i using Fin.cases with
    | zero => rw [h, constantCoeff_X]
    | succ i =>
      simp only [compressed, of_apply, Fin.cases_succ, Fin.cases_zero, cut, tail_column]

def slot (g : Color n) (r : Fin (n+1)) : Set (P n E) :=
  {p | p = (compressed g r (fun i => square i (src g))).det ∨
    ∃ x, color x = g ∧ p = (compressed (color x) r (column x)).det}

theorem slot_available (g : Color n) (r : Fin (n+1)) :
    Available (fun x : Letter n E => color x = g) (slot g r) :=
  ⟨⟨_, .inl rfl, const_test g r⟩,
    fun x hx => ⟨_, .inr ⟨x, hx, rfl⟩, var_test x r⟩⟩

def freeSlot (r : Fin (n+1)) : Set (P n E) := {p | ∃ g, p ∈ slot g r}

theorem free_available (r : Fin (n+1)) :
    Available (fun _ : Letter n E => True) (freeSlot r) :=
  ⟨⟨_, ⟨.inl ⟨0, other 0⟩, .inl rfl⟩, const_test _ r⟩,
    fun x _ => ⟨_, ⟨color x, .inr ⟨x, rfl, rfl⟩⟩, var_test x r⟩⟩

def fullMinor (n : ℕ) (E : Type) : P n E := (Matrix.of square).det

theorem full_test (c : ℕ) : Leads 0 ((fullMinor n E)^c) := by
  apply leads_one
  rw [map_pow, fullMinor, RingHom.map_det]
  have h : constantCoeff.mapMatrix (Matrix.of (square (n := n) (E := E))) = 1 := by
    ext i j
    change constantCoeff (square (E := E) i j) = _
    simp only [at_center, Matrix.one_apply, eq_comm]
  rw [h, det_one, one_pow]

def frame (E : Type) (c : ℕ) (free mid : List (Fin (n+1))) : Frame (Letter n E) (Color n) where
  color := color
  full := (fullMinor n E)^c
  free := free.map freeSlot
  block g := mid.map (slot g)
  m := mid.length
  size _ := List.length_map _
  base := full_test c
  independent A h := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact free_available r
  common g A h := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact slot_available g r

theorem separate {c k : ℕ} {free mid : List (Fin (n+1))}
    (hgap : ((n+2)^2-1) * (mid.length-1) ≤ free.length)
    (hk : k ≤ free.length + mid.length)
    {y : Functional (Letter n E)} (hy : OrderLE k y)
    (hkill : ∀ p, (frame E c free mid).Test p → y p = 0) : y = 0 := by
  let : Nonempty (Color n) := ⟨.inl ⟨0, other 0⟩⟩
  exact (frame E c free mid).separate (by rw [count]; simpa only [frame, List.length_map] using hgap)
    (by simpa only [frame, List.length_map] using hk) hy hkill

end OsculatingCongruences.Jet.Rect
