module
public import OsculatingCongruences.JetWidth

/-! Columns of the common-flag shape and the two lists of free factors. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Pieri
open Rate Finset

abbrev Weight (n : ℕ) := Fin (n+3) → ℕ
abbrev Height (n : ℕ) := Fin (n+2)

variable {n N : ℕ} {t : ℝ} (a : Certificate n N t)

def short := width (first n) (second n) a.s.row
def long := width (penult n) (last n) a.s.row
def full := part a.s.row (last n)
def tau (i : Fin (n+3)) :=
  min (part a.s.row i) (part a.s.row (second n)) - part a.s.row (penult n)

def base (i : Fin (n+3)) := tau a i + full a

def free : List (Height n) :=
  List.replicate (short a) 0 ++ List.replicate (long a) (Fin.last (n+1))

theorem capacity : (free a).length + a.middle = a.K := by
  have h := part_anti a.optimal.1.1
  have h1 := h (show first n ≤ second n by simp [first])
  have h2 := h (show second n ≤ penult n by simp [Fin.le_def,second,penult])
  have h3 := h (show penult n ≤ last n by simp [last,penult,Fin.le_def])
  simp only [free,List.length_append,List.length_replicate,short,long,
    Certificate.middle,Certificate.K,width]
  omega

theorem decompose (i : Fin (n+3)) :
    part a.s.row i = base a i + (if i = first n then short a else 0) +
      (if i = last n then 0 else long a) := by
  have h := part_anti a.optimal.1.1
  have h1 := h (show first n ≤ second n by simp [first])
  have h2 := h (show second n ≤ penult n by simp [Fin.le_def,second,penult])
  have h3 := h (show penult n ≤ last n by simp [last,penult,Fin.le_def])
  simp only [base,tau,full,short,long,width]
  split_ifs with hp hq hq
  · simp only [first,last,Fin.ext_iff,Fin.val_zero,Fin.val_last] at hp hq
    omega
  · subst i; omega
  · subst i; omega
  · have h4 := h (show second n ≤ i by
      simp only [Fin.le_def,second]; simp only [first,Fin.ext_iff,Fin.val_zero] at hp; omega)
    have h5 := h (show i ≤ penult n by
      simp only [Fin.le_def,penult]; simp only [last,Fin.ext_iff,Fin.val_last] at hq; omega)
    omega

theorem tau_anti : Antitone (tau a) := fun _ _ hij =>
  Nat.sub_le_sub_right (min_le_min_right _ (part_anti a.optimal.1.1 hij)) _

theorem tau_bound (i : Fin (n+3)) : tau a i ≤ a.middle :=
  Nat.sub_le_sub_right (min_le_right _ _) _

def colset (j : Fin a.middle) := univ.filter fun i => j.val < tau a i

theorem col_low (j : Fin a.middle) (i : Fin (n+3)) (h : j.val < tau a i) :
    i.val + 1 ≤ #(colset a j) := by
  rw [← Fin.card_Iic]
  exact card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _, h.trans_le (tau_anti a (mem_Iic.mp hk))⟩

theorem col_high (j : Fin a.middle) (i : Fin (n+3)) (h : ¬ j.val < tau a i) :
    #(colset a j) ≤ i.val := by
  rw [← Fin.card_Iio]
  exact card_le_card fun k hk => mem_Iio.mpr (lt_of_not_ge fun hh =>
    h ((mem_filter.mp hk).2.trans_le (tau_anti a hh)))

theorem col_bounds (j : Fin a.middle) : 2 ≤ #(colset a j) ∧ #(colset a j) ≤ n+1 := by
  have h : tau a (second n) = a.middle := by simp [tau,Certificate.middle,width]
  exact ⟨col_low a j (second n) (by rw [h]; exact j.isLt),
    col_high a j (penult n) (by simp [tau])⟩

def column (j : Fin a.middle) : Height n :=
  ⟨#(colset a j)-1,by have := (col_bounds a j).2; omega⟩

theorem column_iff (j : Fin a.middle) (i : Fin (n+3)) :
    i.val ≤ (column a j).val ↔ j.val < tau a i := by
  have := (col_bounds a j).1
  simp only [column]
  exact ⟨fun h => by_contra fun hn => by have := col_high a j i hn; omega,
    fun h => by have := col_low a j i h; omega⟩

def mid : List (Height n) := List.ofFn (column a)

theorem middle : (mid a).length = a.middle := List.length_ofFn

def rows (l : List (Height n)) (i : Fin (n+3)) :=
  (l.map (fun r => if i.val ≤ r.val then 1 else 0)).sum

theorem common_rows : rows (mid a) = tau a := by
  funext i
  have h : ∀ j : Fin a.middle, (if i.val ≤ (column a j).val then 1 else 0 : ℕ) =
      (if j.val < tau a i then 1 else 0 : ℕ) := fun j => if_congr (column_iff a j i) rfl rfl
  simp only [rows,mid,List.map_ofFn,List.sum_ofFn,Function.comp_apply,h]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < tau a i then (1:ℕ) else 0),
    ← card_filter]
  have he : (range a.middle).filter (fun k => k < tau a i) = range (tau a i) := by
    ext k
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le (tau_bound a i),h⟩⟩
  rw [he,card_range]

end OsculatingCongruences.Jet.Pieri
