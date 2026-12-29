module

public import OsculatingCongruences.TwoRate

/-! A direct binary support argument. Alternation in m disjoint pairs
annihilates every translate of a word with fewer than m ones. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Two.Pieri
open Matrix Jet Jet.Chart Jet.Rect Witness

variable {B : Type} {m n : ℕ}

abbrev Col (B : Type) := Row 0 ⊕ B
abbrev Words (B : Type) (n : ℕ) := Fin n → Col B
abbrev Mat (B : Type) (n : ℕ) := Matrix (Binary n) (Words B n) ℚ
abbrev Dual (B : Type) (n : ℕ) := Mat B n →ₗ[ℚ] ℚ

def ones (x : Binary n) := ∑ j, (x j).val

/-- A translated word tensored with an arbitrary covector. -/
def probe (U : Matrix (Fin 2) (Fin 2) ℚ) (x : Binary n) (c : Words B n → ℚ) : Mat B n :=
  of fun i j => power (Fin n) U i x * c j

def headMap (a : Fin 2) (b : Col B) : Mat B (n+1) →ₗ[ℚ] Mat B n where
  toFun V := V.submatrix (fun i => Fin.cons a i) (fun j => Fin.cons b j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem headMap_apply (a : Fin 2) (b : Col B) (V : Mat B (n+1)) (i : Binary n) (j : Words B n) :
    headMap a b V i j = V (Fin.cons a i) (Fin.cons b j) := rfl

theorem headMap_probe (a : Fin 2) (b : Col B)
    (U : Matrix (Fin 2) (Fin 2) ℚ) (x : Binary (n+1)) (c : Words B (n+1) → ℚ) :
    headMap a b (probe U x c) =
      U a (x 0) • probe U (Fin.tail x) (fun j => c (Fin.cons b j)) := by
  ext i j
  simp only [headMap_apply, probe, of_apply,
    power, Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail, mul_assoc]

theorem headMap_represent (a : Fin 2) (b : Col B) (y : Functional (Letter 0 B)) :
    headMap a b (represent (Fin (n+1)) (standard 0 B) y) =
      represent (Fin n) (standard 0 B) (y.comp (LinearMap.mulLeft ℚ (standard 0 B a b))) := by
  ext i j
  simp only [headMap_apply, represent, of_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

/-- One linear form works for every functional on the chart polynomial ring. -/
def Realizes (n m : ℕ) (p : P 0 B) : Prop :=
  ∃ L : Dual B n, (∀ y, L (represent (Fin n) (standard 0 B) y) = y p) ∧
    ∀ U x c, ones x < m → L (probe U x c) = 0

theorem realizes_one (B : Type) : Realizes 0 0 (1 : P 0 B) := by
  refine ⟨entryLinearMap ℚ ℚ (fun _ => 0) (fun _ => .inl 0),?_,?_⟩
  · intro y
    simp [represent]
  · intro U x c h
    omega

theorem Realizes.add {p q : P 0 B} (hp : Realizes n m p) (hq : Realizes n m q) :
    Realizes n m (p+q) := by
  obtain ⟨L,hL,hz⟩ := hp
  obtain ⟨R,hR,hz'⟩ := hq
  refine ⟨L+R, fun y => by simp only [LinearMap.add_apply, hL, hR, map_add], ?_⟩
  intro U x c h
  simp [hz _ _ _ h, hz' _ _ _ h]

theorem Realizes.sub {p q : P 0 B} (hp : Realizes n m p) (hq : Realizes n m q) :
    Realizes n m (p-q) := by
  obtain ⟨L,hL,hz⟩ := hp
  obtain ⟨R,hR,hz'⟩ := hq
  refine ⟨L-R, fun y => by simp only [LinearMap.sub_apply, hL, hR, map_sub], ?_⟩
  intro U x c h
  simp [hz _ _ _ h, hz' _ _ _ h]

theorem ones_tail (x : Binary (n+1)) : ones x = (x 0).val + ones (Fin.tail x) :=
  Fin.sum_univ_succ _

theorem Realizes.prepend {p : P 0 B} (hp : Realizes n m p) (a : Fin 2) (b : Col B) :
    Realizes (n+1) m (standard 0 B a b * p) := by
  obtain ⟨L,hL,hz⟩ := hp
  refine ⟨L.comp (headMap a b),?_,?_⟩
  · intro y
    rw [LinearMap.comp_apply, headMap_represent, hL]
    rfl
  · intro U x c h
    rw [ones_tail] at h
    rw [LinearMap.comp_apply, headMap_probe, map_smul, hz _ _ _ (by omega), smul_zero]

theorem Realizes.alternate {p : P 0 B} (hp : Realizes n m p) :
    Realizes (n+2) (m+1) (fullMinor 0 B * p) := by
  obtain ⟨L,hL,hz⟩ := hp
  let D (a b : Fin 2) : Dual B (n+2) :=
    (L.comp (headMap b (.inl 1))).comp (headMap a (.inl 0))
  refine ⟨D 0 1 - D 1 0,?_,?_⟩
  · intro y
    unfold D
    rw [LinearMap.sub_apply, LinearMap.comp_apply, headMap_represent, LinearMap.comp_apply,
      headMap_represent, hL, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, LinearMap.comp_apply, headMap_represent, LinearMap.comp_apply,
      headMap_represent, hL, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, ← map_sub]
    congr 1
    rw [fullMinor, det_fin_two]
    simp only [standard, of_apply, Sum.elim_inl]
    ring
  · intro U x c h
    simp only [LinearMap.sub_apply, D, LinearMap.comp_apply, headMap_probe, map_smul, smul_eq_mul]
    rw [ones_tail,ones_tail] at h
    by_cases ha : x 0 = Fin.tail x 0
    · rw [ha]
      ring
    · have he : ones (Fin.tail (Fin.tail x)) < m := by
        have hv : (x 0).val ≠ (Fin.tail x 0).val := fun e => ha (Fin.ext e)
        omega
      rw [hz _ _ _ he]
      ring

theorem Realizes.columnSlot {p : P 0 B} (hp : Realizes n m p) (x : Letter 0 B)
    (i : Row 0) : Realizes (n+1) m (Rect.column x i * p) := by
  rcases x with (⟨a,b,h⟩ | ⟨a,h⟩) | ⟨a,e⟩
  · exact hp.prepend i (.inl b)
  · rw [Rect.column, sub_mul]
    exact (hp.prepend i (.inl a)).sub (hp.prepend i (.inl 0))
  · exact hp.prepend i (.inr e)

theorem Realizes.slot {p q : P 0 B} (hp : Realizes n m p) (hq : q ∈ freeSlot 0) :
    Realizes (n+1) m (q * p) := by
  have aux (g : Color 0) (v : Row 0 → P 0 B)
      (hv : ∀ i, Realizes (n+1) m (v i * p)) :
      Realizes (n+1) m ((compressed g 0 v).det * p) := by
    rw [det_fin_one]
    simp only [compressed, of_apply, Fin.cases_zero]
    cases g with
    | inl a => exact hv a.1
    | inr a =>
      rw [fromHead,add_mul]
      exact (hv _).add (hv _)
  obtain ⟨g,h|⟨x,_,h⟩⟩ := hq
  · rw [h]
    exact aux _ _ (fun i => hp.prepend i (.inl (src g)))
  · rw [h]
    exact aux _ _ (hp.columnSlot x)

theorem realizes_product {p : P 0 B}
    (h : Product (List.replicate n (freeSlot (0 : Fin 1))) p) : Realizes n 0 p := by
  induction n generalizing p with
  | zero =>
    rw [List.replicate_zero] at h
    cases h
    exact realizes_one B
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | cons ha hb => exact (ih hb).slot ha

theorem Realizes.power {p : P 0 B} (hp : Realizes n 0 p) (m : ℕ) :
    Realizes (n+2*m) m ((fullMinor 0 B)^m * p) := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Nat.mul_succ, ← Nat.add_assoc]
    exact ih.alternate

theorem realizes_test {p : P 0 B} (hm : 2*m ≤ n)
    (h : (frame B m (List.replicate (n-2*m) (0 : Fin 1)) []).Test p) :
    Realizes n m p := by
  obtain ⟨g,a,b,ha,hb,rfl⟩ := h
  change Product [] a at ha
  cases ha
  simp only [frame,List.map_replicate] at hb
  rw [one_mul]
  have hw := (realizes_product hb).power m
  rwa [Nat.sub_add_cancel hm] at hw

variable [Fintype B]

/-- The only extra representation input for the upper bound. A binary
    summand of highest weight (n-i,i) is generated by its weight-i vectors. -/
structure Data (B : Type) [Fintype B] (n : ℕ) where
  split : SplitBlocks (Orbit (I := Fin n) (A := Fin 2) (B := Col B))
  label : Fin split.count → ℕ
  valid : ∀ a, 2 * label a ≤ n
  width : ∀ a, split.width a = mult n (label a)
  generated : ∀ a, split.unit a ∈ Submodule.span ℚ
    {V : Mat B n | ∃ U x c, ones x = label a ∧ V = probe U x c}

theorem Data.positive (d : Data B n) (a : Fin d.split.count) : 0 < d.split.width a := by
  rw [d.width]
  have h := d.valid a
  have hm := mult_formula h
  have hp : 0 < n.choose (d.label a) := Nat.choose_pos (by omega)
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0,mul_zero] at hm
  exact (Nat.mul_pos (Nat.succ_pos _) hp).ne hm

theorem Data.kill (d : Data B n) (L : Dual B n)
    (hz : ∀ U x c, ones x < m → L (probe U x c) = 0)
    (a : Fin d.split.count) (ha : d.label a < m) : L (d.split.unit a) = 0 := by
  have hw := d.generated a
  generalize d.split.unit a = U at hw ⊢
  induction hw using Submodule.span_induction with
  | mem V hv =>
    obtain ⟨U,x,c,hx,rfl⟩ := hv
    exact hz _ _ _ (hx.trans_lt ha)
  | zero => exact map_zero _
  | add V W _ _ hv hw => rw [map_add,hv,hw,zero_add]
  | smul r V _ hv => rw [map_smul,hv,smul_zero]

def Data.coeff (d : Data B n) (L : Dual B n) (a : Fin d.split.count) :
    Matrix (Fin (d.split.width a)) (Fin (d.split.width a)) ℚ :=
  Matrix.single ⟨0,d.positive a⟩ ⟨0,d.positive a⟩ (L (d.split.unit a))

theorem Data.pairing (d : Data B n) (L : Dual B n) (V : Mat B n) (hv : Fixed Orbit V) :
    L V = ∑ a, pairingBlock (d.coeff L a) (d.split.left a * V * d.split.right a) := by
  obtain ⟨c,he⟩ := d.split.expand V hv
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [d.split.extractRational,map_smul]
  simp [pairingBlock, coeff, Matrix.single_apply, Matrix.one_apply, ite_mul, ite_and, mul_comm]

omit [Fintype B] in
theorem represent_fixed (y : Functional (Letter 0 B)) :
    Fixed Orbit (represent (Fin n) (standard 0 B) y) := by
  intro i j i' j' h
  exact congrArg y (power_fixed (Fin n) (standard 0 B) i j i' j' h)

def Data.tests (d : Data B n) (hm : 2*m ≤ n) : Tests (Fin n) (Fin 2) B 0 where
  rows := Equiv.refl _
  c := m
  free := List.replicate (n-2*m) 0
  mid := []
  split := d.split
  support a := m ≤ d.label a
  expand p hp := by
    obtain ⟨L,hL,hz⟩ := realizes_test hm hp
    refine ⟨d.coeff L,?_,?_⟩
    · intro a ha
      by_contra! h
      apply ha
      simp [coeff,d.kill L hz a h]
    · intro y _
      exact (hL y).symm.trans (d.pairing L _ (represent_fixed y))

theorem cutoff [DecidableEq B] {T k : ℕ} (d : Data B n) (hi : Interval n T m)
    (e : Coordinates n) (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    (S : SplitBlocks (Orbit (I := Fin n) (A := Fin 2) (B := B)))
    {M : Matrix (Fin 2) B ℚ} (hr : M.rank = 2) :
    BoundedRatio Orbit T (jet (Fin n) M k) ↔ k ≤ n-2*m := by
  obtain ⟨hp,hm,ht,he⟩ := hi
  exact Jet.binary_cutoff (d.tests hm) (by simp [Tests.capacity,Data.tests]) rfl
    (fun a ha => ⟨d.label a,ha,d.valid a,d.width a⟩) e hf S hp hm ht he hr

theorem cutoff_rate {t : ℝ} (ht : 0 ≤ t) (hu : t < Real.log 2) :
    ∀ᶠ N in Filter.atTop, ∃ m, Interval N (rateBound t N) m ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (k : ℕ) (_d : Data B N)
        (e : Coordinates N), (∀ p a b, Fixed Orbit (e.unit p a b)) →
      ∀ (_S : SplitBlocks (Orbit (I := Fin N) (A := Fin 2) (B := B)))
        (M : Matrix (Fin 2) B ℚ), M.rank = 2 →
        (BoundedRatio Orbit (rateBound t N) (jet (Fin N) M k) ↔ k ≤ N-2*m) := by
  filter_upwards [eventual_interval ht hu] with N h
  obtain ⟨m,hi⟩ := h
  exact ⟨m,hi,fun _ _ _ _ d e hf S _ hr => cutoff d hi e hf S hr⟩

end OsculatingCongruences.Two.Pieri
