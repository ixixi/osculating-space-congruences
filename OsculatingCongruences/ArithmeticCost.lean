module
public import OsculatingCongruences.ArithmeticPrecision
public import OsculatingCongruences.RepresentationCauchy

/-! Lower weights of diagonal restrictions, including arbitrary translated minors. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset Polynomial

variable {D : Type} [Fintype D] [DecidableEq D] {n N T s : ℕ}

/-- Determinant expansion indexed by independent choices for its columns.
A repeated index leaves a determinant with two identical columns. -/
theorem det_choose {K A : Type} [CommRing K] [Fintype A]
    (U V : D → A → K) (d : A → K) :
    (Matrix.of fun i j => ∑ k, U i k * (d k * V j k)).det =
      ∑ f : D → A, (Matrix.of fun i j => U i (f j)).det * ∏ j, d (f j) * V j (f j) := by
  simp only [det_apply',of_apply,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  simp only [sum_mul,mul_assoc,prod_mul_distrib]

def cost (a v : ShapeIndex n) := ∑ i, a i * v i

theorem cost_add (a u v : ShapeIndex n) : cost a (u+v) = cost a u + cost a v := by
  simp [cost,mul_add,sum_add_distrib]

theorem cost_strip (a : ShapeIndex n) (h : Height n) :
    cost a (strip h) = ∑ i : Row n with i.val ≤ h.val, a i := by
  simp [cost,strip,sum_filter]

theorem cost_min {a : ShapeIndex n} (ha : Monotone a) (h : Height n)
    {f : Size h → Row n} (hf : Function.Injective f) :
    cost a (strip h) ≤ ∑ j, a (f j) := by
  let c := a h.castSucc
  let d (i : Row n) := c - a i
  have hd : ∑ j, d (f j) ≤ ∑ i, d i := by
    rw [← sum_image hf.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  have hd' : ∑ i, d i = ∑ i : Row n with i.val ≤ h.val, d i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i _ hi
    rw [mem_filter_univ] at hi
    exact Nat.sub_eq_zero_of_le (ha (show h.castSucc ≤ i from le_of_not_ge hi))
  have he : (univ.filter fun i : Row n => i.val ≤ h.val).card = Fintype.card (Size h) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun i => ⟨i.val.val,by have := i.property; omega⟩,
       fun i => ⟨(pre h i).castSucc, by simp [pre]; omega⟩,
       fun _ => rfl,fun _ => rfl⟩
  rw [cost_strip]
  have hx := calc
    (∑ i : Row n with i.val ≤ h.val, a i) + ∑ i, d i =
      ∑ i : Row n with i.val ≤ h.val, c := by
        rw [hd',← sum_add_distrib]
        refine sum_congr rfl fun i hi => Nat.add_sub_of_le (ha ?_)
        exact ((mem_filter.mp hi).2 : i.val ≤ h.val)
    _ = ∑ _j : Size h, c := by rw [sum_const,sum_const,he,card_univ]
    _ ≤ ∑ j, (a (f j) + d (f j)) := sum_le_sum fun i _ => by unfold d; omega
    _ = (∑ j, a (f j)) + ∑ j, d (f j) := sum_add_distrib
  omega

variable {a : ShapeIndex n} {q : Row n → ℤ} {f g : Multi.Fun (Row n) (Row n)}

def curve (a : ShapeIndex n) (q : Row n → ℤ) (t : ℚ) :=
  diagonal fun i => t ^ a i * (q i : ℚ)

def orderAt (a : ShapeIndex n) (q : Row n → ℤ) (s : ℕ) (f : Multi.Fun (Row n) (Row n)) :=
  ∃ P : ℚ[X], X^s ∣ P ∧ ∀ t : ℚ, P.eval t = f (curve a q t)

theorem order_span {S : Set (Multi.Fun (Row n) (Row n))}
    (hs : ∀ f ∈ S, orderAt a q s f) (h : f ∈ Submodule.span ℚ S) :
    orderAt a q s f := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact ⟨0,dvd_zero _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P,hP,eP⟩ := hx
    obtain ⟨Q,hQ,eQ⟩ := hy
    exact ⟨P+Q,dvd_add hP hQ,by simp [eP,eQ]⟩
  | smul c x _ hx =>
    obtain ⟨P,hP,eP⟩ := hx
    exact ⟨C c * P,dvd_mul_of_dvd_right hP _,by simp [eP]⟩

theorem order_det (U V : D → Row n → ℚ)
    (hl : ∀ f : D → Row n, Function.Injective f → s ≤ ∑ j, a (f j))
    (he : ∀ t, f (curve a q t) =
      (Matrix.of fun i j => ∑ k, U i k * (t ^ a k * q k * V j k)).det) :
    orderAt a q s f := by
  let W : Matrix D D ℚ[X] := Matrix.of fun i j => ∑ k,
    C (U i k) * (X ^ a k * C (q k:ℚ) * C (V j k))
  refine ⟨W.det,?_,fun t => ?_⟩
  · unfold W
    rw [det_choose (fun i k => C (U i k)) (fun j k => C (V j k))
      (fun k => X ^ a k * C (q k:ℚ))]
    apply dvd_sum
    intro k _
    by_cases hk : Function.Injective k
    · apply dvd_mul_of_dvd_right
      simp only [prod_mul_distrib,prod_pow_eq_pow_sum]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (hl k hk)) _) _
    · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hk
      rw [det_zero_of_column_eq hne (fun l => by simp [hij]),zero_mul]
      exact dvd_zero _
  · rw [he]
    change (evalRingHom t) W.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [W,eval_finsetSum]


variable {F : Flag n (Row n)} {v : ShapeIndex n}

theorem order_seed (ha : Monotone a)
    (h : Seed (Equiv.refl _) (Row n) F v f) :
    orderAt a q (cost a v) f := by
  induction h with
  | one => exact ⟨1,by simp [cost],by simp⟩
  | @mul u v p r _ _ hp hr =>
    obtain ⟨P,hP,eP⟩ := hp
    obtain ⟨Q,hQ,eQ⟩ := hr
    rw [cost_add]
    exact ⟨P*Q,by rw [pow_add]; exact mul_dvd_mul hP hQ,by simp [eP,eQ]⟩
  | minor r V =>
    refine order_det (fun i => F (pre r i)) V (fun _ hk => cost_min ha r hk) ?_
    intro t
    simp [minor,curve,dotProduct,mulVec_diagonal]
  | major V =>
    refine order_det (fun i j : Row n => if i = j then 1 else 0)
      (fun j k => V k j) ?_ ?_
    · intro f hf
      let he := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      have heq : ∑ j, a (f j) = ∑ i, a i := he.sum_comp a
      simp [cost,heq]
    · intro t
      simp only [major,curve]
      congr 1
      ext i j
      simp [ite_mul]

theorem order_family (ha : Monotone a) {m : Model (Equiv.refl (Row n)) (Row n) N}
    (hl : ∀ v, Antitone v → (∑ i, v i) = N → T < m.size v → s ≤ cost a v)
    (hf : f ∈ highFamily m T) : orderAt a q s f := by
  refine order_span ?_ hf
  rintro g ⟨v,⟨hv,hs,ht⟩,hg⟩
  refine order_span ?_ hg
  rintro z ⟨F,hz⟩
  obtain ⟨P,hP,eP⟩ := order_seed (q := q) ha hz
  exact ⟨P,dvd_trans (pow_dvd_pow _ (hl v hv hs ht)) hP,eP⟩

end OsculatingCongruences.Arithmetic
