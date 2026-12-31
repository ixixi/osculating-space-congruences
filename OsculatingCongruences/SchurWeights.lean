module
public import OsculatingCongruences.SchurElimination

/-! Highest weight spaces in the rational word representation. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.Word
open Matrix Finset Witness
variable {d N : ℕ}

def freq (x : W d N) (i : Fin d) : ℕ := ∑ j, if x j = i then 1 else 0
def cost (w : Fin d → ℕ) := ∑ i, i.val * w i
def chi (w : Fin d → ℕ) (M : Mat d) := ∏ i, M i i ^ w i

theorem freq_sum (x : W d N) : ∑ i, freq x i = N := by
  unfold freq
  rw [sum_comm]
  simp

theorem cost_freq (x : W d N) : cost (freq x) = ∑ i, (x i).val := by
  unfold cost freq
  simp only [mul_sum]
  rw [sum_comm]
  simp

theorem chi_freq (x : W d N) (M : Mat d) : chi (freq x) M = ∏ i, M (x i) (x i) := by
  unfold chi freq
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]
  simp

theorem freq_perm (x : W d N) (g : Equiv.Perm (Fin N)) : freq (x ∘ g) = freq x :=
  funext fun i => Equiv.sum_comp g (fun j => if x j = i then (1:ℕ) else 0)

def act (g : Equiv.Perm (Fin N)) : Module.End ℚ (V d N) where
  toFun v x := v (x ∘ g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixed_act {Q : End d N} (hq : Fixed Orbit Q) (g : Equiv.Perm (Fin N)) (v : V d N) :
    act g (Q *ᵥ v) = Q *ᵥ (act g v) := by
  funext x
  change (∑ y, Q (x ∘ g) y * v y) = ∑ y, Q x y * v (y ∘ g)
  rw [← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl (Fin d)))
    (fun y => Q (x ∘ g) y * v y)]
  exact sum_congr rfl fun y _ => congrArg (· * v (y ∘ g)) (hq x y _ _ ⟨g,rfl,rfl⟩).symm

def high (N : ℕ) (w : Fin d → ℕ) : Submodule ℚ (V d N) where
  carrier := {v | ∀ M : Mat d, Up M → IsUnit M → power (Fin N) M *ᵥ v = chi w M • v}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv M ht hm
    rw [mulVec_add,hu M ht hm,hv M ht hm,smul_add]
  smul_mem' := by
    intro r v hv M ht hm
    rw [mulVec_smul,hv M ht hm,smul_comm]

variable {w z : Fin d → ℕ} {v u : V d N}

theorem high_apply (hv : v ∈ high N w) {M : Mat d} (hM : Up M) (hu : IsUnit M) :
    power (Fin N) M *ᵥ v = chi w M • v := hv _ hM hu

theorem high_act (hv : v ∈ high N w) (g : Equiv.Perm (Fin N)) : act g v ∈ high N w := by
  intro M ht hm
  rw [← fixed_act (power_fixed _ _) g v,high_apply hv ht hm,map_smul]

theorem high_freq (hv : v ∈ high N w) {x : W d N} (hx : v x ≠ 0) : freq x = w := by
  funext i
  let a (j : Fin d) : ℚ := if j = i then 2 else 1
  have ht : Up (diagonal a) := fun j k h => diagonal_apply_ne _ h.ne'
  have hu : IsUnit (diagonal a) := up_unit ht (fun j => by simp [a]; split <;> norm_num)
  have h := congrFun (high_apply hv ht hu) x
  rw [Arithmetic.power_diag, mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at h
  have hx' : ∏ j, a (x j) = chi (freq x) (diagonal a) := by rw [chi_freq]; simp
  have he (u : Fin d → ℕ) : chi u (diagonal a) = (2:ℚ)^u i := by
    rw [chi,prod_eq_single i] <;> simp [a]; intros; simp_all
  rw [hx',he,he] at h
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective (mul_right_cancel₀ hx h)

theorem cost_bound (hv : v ∈ high N w) {Q : End d N} (hf : Fixed Orbit Q)
    (x : W d N) (hx : cost (freq x) < cost w) : (Q *ᵥ v) x = 0 := by
  have h := triangular_span hf
  clear hf
  induction h using Submodule.span_induction with
  | zero => simp
  | add Y Z _ _ hy hz => simp [add_mulVec,hy,hz]
  | smul r Y _ hy => simp [smul_mulVec,hy]
  | mem Y hY =>
    obtain ⟨L,U,hL,_,hU,hu,rfl⟩ := hY
    rw [power_mul,← mulVec_mulVec,high_apply hv hU hu,mulVec_smul,Pi.smul_apply]
    apply smul_eq_zero_of_right
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : v y = 0
    · rw [hy,mul_zero]
    apply mul_eq_zero_of_left
    by_contra hz
    rw [← high_freq hv hy,cost_freq,cost_freq] at hx
    apply hx.not_ge
    refine sum_le_sum fun i _ => ?_
    exact le_of_not_gt fun h => hz (prod_eq_zero (mem_univ i) (hL (y i) (x i) h))

theorem scalar_pair {Q : End d N} (hf : Fixed Orbit Q) (w z : Fin d → ℕ) :
    ∃ c : ℚ, ∀ v ∈ high N w, ∀ u ∈ high N z, u ⬝ᵥ (Q *ᵥ v) = c * (u ⬝ᵥ v) := by
  have h := triangular_span hf
  clear hf
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add Y Z _ _ hy hz =>
    obtain ⟨c,hc⟩ := hy
    obtain ⟨e,he⟩ := hz
    exact ⟨c+e,fun v hv u hu => by rw [add_mulVec,dotProduct_add,hc v hv u hu,he v hv u hu,add_mul]⟩
  | smul r Y _ hy =>
    obtain ⟨c,hc⟩ := hy
    exact ⟨r*c,fun v hv u hu => by rw [smul_mulVec,dotProduct_smul,hc v hv u hu,smul_eq_mul,mul_assoc]⟩
  | mem Y hY =>
    obtain ⟨L,U,hL,hl,hU,hu,rfl⟩ := hY
    refine ⟨chi w U * chi z Lᵀ,fun v hv u h => ?_⟩
    have he : (power (Fin N) L)ᵀ = power (Fin N) Lᵀ := rfl
    rw [power_mul,← mulVec_mulVec,high_apply hv hU hu,dotProduct_mulVec,
      ← mulVec_transpose,he,high_apply h hL (by rwa [isUnit_transpose]),
      dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem orthogonal (hv : v ∈ high N w) (hu : u ∈ high N z) (hne : w ≠ z) :
    u ⬝ᵥ v = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases h : u x = 0
  · rw [h,zero_mul]
  exact mul_eq_zero_of_right _ (by_contra fun h' => hne
    ((high_freq hv h').symm.trans (high_freq hu h)))

theorem cost_swap (x : W d N) {i j : Fin d} (h : i < j) (hk : freq x i < freq x j) :
    cost (freq (Equiv.swap i j ∘ x)) < cost (freq x) := by
  let k := j.val - i.val
  have hp : 0 < k := Nat.sub_pos_of_lt h
  have he : cost (freq (Equiv.swap i j ∘ x)) + k * freq x j =
      cost (freq x) + k * freq x i := by
    rw [cost_freq,cost_freq,freq,freq,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hi : x t = i
    · simp [hi,h.ne,k,Nat.add_sub_of_le (show i.val ≤ j.val from h.le)]
    by_cases hj : x t = j
    · simp [hj,h.ne',k,Nat.add_sub_of_le (show i.val ≤ j.val from h.le)]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  have := Nat.mul_lt_mul_of_pos_left hk hp
  omega

theorem high_anti (hv : v ∈ high N w) (hn : v ≠ 0) : Antitone w := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  rw [← high_freq hv hx]
  intro i j hij
  by_contra! hk
  have ht : i < j := hij.lt_of_ne (by rintro rfl; omega)
  let σ := Equiv.swap i j
  let Q : End d N := (1 : End d N).submatrix (fun y => σ ∘ y) id
  have hf : Fixed Orbit Q := by
    rintro u y _ _ ⟨g,rfl,rfl⟩
    have hq : Fixed Orbit (1 : End d N) := by
      rw [← power_one (Fin N) (Fin d)]
      exact power_fixed _ _
    exact hq (σ ∘ u) y _ _ ⟨g,rfl,rfl⟩
  have hl : cost (freq (σ ∘ x)) < cost w := by
    rw [← high_freq hv hx]
    exact cost_swap x ht hk
  have hh := cost_bound hv hf _ hl
  change ((1 : End d N) *ᵥ v) (σ ∘ σ ∘ x) = 0 at hh
  have hs : σ ∘ σ ∘ x = x := funext fun _ => Equiv.swap_apply_self _ _ _
  rw [one_mulVec,hs] at hh
  exact hx hh

theorem high_minimum (u : V d N) (hu : u ≠ 0) :
    ∃ (a : Label d N) (M : End d N), Fixed Orbit M ∧ M *ᵥ u ∈ high N a.val ∧ M *ᵥ u ≠ 0 := by
  classical
  let hit (k : ℕ) := ∃ (M : End d N) (x : W d N), Fixed Orbit M ∧
    cost (freq x) = k ∧ (M *ᵥ u) x ≠ 0
  have hex : ∃ k, hit k := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
    exact ⟨_,1,x,by rw [← power_one (Fin N) (Fin d)]; exact power_fixed _ _,rfl,by rwa [one_mulVec]⟩
  obtain ⟨P,x,hP,hx,hpx⟩ := Nat.find_spec hex
  let q (y : W d N) : ℚ := if freq y = freq x then 1 else 0
  have hq : Fixed Orbit (diagonal q) := by
    rintro y z _ _ ⟨g,rfl,rfl⟩
    have he : y ∘ g = z ∘ g ↔ y = z := ⟨fun h => g.surjective.injective_comp_right h,
      fun h => by rw [h]⟩
    simp [diagonal_apply,q,he,freq_perm]
  let M := diagonal q * P
  have hm : Fixed Orbit M := Descent.fixed_mul hq hP
  let v := M *ᵥ u
  have he (y) : v y = q y * (P *ᵥ u) y := by simp [v,M,← mulVec_mulVec,mulVec_diagonal]
  have hn : v ≠ 0 := by
    intro hz
    have h := he x
    rw [hz] at h
    exact hpx (by simpa [q] using h.symm)
  have hv : v ∈ high N (freq x) := by
    intro U ht _
    funext y
    by_cases hy : cost (freq y) < Nat.find hex
    · have hz : (power (Fin N) U *ᵥ v) y = 0 := by
        rw [show v = M *ᵥ u from rfl,mulVec_mulVec]
        exact by_contra fun h => Nat.find_min hex hy ⟨_,y,
          Descent.fixed_mul (power_fixed _ _) hm,rfl,h⟩
      have heq : freq y ≠ freq x := fun h => hy.ne (h ▸ hx)
      simp [hz,he,q,heq]
    change (∑ z, power (Fin N) U y z * v z) = _
    rw [sum_eq_single_of_mem y (mem_univ _),Pi.smul_apply,smul_eq_mul]
    · by_cases h : freq y = freq x
      · rw [← h,chi_freq]; rfl
      simp [he,q,h]
    intro z _ hne
    by_cases h : freq z = freq x
    · apply mul_eq_zero_of_left
      by_contra hp
      have hlt : cost (freq y) < cost (freq z) := by
        rw [cost_freq,cost_freq]
        exact Descent.mass_strict Fin.val_injective (fun i => le_of_not_gt fun hn =>
          hp (prod_eq_zero (mem_univ i) (ht (y i) (z i) hn))) (Ne.symm hne)
      exact hy (by rwa [h,hx] at hlt)
    simp [he,q,h]
  exact ⟨⟨freq x,high_anti hv hn,freq_sum x⟩,M,hm,hv,hn⟩

end OsculatingCongruences.Schur.Word
