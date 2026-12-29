module

public import OsculatingCongruences.MixedHook
public import OsculatingCongruences.RepresentationOutside
public import OsculatingCongruences.WitnessFinite

/-! The first excluded jet order for every finite order and positive threshold. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Mixed
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Many Rate Representation
variable {n N T K k : ℕ} {v : Fin (n+3) → ℕ} {t : ℝ}
  {B : Type} [Fintype B] {M : Mat (Alphabet n) B}

def active_size (v : Fin (n+3) → ℕ) := part v (first n)+part v (last n)+1

theorem high_rank (hv : FullSize N v) (hT : 1 ≤ T) (ht : Real.log T < score N v)
    (hk : width (first n) (last n) v = K) (e : Two.Coordinates (active_size v)) :
    T < (witness (Option (Fin n)) (Fin N) (K+1)).rank := by
  let a := part v (first n)
  let b := part v (second n)
  let c := part v (last n)
  have hb : 0 < b := second_pos hv hT ht
  have hc : c ≤ b := part_anti hv.1 (Uniform.indices n).2.le
  have ha : c ≤ a := hc.trans (part_anti hv.1 (Uniform.indices n).1.le)
  have hk' : a-c = K := hk
  obtain ⟨p,hp⟩ := hist_reindex (part v)
  have hs : (∑ i, tags a b c p i) = Fintype.card (Fin N) := by
    rw [tag_total _ _ _ _ hb,hp,Fintype.card_fin]
    exact ((frequencyOrder n).sum_comp _).trans hv.total
  have hu : T*(a+1) < Nat.multinomial univ (histogram a b c p)*(K+1) := by
    rw [hp,reindex_mult,← hk]
    exact upper hv hT ht
  have hl := tag_gain p ha hb hc (congrArg (· + 1) hk')
  have he := mixed_top (n := a+c+1) (u := K+1) (c := c) e (by omega) (by omega)
  have ht' := tag_bound (I := Fin N) (tags a b c p) hs (K+1)
  exact (Nat.lt_of_mul_lt_mul_right (hu.trans hl)).trans_le
    ((Nat.mul_le_mul_left _ he).trans ht')

theorem obstruct (H : SimpleFactors n N) (hv : FullSize N v) (hT : 1 ≤ T)
    (ht : Real.log T < score N v) (hk : width (first n) (last n) v = K)
    (hw : ∀ b, T < H.split.width b → width (first n) (last n) (H.shape b) ≤ K)
    (e : Two.Coordinates (active_size v)) :
    ∃ V ∈ jet (Fin N) (1 : Mat (Alphabet n) (Alphabet n)) (K+1),
      V ∈ lowSpan Orbit T ∧ T < V.rank := by
  have he := witness_mem (H.expansion_of_width hw)
  exact ⟨_,he.1,he.2,high_rank hv hT ht hk e⟩

theorem finite_obstruction (H : SimpleFactors n N) (hT : 1 ≤ T)
    (f : (Fin (n+3) → ℕ) → ℕ)
    (hf : ∀ w, FullSize N w → 0 < f w ∧ Real.log (f w) = score N w)
    (hm : IsMaximum n N T K f)
    (e : ∀ u, Two.Coordinates u)
    (hr : M.rank = Fintype.card (Alphabet n)) (ho : power (Fin N) M ∉ lowSpan Orbit T)
    (hk : K < k) :
    (∃ V ∈ jet (Fin N) M (K+1), V ∈ lowSpan Orbit T ∧ T < V.rank) ∧
    ¬ BoundedRatio Orbit T (jet (Fin N) M k) := by
  obtain ⟨v,hv,ht,hk'⟩ := hm.1
  have hl : Real.log T < score N v := by
    rw [← (hf v hv).2]
    exact Real.log_lt_log (by exact_mod_cast hT) (by exact_mod_cast ht)
  have h := obstruct H hv hT hl hk' (H.width_of_shape_bound f hf hm.2) (e _)
  exact ⟨transport hr h le_rfl,Witness.unbounded hr ho (Descent.localSpan _ _ _ _) h hk⟩

theorem rate_obstruction {r : Alphabet n ≃ Row (n+1)} (m : Model r B N)
    (hm : m.HookSizes) (H : SimpleFactors n N) (hT : 1 ≤ cutoffT t N)
    (hv : FullSize N v) (ht : (N:ℝ)*t < score N v)
    (hk : width (first n) (last n) v = K)
    (hw : ∀ w, FullSize N w → (N:ℝ)*t < score N w → width (first n) (last n) w ≤ K)
    (e : Two.Coordinates (active_size v))
    (hr : M.rank = Fintype.card (Alphabet n)) (hk' : K < k) :
    (∃ V ∈ jet (Fin N) M (K+1), V ∈ lowSpan Orbit (cutoffT t N) ∧ cutoffT t N < V.rank) ∧
    ¬ BoundedRatio Orbit (cutoffT t N) (jet (Fin N) M k) := by
  have hl : Real.log (cutoffT t N) < score N v := by
    apply lt_of_le_of_lt _ ht
    calc
      _ ≤ Real.log (Real.exp (N*t)) := Real.log_le_log (by exact_mod_cast hT)
        (Nat.floor_le (Real.exp_pos _).le)
      _ = _ := Real.log_exp _
  have h := obstruct H hv hT hl hk (fun b hb => hw _ (H.size b)
    ((high_iff (H.positive b) (H.hook b)).mp hb)) e
  exact ⟨transport hr h le_rfl,Witness.unbounded hr (high_outside m hm hv ht hr)
    (Descent.localSpan _ _ _ _) h hk'⟩

end OsculatingCongruences.Mixed
