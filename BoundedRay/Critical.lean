import BoundedRay.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LHopital

/-! # The critical recurrence, and a real comparison lemma

The comparison lemma keeps the same orientation even when the last value has
just reached zero. It is the basis of the trigonometric first-zero argument.
-/

namespace BoundedRay
open Finset Set Filter
open scoped Topology
noncomputable section

def base (m : ℕ) : ℝ := ((m-1:ℕ):ℝ)/(m:ℝ)
def criticalT (m : ℕ) : ℝ := (base m)^(m-1)*(1-base m)
def criticalMu (m : ℕ) : ℝ := (criticalT m)⁻¹

theorem base_pos {m : ℕ} (hm : 2≤m) : 0<base m := by
  unfold base
  exact div_pos (by exact_mod_cast (by omega : 0<m-1)) (by exact_mod_cast (by omega : 0<m))

theorem base_lt_one {m : ℕ} (hm : 2≤m) : base m<1 := by
  unfold base
  apply (div_lt_iff₀ (by exact_mod_cast (by omega : 0<m))).mpr
  rw [one_mul]
  exact_mod_cast (by omega : m-1<m)

theorem one_sub_base {m : ℕ} (hm : 2≤m) : 1-base m = 1/(m:ℝ) := by
  unfold base
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
  have h : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  field_simp [h]
  ring

theorem criticalT_pos {m : ℕ} (hm : 2≤m) : 0<criticalT m :=
  mul_pos (pow_pos (base_pos hm) _) (sub_pos.mpr (base_lt_one hm))

theorem criticalMu_formula {m : ℕ} (hm : 2≤m) :
    criticalMu m = (m:ℝ)^m / (((m-1:ℕ):ℝ)^(m-1)) := by
  unfold criticalMu criticalT
  rw [one_sub_base hm]
  unfold base
  rw [div_pow, ← mul_div_assoc, mul_one, div_div, ← pow_succ]
  rw [show m-1+1=m by omega, inv_div]

theorem geometric_lower {y : ℕ → ℝ} {b : ℝ} (hb : 0≤b) (l d : ℕ)
    (hy : ∀ i<d, b*y (l+i)≤y (l+i+1)) :
    b^d*y l≤y (l+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have h := ih (fun i hi => hy i (by omega))
      calc
        b^(d+1)*y l = b*(b^d*y l) := by rw [pow_succ]; ring
        _ ≤ b*y (l+d) := mul_le_mul_of_nonneg_left h hb
        _ ≤ y (l+(d+1)) := hy d (Nat.lt_succ_self d)

theorem geometric_strict {y : ℕ → ℝ} {b : ℝ} (hb : 0≤b) (l d : ℕ)
    (hy : ∀ i<d+1, b*y (l+i)<y (l+i+1)) :
    b^(d+1)*y l<y (l+(d+1)) := by
  have h := geometric_lower hb l d (fun i hi => (hy i (by omega)).le)
  calc
    b^(d+1)*y l = b*(b^d*y l) := by rw [pow_succ]; ring
    _ ≤ b*y (l+d) := mul_le_mul_of_nonneg_left h hb
    _ < y (l+(d+1)) := hy d (Nat.lt_succ_self d)

theorem U_pos_le_critical {m : ℕ} (hm : 2≤m) {t : ℝ}
    (ht0 : 0≤t) (ht : t≤criticalT m) (j : ℕ) :
    0 < U m t j ∧ (0<j → base m * U m t (j-1)<U m t j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      cases j with
      | zero => simp
      | succ k =>
          have hk := (ih k (by omega)).1
          by_cases hkm : k+1<m
          · rw [U_initial hkm,Nat.add_sub_cancel,U_initial (by omega : k<m)]
            exact ⟨zero_lt_one, fun _ => by simpa using base_lt_one hm⟩
          · have hml : m≤k+1 := by omega
            let l := k+1-m
            have hl : l<k+1 := by dsimp [l]; omega
            have hy : ∀ i<m-2+1, base m * U m t (l+i)<U m t (l+i+1) := by
              intro i hi
              have hj : l+i+1<k+1 := by dsimp [l] at *; omega
              have hh := (ih (l+i+1) hj).2 (by omega)
              simpa only [Nat.add_sub_cancel] using hh
            have hgeo := geometric_strict (base_pos hm).le l (m-2) hy
            rw [show m-2+1=m-1 by omega, show l+(m-1)=k by dsimp [l]; omega] at hgeo
            have hlpos := (ih l hl).1
            have hmul := (mul_le_mul_of_nonneg_right ht hlpos.le).trans_lt
              (by
                unfold criticalT
                rw [mul_right_comm]
                exact mul_lt_mul_of_pos_right hgeo (sub_pos.mpr (base_lt_one hm)))
            have hb : base m * U m t k<U m t (k+1) := by
              rw [U_step (by omega : 0<m) hml]
              change base m*U m t k < U m t k-t*U m t l
              nlinarith
            exact ⟨(mul_pos (base_pos hm) hk).trans hb,fun _ => hb⟩

theorem criticalT_lt_threshold {m : ℕ} (hm : 2≤m) (k : ℕ) :
    criticalT m<threshold hm k := by
  have hz := threshold_firstZero hm k
  by_contra! h
  have hp := (U_pos_le_critical hm hz.pos.le h (m+k)).1
  linarith [hz.zero]

theorem eigVal_lt_criticalMu {m : ℕ} (hm : 2≤m) (n : ℕ) :
    eigVal hm n < criticalMu m := by
  cases n with
  | zero => exact inv_pos.mpr (criticalT_pos hm)
  | succ n =>
      change (threshold hm n)⁻¹<(criticalT m)⁻¹
      simpa only [one_div] using one_div_lt_one_div_of_lt
        (criticalT_pos hm) (criticalT_lt_threshold hm n)

theorem antitone_prefix {r : ℕ → ℝ} {i j : ℕ} (hij : i≤j)
    (h : ∀ k<j, r (k+1)≤r k) : r j≤r i := by
  induction j with
  | zero =>
      have h0 : i=0 := by omega
      rw [h0]
  | succ j ih =>
      rcases lt_or_eq_of_le hij with hlt | he
      · exact (h j (by omega)).trans (ih (by omega) (fun k hk => h k (by omega)))
      · rw [he]

/-- Comparison of two solutions at the same parameter, in cross-multiplied
form. Only the denominator sequence needs to be positive before the tested
index. -/
theorem recurrence_cross {m J : ℕ} (hm : 2≤m) {t : ℝ} (ht : 0≤t)
    {A B : ℕ → ℝ} (hB : ∀ i<J, 0<B i)
    (hAstep : ∀ k, m≤k+1 → A (k+1)=A k-t*A (k+1-m))
    (hBstep : ∀ k, m≤k+1 → B (k+1)=B k-t*B (k+1-m))
    (hinit : ∀ k, k+1<m → k<J → A (k+1)*B k≤B (k+1)*A k)
    (k : ℕ) (hk : k<J) : A (k+1)*B k≤B (k+1)*A k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hkm : k+1<m
      · exact hinit k hkm hk
      · let l := k+1-m
        have hlk : l≤k := by dsimp [l]; omega
        have ratio_le : A k/B k≤A l/B l := by
          apply antitone_prefix hlk
          intro d hd
          exact (div_le_div_iff₀ (hB _ (by omega)) (hB _ (by omega))).mpr
            (by simpa only [mul_comm] using ih d hd (by omega))
        have hcross := (div_le_div_iff₀ (hB k hk) (hB l (hlk.trans_lt hk))).mp ratio_le
        rw [hAstep _ (by omega),hBstep _ (by omega)]
        change (A k-t*A l)*B k≤(B k-t*B l)*A k
        nlinarith [mul_nonneg ht (sub_nonneg.mpr hcross)]

theorem recurrence_dominates {m J : ℕ} (hm : 2≤m) {t : ℝ} (ht : 0≤t)
    {A B : ℕ → ℝ} (hB : ∀ i<J, 0<B i)
    (hAstep : ∀ k, m≤k+1 → A (k+1)=A k-t*A (k+1-m))
    (hBstep : ∀ k, m≤k+1 → B (k+1)=B k-t*B (k+1-m))
    (hinit : ∀ k, k+1<m → k<J → A (k+1)*B k≤B (k+1)*A k)
    (h0 : A 0=B 0) {k : ℕ} (hk : k<J) : A k≤B k := by
  have r : A k/B k≤A 0/B 0 := by
    refine antitone_prefix (r := fun j => A j/B j) (Nat.zero_le k) ?_
    intro j hj
    exact (div_le_div_iff₀ (hB _ (by omega)) (hB _ (by omega))).mpr
      (by simpa only [mul_comm] using
        recurrence_cross hm ht hB hAstep hBstep hinit j (by omega))
  rw [h0,div_self (hB _ (by omega)).ne'] at r
  simpa only [one_mul] using (div_le_iff₀ (hB k hk)).mp r

#print axioms eigVal_lt_criticalMu
#print axioms recurrence_cross

end
end BoundedRay
