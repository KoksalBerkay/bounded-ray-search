import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The real recurrence for bounded star search
The parameters here are the normalized \(m\)-ray problem's half ratio and its
reciprocal. All roots and finite inequalities are over the real numbers. -/

namespace BoundedRay
open Finset Set
open scoped BigOperators
noncomputable section

def psum (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, f i

@[simp] theorem psum_zero (f : ℕ → ℝ) : psum f 0 = 0 := by simp [psum]

theorem psum_succ (f : ℕ → ℝ) (k : ℕ) :
    psum f (k+1) = psum f k + f k := by
  simp only [psum, sum_range_succ]

theorem psum_nonneg {f : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, 0 ≤ f i) : 0 ≤ psum f k := by
  exact sum_nonneg (fun i hi => h i (mem_range.mp hi))

theorem psum_mono_fn {f g : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, f i ≤ g i) : psum f k ≤ psum g k := by
  exact sum_le_sum (fun i hi => h i (mem_range.mp hi))

theorem psum_le_psum {f : ℕ → ℝ} {k l : ℕ}
    (hkl : k ≤ l) (h : ∀ i < l, 0 ≤ f i) : psum f k ≤ psum f l := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono hkl)
    (fun i hi _ => h i (mem_range.mp hi))

theorem value_le_psum {f : ℕ → ℝ} {k i : ℕ}
    (hi : i < k) (h : ∀ j < k, 0 ≤ f j) : f i ≤ psum f k := by
  exact single_le_sum (fun j hj => h j (mem_range.mp hj)) (mem_range.mpr hi)

theorem psum_mul_left (x : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    psum (fun i => x * f i) k = x * psum f k := by
  simp only [psum, mul_sum]

theorem psum_sub (f g : ℕ → ℝ) (k : ℕ) :
    psum (fun i => f i - g i) k = psum f k - psum g k := by
  simp only [psum, sum_sub_distrib]

theorem psum_congr {f g : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, f i = g i) : psum f k = psum g k :=
  sum_congr rfl (fun i hi => h i (mem_range.mp hi))

/-- The order-\(m\) reciprocal-parameter recurrence. The irrelevant \(m=0\)
branch is set to the constant sequence so that the definition is total. -/
noncomputable def U (m : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 =>
      if 0 < m ∧ m ≤ k+1 then U m t k - t * U m t (k+1-m) else 1
termination_by k => k
decreasing_by all_goals omega

@[simp] theorem U_zero_index (m : ℕ) (t : ℝ) : U m t 0 = 1 := by rw [U]

theorem U_initial {m j : ℕ} (hj : j < m) (t : ℝ) : U m t j = 1 := by
  cases j with
  | zero => exact U_zero_index m t
  | succ k =>
      rw [U, ite_eq_right]
      omega

theorem U_step {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : m ≤ k+1) (t : ℝ) :
    U m t (k+1) = U m t k - t * U m t (k+1-m) := by
  rw [U, ite_eq_left ⟨hm,hk⟩]

theorem U_at_m {m : ℕ} (hm : 0 < m) (t : ℝ) : U m t m = 1-t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [U_step hm (le_refl _) t, U_initial (Nat.lt_succ_self k) t, Nat.sub_self, U_zero_index]
  ring

@[simp] theorem U_parameter_zero (m k : ℕ) : U m 0 k = 1 := by
  induction k with
  | zero => exact U_zero_index _ _
  | succ k ih =>
      by_cases h : 0 < m ∧ m ≤ k+1
      · rw [U_step h.1 h.2, ih, zero_mul, sub_zero]
      · rw [U, ite_eq_right h]

theorem continuous_U (m k : ℕ) : Continuous (fun t : ℝ => U m t k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simpa only [U_zero_index] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
      | succ k =>
          by_cases h : 0 < m ∧ m ≤ k+1
          · simp_rw [U_step h.1 h.2]
            exact (ih k (by omega)).sub (continuous_id.mul (ih (k+1-m) (by omega)))
          · simp_rw [U.eq_2, ite_eq_right h]
            exact continuous_const

theorem U_telescope {m : ℕ} (hm : 0 < m) (t : ℝ) (k : ℕ) :
    U m t (k+m-1) = 1 - t * psum (U m t) k := by
  induction k with
  | zero =>
      rw [Nat.zero_add, U_initial (by omega), psum_zero, mul_zero, sub_zero]
  | succ k ih =>
      have he : k+1+m-1 = (k+m-1)+1 := by omega
      change U m t (k+1+m-1) = 1 - t * psum (U m t) (k+1)
      rw [he, U_step hm (by omega : m ≤ (k+m-1)+1), ih, psum_succ]
      rw [show (k+m-1)+1-m = k by omega]
      ring

/-- A zero whose entire earlier prefix is positive, and whose earlier parameter
interval has no nonpositive member in any of those recurrence coordinates. -/
structure FirstZero (m j : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  zero : U m t j = 0
  earlier : ∀ i < j, 0 < U m t i
  below : ∀ s : ℝ, 0 ≤ s → s < t → ∀ i ≤ j, 0 < U m s i

theorem firstZero_unique {m j : ℕ} {a b : ℝ}
    (ha : FirstZero m j a) (hb : FirstZero m j b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := hb.below a ha.pos.le h j le_rfl
    linarith [ha.zero]
  · exact h
  · have := ha.below b hb.pos.le h j le_rfl
    linarith [hb.zero]

theorem firstZero_at_m {m : ℕ} (hm : 0 < m) : FirstZero m m 1 := by
  refine ⟨zero_lt_one, ?_, ?_, ?_⟩
  · rw [U_at_m hm, sub_self]
  · intro i hi
    rw [U_initial hi]
    exact zero_lt_one
  · intro s _ hsi i hi
    rcases lt_or_eq_of_le hi with h|rfl
    · rw [U_initial h]
      exact zero_lt_one
    · rw [U_at_m hm]
      linarith

private theorem zero_on_interval {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (hb : 0 ≤ b) (h0 : 0 ≤ f 0) (h1 : f b ≤ 0) :
    ∃ a ∈ Icc (0:ℝ) b, f a = 0 :=
  intermediate_value_Icc' hb hf.continuousOn ⟨h1,h0⟩

theorem firstZero_step {m j : ℕ} (hm : 2 ≤ m) (hj : m ≤ j) {s : ℝ}
    (hs : FirstZero m j s) : ∃ t < s, FirstZero m (j+1) t := by
  let f : ℝ → ℝ := fun t => U m t (j+1)
  have hc : Continuous f := continuous_U _ _
  have f0 : f 0 = 1 := U_parameter_zero _ _
  have fs : f s < 0 := by
    change U m s (j+1) < 0
    rw [U_step (by omega : 0 < m) (by omega : m ≤ j+1), hs.zero, zero_sub]
    exact neg_neg_of_pos (mul_pos hs.pos (hs.earlier _ (by omega)))
  let Z := Icc (0:ℝ) s ∩ {t | f t = 0}
  have hZc : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hZn : Z.Nonempty := by
    obtain ⟨y, hy, he⟩ := zero_on_interval hc hs.pos.le (by rw [f0]; norm_num) fs.le
    exact ⟨y, hy, he⟩
  obtain ⟨t, ht, htmin⟩ := hZc.exists_isMinOn hZn continuous_id.continuousOn
  have ht0 : 0 < t := by
    have h := ht.1.1
    by_contra! h'
    have te : t = 0 := le_antisymm h' h
    have hz : f t = 0 := ht.2
    rw [te, f0] at hz
    norm_num at hz
  have hts : t < s := by
    by_contra! h
    have hz : f t = 0 := ht.2
    have te : t = s := le_antisymm ht.1.2 h
    rw [te] at hz
    linarith
  refine ⟨t, hts, ht0, ht.2, ?_, ?_⟩
  · intro i hi
    exact hs.below t ht0.le hts i (by omega)
  · intro y hy hyt i hi
    rcases lt_or_eq_of_le hi with hil|rfl
    · exact hs.below y hy (hyt.trans hts) i (by omega)
    · change 0 < f y
      by_contra! hfy
      obtain ⟨z, hz, hzero⟩ := zero_on_interval hc hy (by rw [f0]; norm_num) hfy
      have hzZ : z ∈ Z := ⟨⟨hz.1, hz.2.trans (hyt.trans hts).le⟩, hzero⟩
      have htz : t ≤ z := isMinOn_iff.mp htmin z hzZ
      exact (not_le_of_gt hyt) (htz.trans hz.2)

theorem exists_firstZero {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, ∃ t, FirstZero m (m+k) t := by
  intro k
  induction k with
  | zero => exact ⟨1, firstZero_at_m (by omega)⟩
  | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, _, ht⟩ := firstZero_step hm (by omega) hs
      exact ⟨t, ht⟩

noncomputable def threshold {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : ℝ :=
  Classical.choose (exists_firstZero hm k)

theorem threshold_firstZero {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    FirstZero m (m+k) (threshold hm k) :=
  Classical.choose_spec (exists_firstZero hm k)

theorem threshold_succ_lt {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    threshold hm (k+1) < threshold hm k := by
  obtain ⟨t, ht, hz⟩ := firstZero_step hm (by omega : m ≤ m+k) (threshold_firstZero hm k)
  have he := firstZero_unique hz (threshold_firstZero hm (k+1))
  simpa only [← he] using ht

theorem threshold_strictAnti {m : ℕ} (hm : 2 ≤ m) : StrictAnti (threshold hm) :=
  strictAnti_nat_of_succ_lt (threshold_succ_lt hm)

#print axioms firstZero_step
#print axioms threshold_strictAnti

end
end BoundedRay
