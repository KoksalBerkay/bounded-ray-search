import BoundedRay.LogThreshold

/-! # The sharp competitive-ratio gap
This theorem concerns the canonical capped-schedule model. Its equivalence to
the deterministic star-search trajectories is proved in the manuscript.
-/

namespace BoundedRay
open Finset Set Filter Real
open scoped Topology
noncomputable section

def possible (m : ℕ) (ρ : ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (a : Vec n), Feasible m ρ x a}

def optHalf (m : ℕ) (ρ : ℝ) : ℝ := sInf (possible m ρ)

def optimalIndex {m : ℕ} (hm : 2≤m) (ρ : ℝ) : ℕ :=
  if h : 1≤ρ then Classical.choose (exists_index hm h) else 0

def canonicalRatio (m : ℕ) (ρ : ℝ) : ℝ := 1+2*optHalf m ρ

theorem optimalIndex_spec {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1≤ρ) :
    T hm (optimalIndex hm ρ)≤ρ ∧ ρ<T hm (optimalIndex hm ρ+1) := by
  unfold optimalIndex
  rw [dite_eq_left hρ]
  exact Classical.choose_spec (exists_index hm hρ)

theorem optHalf_bracket {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1≤ρ) :
    eigVal hm (optimalIndex hm ρ+m-1)≤optHalf m ρ ∧
      optHalf m ρ<eigVal hm (optimalIndex hm ρ+m) := by
  obtain ⟨n,x,hlo,hhi,hl,hh,_,hFeas,hmin⟩ := optimal_capped_schedule hm hρ
  have he : n=optimalIndex hm ρ := index_unique hm ⟨hl,hh⟩ (optimalIndex_spec hm hρ)
  have least : IsLeast (possible m ρ) x := by
    refine ⟨⟨n,_,hFeas⟩,?_⟩
    rintro y ⟨k,b,hb⟩
    exact hmin k y b hb
  have hopt : optHalf m ρ=x := least.csInf_eq
  simpa only [← he,hopt] using And.intro hlo hhi

theorem optimalIndex_tends {m : ℕ} (hm : 2≤m) :
    Tendsto (optimalIndex hm) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (T hm k)] with ρ hρ
  have hr : 1≤ρ := by
    rw [← T_zero hm]
    exact ((T_strictMono hm).monotone (Nat.zero_le k)).trans hρ
  have hi := optimalIndex_spec hm hr
  by_contra! hc
  have ht := (T_strictMono hm).monotone (show optimalIndex hm ρ+1≤k by omega)
  exact (not_lt_of_ge (ht.trans hρ)) hi.2

theorem log_over_optimalIndex {m : ℕ} (hm : 2≤m) :
    Tendsto (fun ρ => log ρ/(optimalIndex hm ρ:ℝ)) atTop (𝓝 (-log (base m))) := by
  have hn := optimalIndex_tends hm
  have hn' := (tendsto_add_atTop_nat 1).comp hn
  have hl := (tendsto_log_threshold_div hm).comp hn
  have hu := (tendsto_log_threshold_div hm).comp hn'
  have hu' := (tendsto_shift_ratio 1 0).comp hn
  have hLimit₁ := hu.mul hu'
  rw [mul_one] at hLimit₁
  have hLimit₂ : Tendsto (fun ρ => log (T hm (optimalIndex hm ρ+1))/(optimalIndex hm ρ:ℝ))
      atTop (𝓝 (-log (base m))) := by
    apply hLimit₁.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop (1:ℕ))] with ρ hρ
    simp only [Function.comp_apply,Nat.add_zero]
    have hn0 : (optimalIndex hm ρ:ℝ)≠0 := by exact_mod_cast (by omega : optimalIndex hm ρ≠0)
    have hnp : ((optimalIndex hm ρ+1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : optimalIndex hm ρ+1≠0)
    field_simp [hn0,hnp]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hLimit₂ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    have hi := (optimalIndex_spec hm hρ).1
    exact div_le_div_of_nonneg_right (log_le_log (R_pos hm _) hi) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    have hi := (optimalIndex_spec hm hρ).2
    exact div_le_div_of_nonneg_right
      (log_le_log (zero_lt_one.trans_le hρ) hi.le) (Nat.cast_nonneg _)

theorem scaled_eig_gap_shift {m : ℕ} (hm : 2≤m) (b : ℕ) (hb : 0<b) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(criticalMu m-eigVal hm (n+b))) atTop
      (𝓝 (π^2 * (criticalMu m*((m:ℝ)*((m:ℝ)-1)/2)))) := by
  have h := (scaled_reciprocal_gap hm).comp (tendsto_add_atTop_nat (b-1))
  have hg := ((tendsto_shift_ratio 0 (m+(b-1))).pow 2).mul h
  simp only [one_pow,one_mul] at hg
  apply hg.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n _hn
  simp only [Function.comp_apply,Nat.add_zero]
  have e : m+(n+(b-1))=n+(m+(b-1)) := by omega
  rw [e,eigVal_of_pos hm (by omega : 0<n+b),show n+b-1=n+(b-1) by omega]
  have hne : ((n+(m+(b-1)):ℕ):ℝ)≠0 := by
    exact_mod_cast (by omega : n+(m+(b-1))≠0)
  have hm' : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hb' : (1:ℝ)≤(b:ℝ) := by exact_mod_cast (by omega : 1≤b)
  have hc : (n:ℝ)+((m:ℝ)+((b:ℝ)-1)) ≠ 0 :=
    ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  field_simp [hne,hc] <;> ring

theorem scaled_optHalf_gap {m : ℕ} (hm : 2≤m) :
    Tendsto (fun ρ => (optimalIndex hm ρ:ℝ)^2 * (criticalMu m-optHalf m ρ)) atTop
      (𝓝 (π^2 * (criticalMu m*((m:ℝ)*((m:ℝ)-1)/2)))) := by
  have hn := optimalIndex_tends hm
  have hl := (scaled_eig_gap_shift hm m (by omega)).comp hn
  have hu := (scaled_eig_gap_shift hm (m-1) (by omega)).comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (optHalf_bracket hm hρ).2.le _)
      (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    have x := (optHalf_bracket hm hρ).1
    rw [show optimalIndex hm ρ+m-1=optimalIndex hm ρ+(m-1) by omega] at x
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left x _) (sq_nonneg _)

/-- The leading constant of the deterministic bounded-star ratio gap, for
arbitrary finite ray count. All logs are natural. -/
theorem sharp_canonical_ratio_gap {m : ℕ} (hm : 2≤m) :
    Tendsto (fun ρ => (log ρ)^2*((1+2*criticalMu m)-canonicalRatio m ρ)) atTop
      (𝓝 (criticalMu m*(m:ℝ)*((m:ℝ)-1)*π^2*(log ((m:ℝ)/((m-1:ℕ):ℝ)))^2)) := by
  have h := (((log_over_optimalIndex hm).pow 2).mul (scaled_optHalf_gap hm)).const_mul (2:ℝ)
  have he : (m:ℝ)/((m-1:ℕ):ℝ)=(base m)⁻¹ := by rw [base,inv_div]
  rw [he,log_inv]
  have hc : 2*((-log (base m))^2*(π^2*(criticalMu m*((m:ℝ)*((m:ℝ)-1)/2)))) =
      criticalMu m*(m:ℝ)*((m:ℝ)-1)*π^2*(-log (base m))^2 := by ring
  rw [hc] at h
  apply h.congr'
  filter_upwards [(optimalIndex_tends hm).eventually (eventually_ge_atTop (1:ℕ))] with ρ hρ
  have hn0 : (optimalIndex hm ρ:ℝ)≠0 := by exact_mod_cast (by omega : optimalIndex hm ρ≠0)
  unfold canonicalRatio
  field_simp [hn0] <;> ring

#print axioms optHalf_bracket
#print axioms sharp_canonical_ratio_gap

end
end BoundedRay
