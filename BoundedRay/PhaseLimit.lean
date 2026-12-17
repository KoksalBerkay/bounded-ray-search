import BoundedRay.SineComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The first twelve terms of the asymptotic chain are not assumptions:
the chosen phases actually parametrize the first zeros for all large indices. -/

namespace BoundedRay
open Finset Set Filter Real
open scoped Topology
noncomputable section

structure SineSafe (m : ℕ) (z : ℝ) : Prop where
  pos : 0<z
  small : (m:ℝ)*z<π
  above : criticalT m<trialT m z
  lower : ∀ k, k+1<m → trialSeq m (m:ℝ) z (k+1)≤trialSeq m (m:ℝ) z k
  upper : ∀ k, k+1<m → trialSeq m (1/2) z k≤trialSeq m (1/2) z (k+1)

theorem eventually_sineSafe {m : ℕ} (hm : 2≤m) :
    ∀ᶠ z in RightZero, SineSafe m z := by
  have ht : Tendsto (fun z : ℝ => (m:ℝ)*z) RightZero (𝓝 0) := by
    simpa using right_id.const_mul (m:ℝ)
  filter_upwards [eventually_right_pos,ht.eventually_lt_const pi_pos,
    trialT_eventually_above hm,trialSeq_initial_lower hm,trialSeq_initial_upper hm]
      with z h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

theorem exists_threshold_le_trial {m : ℕ} (hm : 2≤m) {z : ℝ} (hz : SineSafe m z) :
    ∃ k, threshold hm k≤trialT m z := by
  let K := ⌈π/z-(1/2:ℝ)⌉₊
  have hs : ((1/2:ℝ)+1)*z<π := by
    have hc : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    nlinarith [hz.small,hz.pos]
  obtain ⟨hK,hB,hB0,_,_⟩ :=
    trialSeq_first_failed hm hz.pos (by norm_num : 0<(1/2:ℝ)) hz.small hs
  change 0<K at hK
  change ∀ i<K,0<trialSeq m (1/2) z i at hB
  change trialSeq m (1/2) z K≤0 at hB0
  have hKm : m≤K := by
    have hd := (lt_div_iff₀ hz.pos).mpr hz.small
    have hh : m-1<K := Nat.lt_ceil.mpr (by
      rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
      linarith)
    omega
  let k := K-m
  have e : m+k=K := by dsimp [k]; omega
  refine ⟨k,?_⟩
  by_contra! h
  have hZ := threshold_firstZero hm k
  have hpos : 0<trialT m z := (criticalT_pos hm).trans hz.above
  have hu : ∀ i≤K,0<U m (trialT m z) i :=
    fun i hi => hZ.below _ hpos.le h i (by rwa [e])
  have hi : ∀ d, d+1<m → d<K →
      U m (trialT m z) (d+1)*trialSeq m (1/2) z d≤
        trialSeq m (1/2) z (d+1)*U m (trialT m z) d := by
    intro d hd _
    rw [U_initial hd,U_initial (by omega : d<m),one_mul,mul_one]
    exact hz.upper d hd
  let i := K-1
  have hik : i<K := by dsimp [i]; omega
  have cross := recurrence_cross hm hpos.le hB
    (fun _ hs => U_step (by omega : 0<m) hs _) (fun d hd => trialSeq_step hm hz.pos hz.small (k := d) hd)
    hi i hik
  rw [show i+1=K by dsimp [i]; omega] at cross
  exact (not_le_of_gt (mul_pos (hu K le_rfl) (hB i hik)))
    (cross.trans (mul_nonpos_of_nonpos_of_nonneg hB0 (hu i hik.le).le))

theorem threshold_tends_critical {m : ℕ} (hm : 2≤m) :
    Tendsto (threshold hm) atTop (𝓝 (criticalT m)) := by
  have hb : BddBelow (range (threshold hm)) :=
    ⟨criticalT m, by rintro _ ⟨k,rfl⟩; exact (criticalT_lt_threshold hm k).le⟩
  have hl := tendsto_atTop_ciInf (threshold_strictAnti hm).antitone hb
  have h₁ : criticalT m≤⨅ k, threshold hm k :=
    le_ciInf (fun k => (criticalT_lt_threshold hm k).le)
  have h₂ : (⨅ k, threshold hm k)≤criticalT m := by
    by_contra! h
    obtain ⟨z,hs,hh⟩ := ((eventually_sineSafe hm).and
      ((trialT_tendsto hm).eventually_lt_const h)).exists
    obtain ⟨k,hk⟩ := exists_threshold_le_trial hm hs
    exact (not_lt_of_ge ((ciInf_le hb k).trans hk)) hh
  rwa [le_antisymm h₂ h₁] at hl

private theorem trialT_continuousOn {m : ℕ} (hm : 2≤m) {a b : ℝ} (ha : 0<a)
    (hb : (m:ℝ)*b<π) : ContinuousOn (trialT m) (Icc a b) := by
  let A := fun z : ℝ => sin (((m-1:ℕ):ℝ)*z)
  let B := fun z : ℝ => sin ((m:ℝ)*z)
  have hA : Continuous A := continuous_sin.comp (continuous_const.mul continuous_id)
  have hB : Continuous B := continuous_sin.comp (continuous_const.mul continuous_id)
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hpos : ∀ z ∈ Icc a b, 0<B z := by
    intro z hz
    exact sin_pos_of_pos_of_lt_pi (mul_pos hm0 (ha.trans_le hz.1))
      ((mul_le_mul_of_nonneg_left hz.2 hm0.le).trans_lt hb)
  have hcc := ((hA.continuousOn.div hB.continuousOn (fun z hz => (hpos z hz).ne')).pow (m-1)).mul
    (continuous_sin.continuousOn.div hB.continuousOn (fun z hz => (hpos z hz).ne'))
  apply hcc.congr
  intro z hz
  have hz0 := ha.trans_le hz.1
  rw [trialT_eq_ratio hm hz0 (hpos z hz).ne', trialR_eq_ratio hm hz0 (hpos z hz).ne']
  rfl

theorem phase_exists {m : ℕ} (hm : 2≤m) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop RightZero ∧
      ∀ᶠ k in atTop, SineSafe m (θ k) ∧ trialT m (θ k)=threshold hm k := by
  let C := (m:ℝ)*((m:ℝ)-1)/2/2
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have hc : 0<C := by dsimp [C]; exact div_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)) (by norm_num)
  have hc' : C<(m:ℝ)*((m:ℝ)-1)/2 := by dsimp [C] at *; linarith
  have hs := (eventually_sineSafe hm).and ((tNorm_quad hm).eventually_const_lt hc')
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hd0 : 0<d := hd
  let δ := d/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδd : δ<d := by dsimp [δ]; linarith
  have hδs : SineSafe m δ := (hsub ⟨hδ,hδd⟩).1
  have hh : ∀ᶠ k in atTop, threshold hm k<trialT m δ :=
    (threshold_tends_critical hm).eventually_lt_const hδs.above
  have hx : ∀ᶠ k in atTop, ∃ z, SineSafe m z ∧ trialT m z=threshold hm k ∧
      C<(tNorm m z-1)/z^2 := by
    apply hh.mono
    intro k hk
    have h := (trialT_tendsto hm).eventually_lt_const (criticalT_lt_threshold hm k)
    obtain ⟨a,hal,ha,hδa⟩ := (h.and (eventually_right_pos.and (right_id.eventually_lt_const hδ))).exists
    have hcont := trialT_continuousOn hm ha hδs.small
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hδa.le hcont ⟨hal.le,hk.le⟩
    have hgood := hsub ⟨ha.trans_le hz.1,hz.2.trans_lt hδd⟩
    exact ⟨z,hgood.1,he,hgood.2⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp hx
  let θ : ℕ → ℝ := fun k => if h : L≤k then Classical.choose (hL k h) else δ
  have hp : ∀ᶠ k in atTop, SineSafe m (θ k) ∧ trialT m (θ k)=threshold hm k ∧
      C<(tNorm m (θ k)-1)/(θ k)^2 := by
    apply (eventually_ge_atTop L).mono
    intro k hk
    dsimp [θ]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hL k hk)
  refine ⟨θ, ?_, hp.mono (fun k hk => ⟨hk.1,hk.2.1⟩)⟩
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : criticalT m<criticalT m*(1+C*ε^2) := by
      nlinarith [criticalT_pos hm,mul_pos hc (sq_pos_of_pos hε),
        mul_pos (criticalT_pos hm) (mul_pos hc (sq_pos_of_pos hε))]
    have hbd := (threshold_tends_critical hm).eventually_lt_const he
    filter_upwards [hp,hbd] with k hk hb
    rw [Real.dist_eq,sub_zero,abs_of_pos hk.1.pos]
    apply lt_of_not_ge
    intro hge
    have hq := (lt_div_iff₀ (sq_pos_of_pos hk.1.pos)).mp hk.2.2
    have hsq := pow_le_pow_left₀ hε.le hge 2
    have hlt : 1+C*ε^2<tNorm m (θ k) :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hsq hc.le) 1).trans_lt (by linarith)
    have hbad := mul_lt_mul_of_pos_left hlt (criticalT_pos hm)
    rw [← trialT, hk.2.1] at hbad
    exact (not_lt_of_ge hb.le) hbad
  · exact hp.mono (fun _ h => h.1.pos)

theorem phase_tendsto_pi {m : ℕ} (hm : 2≤m) {θ : ℕ → ℝ}
    (ht : Tendsto θ atTop RightZero)
    (hh : ∀ᶠ k in atTop, SineSafe m (θ k) ∧ trialT m (θ k)=threshold hm k) :
    Tendsto (fun k => ((m+k:ℕ):ℝ)*θ k) atTop (𝓝 π) := by
  have ht0 := ht.mono_right (show RightZero≤𝓝 0 from inf_le_left)
  have hlow : Tendsto (fun k => π-(m:ℝ)*θ k) atTop (𝓝 π) := by
    simpa using (ht0.const_mul (m:ℝ)).const_sub π
  have hhigh : Tendsto (fun k => π+θ k) atTop (𝓝 π) := by simpa using ht0.const_add π
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · apply hh.mono
    intro k h
    have hr := threshold_firstZero hm k
    rw [← h.2] at hr
    have hp := firstZero_phase_lower hm h.1.pos h.1.small (by omega : 0<m+k) hr h.1.lower
    nlinarith
  · apply hh.mono
    intro k h
    have hr := threshold_firstZero hm k
    rw [← h.2] at hr
    exact (firstZero_phase_upper hm h.1.pos h.1.small hr h.1.upper).le.trans
      (by linarith [h.1.pos])

theorem scaled_reciprocal_gap {m : ℕ} (hm : 2≤m) :
    Tendsto (fun k => (((m+k:ℕ):ℝ)^2)*(criticalMu m-(threshold hm k)⁻¹))
      atTop (𝓝 (π^2 * (criticalMu m*((m:ℝ)*((m:ℝ)-1)/2)))) := by
  obtain ⟨θ,ht,hh⟩ := phase_exists hm
  have hp := (phase_tendsto_pi hm ht hh).pow 2
  have hq := (trialT_gap_limit hm).comp ht
  apply (hp.mul hq).congr'
  filter_upwards [hh] with k h
  simp only [Function.comp_apply,h.2]
  field_simp [h.1.pos.ne'] <;> ring

#print axioms threshold_tends_critical
#print axioms scaled_reciprocal_gap

end
end BoundedRay
