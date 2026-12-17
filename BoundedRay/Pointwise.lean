import BoundedRay.UniqueProfile
import Mathlib.Topology.Ultrafilter

/-! # Pointwise convergence of the optimal bounded search itinerary -/

namespace BoundedRay
open Finset Set Filter
open scoped Topology
noncomputable section

theorem optHalf_reach {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1≤ρ) :
    let n := optimalIndex hm ρ
    let hx := (eigVal_lower_lt hm n).trans_le (optHalf_bracket hm hρ).1
    R hm hx=ρ := by
  let n := optimalIndex hm ρ
  have hn := optimalIndex_spec hm hρ
  obtain ⟨x,hlo,hhi,hR⟩ := R_root_of_thresholds hm hn.1 hn.2
  have hmin := R_global_optimal hm hlo hhi
  dsimp only at hmin
  rw [hR] at hmin
  have hleast : IsLeast (possible m ρ) x := by
    obtain ⟨a,ha⟩ := hmin.1
    refine ⟨⟨n,a,ha⟩,?_⟩
    rintro y ⟨k,b,hb⟩
    exact hmin.2 k y b hb
  let hx := (eigVal_lower_lt hm n).trans_le (optHalf_bracket hm hρ).1
  change R hm hx=ρ
  exact (R_parameter_congr hm hleast.csInf_eq).trans hR

def trajectory {m : ℕ} (hm : 2≤m) (ρ : ℝ) : ℕ → ℝ :=
  if hρ : 1≤ρ then
    let n := optimalIndex hm ρ
    let hx := (eigVal_lower_lt hm n).trans_le (optHalf_bracket hm hρ).1
    pad ρ (fun i => ρ*V hm hx i)
  else fun _ => 0

theorem trajectory_spec {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1≤ρ) :
    BoseTerminal m (optimalIndex hm ρ) ρ (trajectory hm ρ) ∧
      psum (trajectory hm ρ) (m-1)=optHalf m ρ ∧
      ∀ i, 1≤trajectory hm ρ i := by
  let n := optimalIndex hm ρ
  let x := optHalf m ρ
  have hl := (optHalf_bracket hm hρ).1
  let hx := (eigVal_lower_lt hm n).trans_le hl
  have hR : R hm hx=ρ := optHalf_reach hm hρ
  have hb := candidate_bose hm hx
  have hsum := (candidate_eq hm hx).1
  have hf := candidate_feasible hm hx (V_cap_of_cut hm hx hl)
  rw [hR] at hb hsum hf
  unfold trajectory
  rw [dite_eq_left hρ]
  refine ⟨hb,hsum,?_⟩
  intro i
  by_cases hi : i<optimalIndex hm ρ
  · simpa only [pad,dite_eq_left hi] using (hf.1 ⟨i,hi⟩).1
  · simp only [pad,dite_eq_right hi]
    exact hρ

theorem eigVal_tends_critical {m : ℕ} (hm : 2≤m) :
    Tendsto (eigVal hm) atTop (𝓝 (criticalMu m)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto (fun n => (threshold hm n)⁻¹) atTop (𝓝 (criticalT m)⁻¹)
  exact (threshold_tends_critical hm).inv₀ (criticalT_pos hm).ne'

theorem optHalf_tends_critical {m : ℕ} (hm : 2≤m) :
    Tendsto (optHalf m) atTop (𝓝 (criticalMu m)) := by
  have hi := optimalIndex_tends hm
  have hl := (eigVal_tends_critical hm).comp ((tendsto_add_atTop_nat (m-1)).comp hi)
  have hh := (eigVal_tends_critical hm).comp ((tendsto_add_atTop_nat m).comp hi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    simpa only [Function.comp_apply, show optimalIndex hm ρ+(m-1)=optimalIndex hm ρ+m-1 by omega]
      using (optHalf_bracket hm hρ).1
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    exact (optHalf_bracket hm hρ).2.le

theorem eventual_trajectory_start {m : ℕ} (hm : 2≤m) :
    ∀ᶠ ρ : ℝ in atTop,
      trajectory hm ρ (m-1)=optHalf m ρ*(trajectory hm ρ 0-1) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (optimalIndex_tends hm).eventually (eventually_ge_atTop (1:ℕ))] with ρ hρ hn
  have hs := trajectory_spec hm hρ
  rw [← hs.2.1]
  exact hs.1.1.1 (by have h : 1≤optimalIndex hm ρ := hn; omega)

theorem eventual_trajectory_step {m : ℕ} (hm : 2≤m) (i : ℕ) :
    ∀ᶠ ρ : ℝ in atTop,
      trajectory hm ρ (i+m)=optHalf m ρ*(trajectory hm ρ (i+1)-trajectory hm ρ i) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (optimalIndex_tends hm).eventually (eventually_ge_atTop (i+2))] with ρ hρ hn
  have hs := trajectory_spec hm hρ
  rw [← hs.2.1]
  exact hs.1.1.2 i (by have h : i+2≤optimalIndex hm ρ := hn; omega)

def trajectoryInit {m : ℕ} (hm : 2≤m) (ρ : ℝ) : Vec (m-1) :=
  takeVec (m-1) (trajectory hm ρ)

theorem trajectory_from_initial_limit {m : ℕ} (hm : 2≤m) {L : Filter ℝ} [NeBot L]
    (hL : L≤atTop) {b : Vec (m-1)} (hb : Tendsto (trajectoryInit hm) L (𝓝 b)) :
    ∀ i, Tendsto (fun ρ => trajectory hm ρ i) L (𝓝 (limitProfile m i)) := by
  have hμ := (optHalf_tends_critical hm).mono_left hL
  have hex : ∀ i : ℕ, ∃ t : ℝ, Tendsto (fun ρ => trajectory hm ρ i) L (𝓝 t) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
        by_cases hi : i<m-1
        · exact ⟨b ⟨i,hi⟩,tendsto_pi_nhds.mp hb ⟨i,hi⟩⟩
        · rcases eq_or_lt_of_le (Nat.le_of_not_gt hi) with e|h
          · obtain ⟨c,hc⟩ := ih 0 (by omega)
            refine ⟨criticalMu m*(c-1),?_⟩
            rw [← e]
            exact (hμ.mul (hc.sub_const 1)).congr' (((eventual_trajectory_start hm).filter_mono hL).mono (fun _ h => h.symm))
          · let j := i-m
            have he : j+m=i := by dsimp [j]; omega
            obtain ⟨c,hc⟩ := ih j (by dsimp [j]; omega)
            obtain ⟨d,hd⟩ := ih (j+1) (by dsimp [j]; omega)
            refine ⟨criticalMu m*(d-c),?_⟩
            rw [← he]
            exact (hμ.mul (hd.sub hc)).congr' (((eventual_trajectory_step hm j).filter_mono hL).mono (fun _ h => h.symm))
  choose a ha using hex
  have hpsum : ∀ k, Tendsto (fun ρ => psum (trajectory hm ρ) k) L (𝓝 (psum a k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simpa only [psum_succ] using ih.add (ha k)
  have hsum : psum a (m-1)=criticalMu m := by
    apply tendsto_nhds_unique (hpsum (m-1))
    apply hμ.congr'
    filter_upwards [(eventually_ge_atTop (1:ℝ)).filter_mono hL] with ρ hρ
    exact (trajectory_spec hm hρ).2.1.symm
  have ha0 : ∀ i, 0≤a i := by
    intro i
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0:ℝ))) (ha i)
    filter_upwards [(eventually_ge_atTop (1:ℝ)).filter_mono hL] with ρ hρ
    exact zero_le_one.trans ((trajectory_spec hm hρ).2.2 i)
  have hstart : a (m-1)=criticalMu m*(a 0-1) := by
    exact tendsto_nhds_unique (ha (m-1)) ((hμ.mul ((ha 0).sub_const 1)).congr'
      (((eventual_trajectory_start hm).filter_mono hL).mono (fun _ h => h.symm)))
  have hrec : ∀ i, a (i+m)=criticalMu m*(a (i+1)-a i) := by
    intro i
    exact tendsto_nhds_unique (ha (i+m)) ((hμ.mul ((ha (i+1)).sub (ha i))).congr'
      (((eventual_trajectory_step hm i).filter_mono hL).mono (fun _ h => h.symm)))
  have huni := critical_profile_unique hm ha0 hsum hstart hrec
  intro i
  rw [← huni i]
  exact ha i

/-- The selected optimal excursion depths converge at every fixed index as
the capped radius increases. The result is normalized to lower bound 1. -/
theorem optimal_trajectory_pointwise {m : ℕ} (hm : 2≤m) (i : ℕ) :
    Tendsto (fun ρ => trajectory hm ρ i) atTop (𝓝 (limitProfile m i)) := by
  let S : Set (Vec (m-1)) := {a | ∀ j, a j ∈ Icc (0:ℝ) (criticalMu m)}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmem : ∀ᶠ ρ in atTop, trajectoryInit hm ρ ∈ S := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ
    have hs := trajectory_spec hm hρ
    intro j
    have hl := value_le_psum (f := trajectory hm ρ) j.isLt
      (fun l _ => zero_le_one.trans (hs.2.2 l))
    rw [hs.2.1] at hl
    have hupper := (optHalf_bracket hm hρ).2.trans (eigVal_lt_criticalMu hm _)
    exact ⟨zero_le_one.trans (hs.2.2 j.val),hl.trans hupper.le⟩
  have hb : Tendsto (trajectoryInit hm) atTop (𝓝 (takeVec (m-1) (limitProfile m))) := by
    apply hS.tendsto_nhds_of_unique_mapClusterPt hmem
    intro b _ hb
    obtain ⟨U,hU,hUl⟩ := mapClusterPt_iff_ultrafilter.mp hb
    have hAll := trajectory_from_initial_limit hm hU hUl
    funext j
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp hUl j) (hAll j.val)
  exact trajectory_from_initial_limit hm le_rfl hb i

#print axioms optimal_trajectory_pointwise

end
end BoundedRay
