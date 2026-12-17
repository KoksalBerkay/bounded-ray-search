import BoundedRay.Frontiers
import BoundedRay.Pointwise

/-! # Exact ratio and sharp asymptotics over all finite frontier runs -/

namespace BoundedRay
open Filter Real
open scoped Topology
noncomputable section

/-- Competitive ratio as an infimum over arbitrary finite admissible runs.
The excursion encoding is used only at radii greater than one. -/
def deterministicRatio (m : ℕ) (ρ : ℝ) : ℝ :=
  1+2*sInf {x : ℝ | ∃ ds, Frontiers.Run ρ x false 0 (List.replicate m 1) ds}

theorem finite_run_optimum {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1<ρ) :
    IsLeast {x : ℝ | ∃ ds, Frontiers.Run ρ x false 0 (List.replicate m 1) ds}
      (optHalf m ρ) := by
  obtain ⟨n,x,hlo,hhi,hl,hh,hR, hRun, hLeast⟩ :=
    Frontiers.optimal_deterministic_runs hm hρ
  have hn : n=optimalIndex hm ρ := index_unique hm ⟨hl,hh⟩ (optimalIndex_spec hm hρ.le)
  subst n
  let hx := (eigVal_lower_lt hm (optimalIndex hm ρ)).trans_le hlo
  let ho := (eigVal_lower_lt hm (optimalIndex hm ρ)).trans_le (optHalf_bracket hm hρ.le).1
  have hRx : R hm hx=ρ := hR
  have hRo : R hm ho=ρ := optHalf_reach hm hρ.le
  have he : x=optHalf m ρ := by
    rcases lt_trichotomy x (optHalf m ρ) with h | h | h
    · have hlt := R_strictMono hm hx ho h
      rw [hRx,hRo] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact h
    · have hlt := R_strictMono hm ho hx h
      rw [hRx,hRo] at hlt
      exact (lt_irrefl _ hlt).elim
  rw [←he]
  refine ⟨hRun,?_⟩
  rintro y ⟨ds,h⟩
  exact hLeast y ds h

theorem deterministicRatio_eq {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1<ρ) :
    deterministicRatio m ρ=canonicalRatio m ρ := by
  unfold deterministicRatio canonicalRatio
  rw [(finite_run_optimum hm hρ).csInf_eq]

theorem sharp_deterministic_ratio_gap {m : ℕ} (hm : 2≤m) :
    Tendsto (fun ρ => (log ρ)^2*((1+2*criticalMu m)-deterministicRatio m ρ)) atTop
      (𝓝 (criticalMu m*(m:ℝ)*((m:ℝ)-1)*π^2*(log ((m:ℝ)/((m-1:ℕ):ℝ)))^2)) := by
  apply (sharp_canonical_ratio_gap hm).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with ρ hρ
  rw [deterministicRatio_eq hm hρ]

#print axioms finite_run_optimum
#print axioms deterministicRatio_eq
#print axioms sharp_deterministic_ratio_gap

end
end BoundedRay
