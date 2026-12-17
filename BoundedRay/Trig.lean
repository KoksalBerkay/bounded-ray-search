import BoundedRay.Critical

/-! # The real-trigonometric critical perturbation
The coefficient is proved through three elementary applications of l'Hôpital
rather than by assuming a Taylor expansion.
-/

namespace BoundedRay
open Finset Set Filter Real
open scoped Topology
noncomputable section

abbrev RightZero := 𝓝[>] (0:ℝ)

theorem eventually_right_pos : ∀ᶠ z : ℝ in RightZero, 0<z :=
  self_mem_nhdsWithin

theorem right_id : Tendsto (fun z : ℝ => z) RightZero (𝓝 0) :=
  tendsto_id.mono_left inf_le_left

private theorem right_cont {f : ℝ → ℝ} (h : Continuous f) :
    Tendsto f RightZero (𝓝 (f 0)) :=
  h.continuousAt.continuousWithinAt

theorem cubic_sine_limit :
    Tendsto (fun z : ℝ => (sin z-z)/z^3) RightZero (𝓝 (-(1/6):ℝ)) := by
  have hh0 : Tendsto (fun z : ℝ => -cos z/(6:ℝ)) RightZero (𝓝 (-(1/6):ℝ)) := by
    have hc : Continuous (fun z : ℝ => -cos z / 6) := by fun_prop
    simpa [neg_div] using (right_cont hc)
  have hh1 : Tendsto (fun z : ℝ => -sin z/(6*z)) RightZero (𝓝 (-(1/6):ℝ)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun z => -cos z) (g' := fun _ => 6)
    · exact Filter.Eventually.of_forall (fun z => (hasDerivAt_sin z).neg)
    · exact Filter.Eventually.of_forall (fun z => by simpa using (hasDerivAt_id z).const_mul (6:ℝ))
    · exact Filter.Eventually.of_forall (fun _ => by norm_num)
    · have hc : Continuous (fun z : ℝ => -sin z) := by fun_prop
      simpa using (right_cont hc)
    · have hc : Continuous (fun z : ℝ => 6 * z) := by fun_prop
      simpa using (right_cont hc)
    · exact hh0
  have hh2 : Tendsto (fun z : ℝ => (cos z-1)/(3*z^2)) RightZero (𝓝 (-(1/6):ℝ)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun z => -sin z) (g' := fun z => 6*z)
    · exact Filter.Eventually.of_forall (fun z => (hasDerivAt_cos z).sub_const 1)
    · exact Filter.Eventually.of_forall (fun z => by
        convert ((hasDerivAt_id z).pow 2).const_mul (3:ℝ) using 1 <;> simp <;> ring)
    · exact eventually_right_pos.mono (fun z hz => by positivity)
    · have hc : Continuous (fun z : ℝ => cos z - 1) := by fun_prop
      simpa using (right_cont hc)
    · have hc : Continuous (fun z : ℝ => 3 * z ^ 2) := by fun_prop
      simpa using (right_cont hc)
    · exact hh1
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun z => cos z-1) (g' := fun z => 3*z^2)
  · exact Filter.Eventually.of_forall (fun z => (hasDerivAt_sin z).sub (hasDerivAt_id z))
  · exact Filter.Eventually.of_forall (fun z => by
      convert (hasDerivAt_id z).pow 3 using 1
      · rfl
      · change 3 * z ^ 2 = 3 * z ^ 2 * 1
        rw [mul_one])
  · exact eventually_right_pos.mono (fun z hz => by positivity)
  · have hc : Continuous (fun z : ℝ => sin z - z) := by fun_prop
    simpa using (right_cont hc)
  · have hc : Continuous (fun z : ℝ => z ^ 3) := by fun_prop
    simpa using (right_cont hc)
  · exact hh2

theorem mul_rightZero {a : ℝ} (ha : 0<a) :
    Tendsto (fun z : ℝ => a*z) RightZero RightZero := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa using (right_id.const_mul a)
  · exact eventually_right_pos.mono (fun _ hz => mul_pos ha hz)

def sincScale (a z : ℝ) : ℝ := sin (a*z)/(a*z)

/-- Second-order coefficient at zero, with the constant term normalized to 1. -/
def Quad (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun z => (f z-1)/z^2) RightZero (𝓝 c)

theorem sinc_quad {a : ℝ} (ha : 0<a) : Quad (sincScale a) (-(a^2/6)) := by
  have h := (cubic_sine_limit.comp (mul_rightZero ha)).const_mul (a^2)
  have he : a^2 * (-(1/6):ℝ) = -(a^2/6) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_right_pos] with z hz
  simp only [Function.comp_apply,sincScale]
  field_simp [ha.ne',hz.ne']

theorem Quad.tendsto_one {f : ℝ → ℝ} {a : ℝ} (h : Quad f a) :
    Tendsto f RightZero (𝓝 1) := by
  have ht := (right_id.pow 2).mul h
  have hh := ht.const_add (1:ℝ)
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_right_pos] with z hz
  field_simp [hz.ne'] <;> ring

theorem Quad.mul {f g : ℝ → ℝ} {a b : ℝ} (hf : Quad f a) (hg : Quad g b) :
    Quad (fun z => f z*g z) (a+b) := by
  have h := (Filter.Tendsto.mul hf hg.tendsto_one).add hg
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_right_pos] with z hz
  field_simp [hz.ne']
  ring

theorem Quad.div {f g : ℝ → ℝ} {a b : ℝ} (hf : Quad f a) (hg : Quad g b) :
    Quad (fun z => f z/g z) (a-b) := by
  have h := (hf.sub hg).div hg.tendsto_one one_ne_zero
  rw [div_one] at h
  have hgp : ∀ᶠ z in RightZero, 0<g z := hg.tendsto_one.eventually_const_lt zero_lt_one
  apply h.congr'
  filter_upwards [eventually_right_pos,hgp] with z hz hgz
  change ((f z - 1) / z ^ 2 - (g z - 1) / z ^ 2) / g z = (f z / g z - 1) / z ^ 2
  field_simp [hz.ne', hgz.ne'] <;> ring

theorem Quad.pow {f : ℝ → ℝ} {a : ℝ} (hf : Quad f a) (k : ℕ) :
    Quad (fun z => f z^k) ((k:ℝ)*a) := by
  induction k with
  | zero =>
      simpa [Quad] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) RightZero (𝓝 0))
  | succ k ih =>
      have h := ih.mul hf
      have e : (k:ℝ)*a+a=((k+1:ℕ):ℝ)*a := by push_cast; ring
      rw [e] at h
      simpa only [pow_succ] using h

def rNorm (m : ℕ) (z : ℝ) : ℝ := sincScale ((m-1:ℕ):ℝ) z/sincScale (m:ℝ) z

def tNorm (m : ℕ) (z : ℝ) : ℝ :=
  (rNorm m z)^(m-1) * (sincScale 1 z/sincScale (m:ℝ) z)

def trialR (m : ℕ) (z : ℝ) : ℝ := base m*rNorm m z

def trialT (m : ℕ) (z : ℝ) : ℝ := criticalT m*tNorm m z

theorem rNorm_quad {m : ℕ} (hm : 2≤m) :
    Quad (rNorm m) (((m:ℝ)^2-(((m-1:ℕ):ℝ)^2))/6) := by
  have h1 := sinc_quad (by exact_mod_cast (by omega : 0<m-1) : 0<((m-1:ℕ):ℝ))
  have h2 := sinc_quad (by exact_mod_cast (by omega : 0<m) : 0<(m:ℝ))
  have h := h1.div h2
  unfold rNorm
  convert h using 1 <;> ring

theorem tNorm_quad {m : ℕ} (hm : 2≤m) :
    Quad (tNorm m) ((m:ℝ)*((m:ℝ)-1)/2) := by
  have h1 := (rNorm_quad hm).pow (m-1)
  have h2 := (sinc_quad zero_lt_one).div
    (sinc_quad (by exact_mod_cast (by omega : 0<m) : 0<(m:ℝ)))
  have h := h1.mul h2
  unfold tNorm
  convert h using 1
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
  ring

theorem trialR_tendsto {m : ℕ} (hm : 2≤m) :
    Tendsto (trialR m) RightZero (𝓝 (base m)) := by
  simpa only [trialR,mul_one] using! (rNorm_quad hm).tendsto_one.const_mul (base m)

theorem trialT_tendsto {m : ℕ} (hm : 2≤m) :
    Tendsto (trialT m) RightZero (𝓝 (criticalT m)) := by
  simpa only [trialT,mul_one] using! (tNorm_quad hm).tendsto_one.const_mul (criticalT m)

theorem trialT_eventually_above {m : ℕ} (hm : 2≤m) :
    ∀ᶠ z in RightZero, criticalT m<trialT m z := by
  have hq := tNorm_quad hm
  have hc : 0<(m:ℝ)*((m:ℝ)-1)/2 := by
    have hh : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  filter_upwards [hq.eventually_const_lt hc,eventually_right_pos] with z hz hz0
  have h : 0<tNorm m z-1 := ((div_pos_iff.mp hz).resolve_right (by
    intro h; exact (not_lt_of_ge (sq_nonneg z)) h.2)).1
  unfold trialT
  nlinarith [criticalT_pos hm, mul_pos (criticalT_pos hm) h]

theorem trialR_eq_ratio {m : ℕ} (hm : 2≤m) {z : ℝ} (hz : 0<z)
    (hsm : sin ((m:ℝ)*z)≠0) :
    trialR m z=sin (((m-1:ℕ):ℝ)*z)/sin ((m:ℝ)*z) := by
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  have hm1 : ((m-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : m-1≠0)
  unfold trialR base rNorm sincScale
  have hm1' : (m:ℝ)-1≠0 := by
    have hh : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    linarith
  field_simp [hm0,hm1,hm1',hz.ne',hsm] <;> ring

theorem trialT_eq_ratio {m : ℕ} (hm : 2≤m) {z : ℝ} (hz : 0<z)
    (hsm : sin ((m:ℝ)*z)≠0) :
    trialT m z=(trialR m z)^(m-1)*(sin z/sin ((m:ℝ)*z)) := by
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  unfold trialT criticalT tNorm trialR
  rw [mul_pow,one_sub_base hm]
  have hs : (1/(m:ℝ))*(sincScale 1 z/sincScale (m:ℝ) z) = sin z/sin ((m:ℝ)*z) := by
    simp only [sincScale,one_mul]
    field_simp [hm0,hz.ne',hsm] <;> ring
  rw [← hs]
  ring

theorem trialT_gap_limit {m : ℕ} (hm : 2≤m) :
    Tendsto (fun z => (criticalMu m-(trialT m z)⁻¹)/z^2)
      RightZero (𝓝 (criticalMu m*((m:ℝ)*((m:ℝ)-1)/2))) := by
  have hq := tNorm_quad hm
  have h := (Filter.Tendsto.div hq hq.tendsto_one one_ne_zero).const_mul (criticalMu m)
  rw [div_one] at h
  have hn : ∀ᶠ z in RightZero, 0<tNorm m z :=
    hq.tendsto_one.eventually_const_lt zero_lt_one
  apply h.congr'
  filter_upwards [hn,eventually_right_pos] with z hn hz
  change (criticalT m)⁻¹ * ((tNorm m z - 1) / z ^ 2 / tNorm m z) =
    ((criticalT m)⁻¹ - (criticalT m * tNorm m z)⁻¹) / z ^ 2
  field_simp [(criticalT_pos hm).ne', hn.ne', hz.ne'] <;> ring

#print axioms tNorm_quad
#print axioms trialT_gap_limit

end
end BoundedRay
