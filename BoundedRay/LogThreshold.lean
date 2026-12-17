import BoundedRay.PhaseLimit
import BoundedRay.AlphaCross
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Logarithmic growth of the exact crossover radii -/

namespace BoundedRay
open Finset Set Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem half_le_sin {x : ℝ} (h : 0<x) (h1 : x≤1) : x/2≤sin x := by
  have hc : x^3≤x := by
    simpa using pow_le_pow_of_le_one h.le h1 (show 1≤(3:ℕ) by decide)
  linarith [sin_gt_sub_cube h]

theorem U_antitone_until_zero {m J : ℕ} (hm : 2≤m) {t : ℝ} (ht : FirstZero m J t)
    {i j : ℕ} (hij : i≤j) (hj : j≤J) : U m t j≤U m t i := by
  apply antitone_prefix hij
  intro k hk
  by_cases h : k+1<m
  · rw [U_initial h,U_initial (by omega : k<m)]
  · rw [U_step (by omega : 0<m) (by omega : m≤k+1)]
    exact sub_le_self _ (mul_nonneg ht.pos.le (ht.earlier _ (by omega)).le)

theorem U_step_lower_at_root {m J : ℕ} (hm : 2≤m) {t : ℝ}
    (ht : FirstZero m J t) (hcrit : criticalT m≤t) {k : ℕ}
    (hkm : m≤k+2) (hkJ : k+2≤J) :
    criticalT m*U m t k≤U m t (k+1) := by
  have h := U_antitone_until_zero hm ht (show k+2-m≤k by omega) (by omega : k≤J)
  have he := U_step (by omega : 0<m) (show m≤(k+1)+1 by omega) t
  have hu : 0≤U m t (k+2) := by
    rcases lt_or_eq_of_le hkJ with hh|hh
    · exact (ht.earlier _ hh).le
    · rw [hh,ht.zero]
  have hmul := (mul_le_mul_of_nonneg_right hcrit (ht.earlier k (by omega)).le).trans
    (mul_le_mul_of_nonneg_left h ht.pos.le)
  linarith

theorem firstZero_amplitude {m J : ℕ} (hm : 2≤m) {z : ℝ} (hs : SineSafe m z)
    (hroot : FirstZero m J (trialT m z))
    (hJ : 4*m≤J) (hzsmall : 3*(m:ℝ)*z≤1) (hrle : trialR m z≤1) :
    let N := J-(m-1)
    (((criticalT m)^(2*m+1))/2)*(trialR m z)^N ≤ U m (trialT m z) N ∧
      U m (trialT m z) N ≤ (8*(m:ℝ))*(trialR m z)^N := by
  let N := J-(m-1)
  let K := J-3*m
  let t := trialT m z
  let r := trialR m z
  have hJ0 : 0<J := by omega
  have hz := hs.pos
  have hr : 0<r := trialR_pos hm hz hs.small
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hm2 : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hlow := firstZero_phase_lower hm hz hs.small hJ0 hroot hs.lower
  have hhigh := firstZero_phase_upper hm hz hs.small hroot hs.upper
  have hKJ : K<J := by dsimp [K]; omega
  have hNJ : N<J := by dsimp [N]; omega
  have hKN : K≤N := by dsimp [K,N]; omega
  have hKN_eq : N-K=2*m+1 := by dsimp [K,N]; omega
  have hKcast : (K:ℝ)=(J:ℝ)-3*(m:ℝ) := by
    dsimp [K]
    rw [Nat.cast_sub (by omega : 3*m≤J)]
    push_cast
    ring
  have hNcast : (N:ℝ)=(J:ℝ)-(m:ℝ)+1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : m-1≤J),Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
    ring
  have hDen : 0 < sin ((1/2:ℝ)*z) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hs.small])
  have hNangle : ((N:ℝ)+1/2)*z<π := by
    rw [hNcast]
    nlinarith
  have hNd : π-((N:ℝ)+1/2)*z≤2*(m:ℝ)*z := by
    rw [hNcast]
    nlinarith
  have hNum : sin (((N:ℝ)+1/2)*z)≤2*(m:ℝ)*z := by
    rw [← sin_pi_sub]
    exact (sin_le (by linarith)).trans hNd
  have hz1 : z/2≤1 := by nlinarith
  have hD : z/4≤sin ((1/2:ℝ)*z) := by
    convert half_le_sin (x := z/2) (by positivity) hz1 using 1 <;> ring
  have hup_seq : U m t N≤trialSeq m (1/2) z N := by
    apply recurrence_dominates (J := N+1) hm (criticalT_pos hm |>.le.trans hs.above.le)
    · intro i hi
      apply trialSeq_pos hm hz (by norm_num : 0<(1/2:ℝ)) hs.small
      have hh : (i:ℝ)≤(N:ℝ) := by exact_mod_cast (by omega : i≤N)
      exact (mul_le_mul_of_nonneg_right (by linarith : (i:ℝ)+1/2≤(N:ℝ)+1/2) hz.le).trans_lt hNangle
    · intro _ h
      exact U_step (by omega) h _
    · exact fun _ h => trialSeq_step hm hz hs.small h
    · intro k hk _
      rw [U_initial hk,U_initial (by omega : k<m),one_mul,mul_one]
      exact hs.upper k hk
    · rw [U_zero_index,trialSeq_zero hz (by norm_num : 0<(1/2:ℝ)) (by nlinarith [hs.small])]
    · omega
  have hup : U m t N≤(8*(m:ℝ))*r^N := by
    apply hup_seq.trans
    unfold trialSeq
    apply (div_le_iff₀ hDen).mpr
    change r^N*sin (((N:ℝ)+1/2)*z) ≤ 8*(m:ℝ)*r^N*sin ((1/2:ℝ)*z)
    have htmp := (mul_le_mul_of_nonneg_left hD (by positivity : 0≤8*(m:ℝ)))
    have hh : sin (((N:ℝ)+1/2)*z) ≤ 8*(m:ℝ)*sin ((1/2:ℝ)*z) := by linarith
    have := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le N)
    nlinarith
  have hKlow : (m:ℝ)*z≤π-((K:ℝ)+(m:ℝ))*z := by
    rw [hKcast]
    have hmul := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤(m:ℝ) by linarith) hz.le
    nlinarith only [hhigh,hmul]
  have hKhigh : π-((K:ℝ)+(m:ℝ))*z≤3*(m:ℝ)*z := by
    rw [hKcast]
    nlinarith only [hlow]
  have hkpos : 0<π-((K:ℝ)+(m:ℝ))*z := (mul_pos hm0 hz).trans_le hKlow
  have hKsin : (m:ℝ)*z/2≤sin (((K:ℝ)+(m:ℝ))*z) := by
    rw [← sin_pi_sub]
    exact (div_le_div_of_nonneg_right hKlow (by norm_num : (0:ℝ)≤2)).trans
      (half_le_sin hkpos (hKhigh.trans hzsmall))
  have hkseq : trialSeq m (m:ℝ) z K≤U m t K := by
    apply recurrence_dominates hm (criticalT_pos hm |>.le.trans hs.above.le) hroot.earlier
    · exact fun _ h => trialSeq_step hm hz hs.small h
    · intro _ h
      exact U_step (by omega) h _
    · intro k hk _
      rw [U_initial hk,U_initial (by omega : k<m),one_mul,mul_one]
      exact hs.lower k hk
    · rw [trialSeq_zero hz hm0 hs.small,U_zero_index]
    · exact hKJ
  have hkBound : r^K/2≤U m t K := by
    apply le_trans _ hkseq
    unfold trialSeq
    apply (le_div_iff₀ (sin_pos_of_pos_of_lt_pi (mul_pos hm0 hz) hs.small)).mpr
    change (r^K/2)*sin ((m:ℝ)*z)≤r^K*sin (((K:ℝ)+(m:ℝ))*z)
    have he := (div_le_div_of_nonneg_right (sin_le (mul_pos hm0 hz).le) (by norm_num : (0:ℝ)≤2)).trans hKsin
    have := mul_le_mul_of_nonneg_left he (pow_nonneg hr.le K)
    nlinarith
  have hiter : (criticalT m)^(2*m+1)*U m t K≤U m t N := by
    have h := geometric_lower (y := U m t) (criticalT_pos hm).le K (N-K)
       (fun i hi => by
        apply U_step_lower_at_root hm hroot hs.above.le
        · dsimp [K] at *; omega
        · omega)
    rw [show K+(N-K)=N by omega,hKN_eq] at h
    exact h
  have hrpow := pow_le_pow_of_le_one hr.le hrle hKN
  have hmul := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hrpow (by norm_num : (0:ℝ)≤2)).trans hkBound)
    (pow_nonneg (criticalT_pos hm).le (2*m+1))
  refine ⟨?_,hup⟩
  nlinarith [hmul.trans hiter]

theorem tendsto_shift_ratio (a b : ℕ) :
    Tendsto (fun n : ℕ => (((n+a:ℕ):ℝ)/((n+b:ℕ):ℝ))) atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ => ((n+b:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat b)
  have h := (tendsto_const_nhds (x := (a:ℝ)-(b:ℝ))).div_atTop hx
  have hh := h.const_add (1:ℝ)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hne : ((n+b:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : n+b≠0)
  field_simp [hne] <;> push_cast <;> ring

theorem tendsto_log_threshold_div :
    ∀ {m : ℕ} (hm : 2≤m),
      Tendsto (fun n : ℕ => log (T hm n)/(n:ℝ)) atTop (𝓝 (-log (base m))) := by
  intro m hm
  obtain ⟨θ,ht,hh⟩ := phase_exists hm
  let ζ := fun n : ℕ => θ (n+(m-2))
  have hζ := ht.comp (tendsto_add_atTop_nat (m-2))
  have hsafe := (tendsto_add_atTop_nat (m-2)).eventually hh
  have hR := (trialR_tendsto hm).comp hζ
  have hLogR : Tendsto (fun n : ℕ => log (trialR m (ζ n))) atTop (𝓝 (log (base m))) :=
    (continuousAt_log (base_pos hm).ne').tendsto.comp hR
  have h₀ := hζ.mono_right (show RightZero≤𝓝 0 from inf_le_left)
  have hsmall : ∀ᶠ n in atTop, 3*(m:ℝ)*ζ n≤1 := by
    have h := (h₀.const_mul (3*(m:ℝ)))
    rw [mul_zero] at h
    exact (h.eventually_lt_const zero_lt_one).mono (fun _ hp => hp.le)
  have hrle : ∀ᶠ n in atTop, trialR m (ζ n)≤1 :=
    (hR.eventually_lt_const (base_lt_one hm)).mono fun _ h => h.le
  let L := (criticalT m)^(2*m+1)/2
  let H := 8*(m:ℝ)
  have hL : 0<L := div_pos (pow_pos (criticalT_pos hm) _) (by norm_num)
  have hH : 0<H := by
    dsimp [H]
    exact mul_pos (by norm_num) (by exact_mod_cast (by omega : 0<m))
  have hband :
      ∀ᶠ n : ℕ in atTop,
        -((log H)/(n:ℝ)+(((n+(m-1):ℕ):ℝ)/(n:ℝ))*log (trialR m (ζ n)))≤log (T hm n)/(n:ℝ) ∧
          log (T hm n)/(n:ℝ)≤-((log L)/(n:ℝ)+(((n+(m-1):ℕ):ℝ)/(n:ℝ))*log (trialR m (ζ n))) := by
    filter_upwards [hsafe,hsmall,hrle,eventually_ge_atTop (4*m)] with n hs hsz hrl hn
    let J := m+(n+(m-2))
    let N := J-(m-1)
    have hJn : 4*m≤J := by dsimp [J]; omega
    have hhj := threshold_firstZero hm (n+(m-2))
    change SineSafe m (ζ n) ∧ trialT m (ζ n)=threshold hm (n+(m-2)) at hs
    rw [← hs.2] at hhj
    have hb := firstZero_amplitude hm hs.1 hhj hJn hsz hrl
    change L*(trialR m (ζ n))^N ≤ U m (trialT m (ζ n)) N ∧
      U m (trialT m (ζ n)) N ≤ H*(trialR m (ζ n))^N at hb
    have en : N=n+(m-1) := by dsimp [N,J]; omega
    have hU : 0<U m (trialT m (ζ n)) N := hhj.earlier _ (by dsimp [N,J]; omega)
    have hR0 := trialR_pos hm hs.1.pos hs.1.small
    have hRlow := log_le_log (mul_pos hL (pow_pos hR0 _)) hb.1
    have hRup := log_le_log hU hb.2
    rw [log_mul hL.ne' (pow_ne_zero _ hR0.ne'),log_pow] at hRlow
    rw [log_mul hH.ne' (pow_ne_zero _ hR0.ne'),log_pow] at hRup
    rw [threshold_reciprocal,one_div,log_inv,
      show n+m-1-1=n+(m-2) by omega, ← hs.2, show n+m-1=N by dsimp [N,J]; omega]
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have clear (c : ℝ) :
        -(c/(n:ℝ)+(N:ℝ)/(n:ℝ)*log (trialR m (ζ n)))*(n:ℝ) =
          -(c+(N:ℝ)*log (trialR m (ζ n))) := by
      field_simp [hn0.ne'] <;> ring
    constructor
    · apply (le_div_iff₀ hn0).mpr
      rw [← en,clear]
      linarith
    · apply (div_le_iff₀ hn0).mpr
      rw [← en,clear]
      linarith
  have hlim (c : ℝ) :
      Tendsto (fun n : ℕ =>
        -((log c)/(n:ℝ)+(((n+(m-1):ℕ):ℝ)/(n:ℝ))*log (trialR m (ζ n))))
        atTop (𝓝 (-log (base m))) := by
    have h := ((tendsto_const_nhds (x := log c)).div_atTop
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).add
        ((by simpa using tendsto_shift_ratio (m-1) 0 :
          Tendsto (fun n : ℕ => (((n+(m-1):ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1)).mul hLogR)
    simpa using h.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim H) (hlim L)
    (hband.mono fun _ h => h.1) (hband.mono fun _ h=>h.2)

#print axioms firstZero_amplitude
#print axioms tendsto_log_threshold_div

end
end BoundedRay
