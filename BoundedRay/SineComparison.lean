import BoundedRay.Trig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The real sine comparison at the first positive polynomial zero -/

namespace BoundedRay
open Finset Set Filter Real
open scoped Topology
noncomputable section

def trialSeq (m : ℕ) (a z : ℝ) (i : ℕ) : ℝ :=
  (trialR m z)^i * sin (((i:ℝ)+a)*z) / sin (a*z)

theorem sin_linear_right {a : ℝ} (ha : 0<a) :
    Tendsto (fun z => sin (a*z)/z) RightZero (𝓝 a) := by
  have h := (sinc_quad ha).tendsto_one.const_mul a
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_right_pos] with z hz
  unfold sincScale
  field_simp [ha.ne',hz.ne'] <;> ring

theorem trialSeq_limit {m : ℕ} (hm : 2≤m) {a : ℝ} (ha : 0<a) (i : ℕ) :
    Tendsto (fun z => trialSeq m a z i) RightZero (𝓝 ((base m)^i * ((i:ℝ)+a)/a)) := by
  have h1 := sin_linear_right (a := (i:ℝ)+a) (by positivity)
  have h2 := sin_linear_right ha
  have h := (((trialR_tendsto hm).pow i).mul h1).div h2 ha.ne'
  apply h.congr'
  filter_upwards [eventually_right_pos] with z hz
  change (trialR m z ^ i * (sin (((i : ℝ) + a) * z) / z)) / (sin (a * z) / z) =
    trialR m z ^ i * sin (((i : ℝ) + a) * z) / sin (a * z)
  by_cases hs : sin (a*z)=0
  · simp [hs]
  · field_simp [hz.ne',hs] <;> ring

private theorem eventually_bounded_forall {α : Type*} {l : Filter α} {P : ℕ → α → Prop}
    (N : ℕ) (h : ∀ i<N, ∀ᶠ z in l, P i z) : ∀ᶠ z in l, ∀ i<N, P i z := by
  induction N with
  | zero => exact Filter.Eventually.of_forall (fun _ _ hi => (Nat.not_lt_zero _ hi).elim)
  | succ N ih =>
      filter_upwards [ih (fun i hi => h i (by omega)),h N (by omega)] with z hz hlast
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
      · exact hz i hh
      · exact hlast

theorem trialSeq_initial_lower {m : ℕ} (hm : 2≤m) :
    ∀ᶠ z in RightZero, ∀ k, k+1<m → trialSeq m (m:ℝ) z (k+1)≤trialSeq m (m:ℝ) z k := by
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hh : ∀ k<m, ∀ᶠ z in RightZero,
      trialSeq m (m:ℝ) z (k+1)≤trialSeq m (m:ℝ) z k := by
    intro k _
    apply ((trialSeq_limit hm hm0 (k+1)).eventually_lt (trialSeq_limit hm hm0 k) ?_).mono
      (fun _ h => h.le)
    rw [pow_succ, Nat.cast_add,Nat.cast_one]
    apply div_lt_div_of_pos_right _ hm0
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (pow_pos (base_pos hm) _)
    unfold base
    rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,div_mul_eq_mul_div]
    apply (div_lt_iff₀ hm0).mpr
    nlinarith
  exact (eventually_bounded_forall m hh).mono (fun _ hz k hk => hz k (by omega))

theorem trialSeq_initial_upper {m : ℕ} (hm : 2≤m) :
    ∀ᶠ z in RightZero, ∀ k, k+1<m → trialSeq m (1/2) z k≤trialSeq m (1/2) z (k+1) := by
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have ha : 0<(1/2:ℝ) := by norm_num
  have hh : ∀ k<m-1, ∀ᶠ z in RightZero,
      trialSeq m (1/2) z k≤trialSeq m (1/2) z (k+1) := by
    intro k hk
    apply ((trialSeq_limit hm ha k).eventually_lt (trialSeq_limit hm ha (k+1)) ?_).mono
      (fun _ h => h.le)
    rw [pow_succ, Nat.cast_add,Nat.cast_one]
    apply div_lt_div_of_pos_right _ ha
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (pow_pos (base_pos hm) _)
    unfold base
    rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,div_mul_eq_mul_div]
    apply (lt_div_iff₀ hm0).mpr
    have hc : ((k:ℝ)+2)≤(m:ℝ) := by exact_mod_cast (by omega : k+2≤m)
    nlinarith
  exact (eventually_bounded_forall (m-1) hh).mono (fun _ hz k hk => hz k (by omega))

theorem trialR_pos {m : ℕ} (hm : 2≤m) {z : ℝ} (hz : 0<z) (hsmall : (m:ℝ)*z<π) :
    0<trialR m z := by
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hm1 : 0<((m-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<m-1)
  have hmle : ((m-1:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast (Nat.sub_le m 1)
  have ht := sin_pos_of_pos_of_lt_pi (mul_pos hm0 hz) hsmall
  rw [trialR_eq_ratio hm hz ht.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hm1 hz)
    ((mul_le_mul_of_nonneg_right hmle hz.le).trans_lt hsmall)) ht

theorem trialSeq_zero {m : ℕ} {a z : ℝ} (hz : 0<z) (ha : 0<a) (hsmall : a*z<π) :
    trialSeq m a z 0=1 := by
  simp only [trialSeq,pow_zero,one_mul,Nat.cast_zero,zero_add]
  exact div_self (sin_pos_of_pos_of_lt_pi (mul_pos ha hz) hsmall).ne'

theorem trialSeq_pos {m : ℕ} (hm : 2≤m) {a z : ℝ} (hz : 0<z) (ha : 0<a)
    (hsmall : (m:ℝ)*z<π) {i : ℕ} (hi : ((i:ℝ)+a)*z<π) :
    0<trialSeq m a z i := by
  have hai : a*z≤((i:ℝ)+a)*z := by
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i]) hz.le
  unfold trialSeq
  exact div_pos (mul_pos (pow_pos (trialR_pos hm hz hsmall) _)
    (sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hz) hi))
    (sin_pos_of_pos_of_lt_pi (mul_pos ha hz) (hai.trans_lt hi))

theorem trialSeq_step {m : ℕ} (hm : 2≤m) {a z : ℝ} (hz : 0<z)
    (hsmall : (m:ℝ)*z<π) {k : ℕ} (hk : m≤k+1) :
    trialSeq m a z (k+1) = trialSeq m a z k-trialT m z*trialSeq m a z (k+1-m) := by
  let r := trialR m z
  let l := k+1-m
  let M := (m:ℝ)*z
  let B := ((m-1:ℕ):ℝ)*z
  let φ := ((l:ℝ)+a)*z
  let S := sin z/sin M
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hs : sin M≠0 := (sin_pos_of_pos_of_lt_pi (mul_pos hm0 hz) hsmall).ne'
  have rSin : r*sin M=sin B := by
    dsimp [r,M,B]
    rw [trialR_eq_ratio hm hz hs,div_mul_cancel₀ _ hs]
  have cosB : cos B = r*cos M+S := by
    have he : M-B=z := by
      dsimp [M,B]
      rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
      ring
    have hh := sin_sub M B
    rw [he] at hh
    dsimp [S,r]
    rw [trialR_eq_ratio hm hz hs]
    change cos B=sin B/sin M*cos M+sin z/sin M
    field_simp [hs]
    nlinarith
  have htrig : r*sin (φ+M)=sin (φ+B)-S*sin φ := by
    calc
      r*sin (φ+M)=sin φ*(r*cos M)+cos φ*(r*sin M) := by rw [sin_add]; ring
      _=sin (φ+B)-S*sin φ := by rw [rSin,sin_add,cosB]; ring
  have hk1 : k+1=l+m := by dsimp [l]; omega
  have he : k=l+(m-1) := by dsimp [l]; omega
  have hφM : (((k+1:ℕ):ℝ)+a)*z=φ+M := by
    dsimp [φ,M]
    rw [hk1,Nat.cast_add]
    ring
  have hφB : ((k:ℝ)+a)*z=φ+B := by
    dsimp [φ,B]
    rw [he,Nat.cast_add]
    ring
  have hparam : trialT m z=r^(m-1)*S := trialT_eq_ratio hm hz hs
  unfold trialSeq
  rw [hφM,hφB,pow_succ]
  change r^k*r*sin (φ+M)/sin (a*z)=_ 
  rw [mul_assoc,htrig,hparam]
  change r^k*(sin (φ+B)-S*sin φ)/sin (a*z)=
    r^k*sin (φ+B)/sin (a*z)-r^(m-1)*S*(r^l*sin φ/sin (a*z))
  rw [he,pow_add]
  ring

theorem trialSeq_first_failed {m : ℕ} (hm : 2≤m) {a z : ℝ} (hz : 0<z) (ha : 0<a)
    (hsmall : (m:ℝ)*z<π) (hasmall : (a+1)*z<π) :
    let K := ⌈π/z-a⌉₊
    0<K ∧ (∀ i<K,0<trialSeq m a z i) ∧ trialSeq m a z K≤0 ∧
      π≤((K:ℝ)+a)*z ∧ ((K:ℝ)+a)*z<π+z := by
  let K := ⌈π/z-a⌉₊
  have he : 0<π/z-a := by
    have hh := (lt_div_iff₀ hz).mpr hasmall
    linarith
  have hK0 : 0<K := Nat.ceil_pos.mpr he
  have hK1 : π/z-a≤(K:ℝ) := Nat.le_ceil _
  have hK2 : (K:ℝ)<π/z-a+1 := Nat.ceil_lt_add_one he.le
  have hright : ((K:ℝ)+a)*z < π+z := by
    have h : (K:ℝ)+a<(π+z)/z := by
      rw [add_div,div_self hz.ne']
      linarith
    exact (lt_div_iff₀ hz).mp h
  have hleft : π≤((K:ℝ)+a)*z := (div_le_iff₀ hz).mp (by linarith)
  refine ⟨hK0, ?_, ?_, hleft, hright⟩
  · intro j hj
    have h := Nat.lt_ceil.mp hj
    have hmul : ((j:ℝ)+a)*z<π := (lt_div_iff₀ hz).mp (by linarith)
    exact trialSeq_pos hm hz ha hsmall hmul
  · have hsin : sin (((K:ℝ)+a)*z)≤0 := by
      rw [show ((K:ℝ)+a)*z=(((K:ℝ)+a)*z-π)+π by ring, sin_add_pi]
      apply neg_nonpos.mpr
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith [pi_pos])
    have hd := sin_pos_of_pos_of_lt_pi (mul_pos ha hz)
      (by nlinarith : a*z<π)
    unfold trialSeq
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (trialR_pos hm hz hsmall).le _) hsin) hd.le

theorem firstZero_phase_lower {m J : ℕ} (hm : 2≤m) {z : ℝ} (hz : 0<z)
    (hsmall : (m:ℝ)*z<π)
    (hJ : 0<J) (hroot : FirstZero m J (trialT m z))
    (hinit : ∀ k,k+1<m → trialSeq m (m:ℝ) z (k+1)≤trialSeq m (m:ℝ) z k) :
    π≤((J:ℝ)+(m:ℝ))*z := by
  by_contra! contra
  let k := J-1
  have hk : k<J := by dsimp [k]; omega
  have hAstep := fun d hd => trialSeq_step hm (a := (m:ℝ)) hz hsmall (k := d) hd
  have hh : ∀ d, d+1<m → d<J →
      trialSeq m (m:ℝ) z (d+1)*U m (trialT m z) d ≤
        U m (trialT m z) (d+1)*trialSeq m (m:ℝ) z d := by
    intro d hd _
    rw [U_initial hd,U_initial (by omega : d<m),mul_one,one_mul]
    exact hinit d hd
  have h := recurrence_cross hm hroot.pos.le hroot.earlier hAstep
    (fun _ hs => U_step (by omega : 0<m) hs _) hh k hk
  have e : k+1=J := by dsimp [k]; omega
  rw [e,hroot.zero,zero_mul] at h
  have hpos := trialSeq_pos hm hz (by exact_mod_cast (by omega : 0<m) : 0<(m:ℝ)) hsmall contra
  exact (not_le_of_gt (mul_pos hpos (hroot.earlier k hk))) h

theorem firstZero_phase_upper {m J : ℕ} (hm : 2≤m) {z : ℝ} (hz : 0<z)
    (hsmall : (m:ℝ)*z<π)
    (hroot : FirstZero m J (trialT m z))
    (hinit : ∀ k,k+1<m → trialSeq m (1/2) z k≤trialSeq m (1/2) z (k+1)) :
    (J:ℝ)*z<π+z/2 := by
  let K := ⌈π/z-(1/2:ℝ)⌉₊
  have hsmall' : ((1/2:ℝ)+1)*z<π := by
    have hm' : (2:ℝ)≤m := by exact_mod_cast hm
    nlinarith
  obtain ⟨hK,hB,hB0,_,hB1⟩ := trialSeq_first_failed hm hz (by norm_num : 0<(1/2:ℝ)) hsmall hsmall'
  change 0<K at hK
  change ∀ i<K, 0<trialSeq m (1/2) z i at hB
  change trialSeq m (1/2) z K≤0 at hB0
  change ((K:ℝ)+(1/2:ℝ))*z<π+z at hB1
  have hJK : J≤K := by
    by_contra! contra
    let k := K-1
    have hk : k<K := by dsimp [k]; omega
    have hstep := fun d hd => trialSeq_step hm (a := (1/2:ℝ)) hz hsmall (k := d) hd
    have hh : ∀ d, d+1<m → d<K →
        U m (trialT m z) (d+1)*trialSeq m (1/2) z d ≤
          trialSeq m (1/2) z (d+1)*U m (trialT m z) d := by
      intro d hd _
      rw [U_initial hd,U_initial (by omega : d<m),mul_one,one_mul]
      exact hinit d hd
    have h := recurrence_cross hm hroot.pos.le hB
      (fun _ hs => U_step (by omega : 0<m) hs _) hstep hh k hk
    have e : k+1=K := by dsimp [k]; omega
    rw [e] at h
    exact (not_le_of_gt (mul_pos (hroot.earlier _ contra) (hB k hk)))
      (h.trans (mul_nonpos_of_nonpos_of_nonneg hB0 (hroot.earlier k (hk.trans contra)).le))
  have hcast : (J:ℝ)≤(K:ℝ) := by exact_mod_cast hJK
  nlinarith

#print axioms firstZero_phase_lower
#print axioms firstZero_phase_upper

end
end BoundedRay
