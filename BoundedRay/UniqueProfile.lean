import BoundedRay.Harmonic

/-! # The unique nonnegative trajectory satisfying every equality at the
critical half ratio. -/

namespace BoundedRay
open Finset Set Filter Real
noncomputable section

def expansionBase (m : ℕ) : ℝ := (base m)⁻¹
def profileSlope (m : ℕ) : ℝ := (m:ℝ)/(((m-1:ℕ):ℝ)^2)
def limitProfile (m : ℕ) (i : ℕ) : ℝ :=
  (m:ℝ)*((i:ℝ)+(m:ℝ))/(((m-1:ℕ):ℝ)^2)*(expansionBase m)^i

theorem k_real {m : ℕ} (hm : 2≤m) : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one]

theorem expansionBase_eq {m : ℕ} (_hm : 2≤m) :
    expansionBase m=(m:ℝ)/((m-1:ℕ):ℝ) := by
  rw [expansionBase,base,inv_div]

theorem qk {m : ℕ} (hm : 2≤m) : expansionBase m*((m-1:ℕ):ℝ)=(m:ℝ) := by
  rw [expansionBase_eq hm]
  exact div_mul_cancel₀ _ (by exact_mod_cast (by omega : m-1≠0))

theorem criticalMu_mul_base_pow {m : ℕ} (hm : 2≤m) :
    criticalMu m*(base m)^(m-1)=(m:ℝ) := by
  unfold criticalMu criticalT
  rw [one_sub_base hm]
  have h : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  field_simp [h,pow_ne_zero _ (base_pos hm).ne']

theorem criticalMu_mul_base_pow_m {m : ℕ} (hm : 2≤m) :
    criticalMu m*(base m)^m=((m-1:ℕ):ℝ) := by
  have he : (base m)^m=(base m)^(m-1)*base m := by
    rw [← pow_succ,show m-1+1=m by omega]
  rw [he,← mul_assoc,criticalMu_mul_base_pow hm,base,mul_comm]
  exact div_mul_cancel₀ _ (by exact_mod_cast (by omega : m≠0))

theorem criticalMu_eq_expansion {m : ℕ} (hm : 2≤m) :
    criticalMu m=(m:ℝ)*(expansionBase m)^(m-1) := by
  rw [expansionBase,inv_pow,← div_eq_mul_inv]
  exact (eq_div_iff (pow_ne_zero _ (base_pos hm).ne')).mpr (criticalMu_mul_base_pow hm)

theorem profile_sum {m : ℕ} (hm : 2≤m) :
    psum (limitProfile m) (m-1)=criticalMu m := by
  let k := ((m-1:ℕ):ℝ)
  let q := expansionBase m
  let B := profileSlope m
  have hk : 0<k := by dsimp [k]; exact_mod_cast (by omega : 0<m-1)
  have hkq : k*q=m := by rw [mul_comm]; exact qk hm
  let v : ℕ → ℝ := fun i => (i:ℝ)*q^i
  have htel : ∀ i, limitProfile m i = (B*k)*(v (i+1)-v i) := by
    intro i
    have hc : k*((i:ℝ)+1)*q-k*(i:ℝ)=(i:ℝ)+(m:ℝ) := by
      have hh := congrArg (fun x : ℝ => x*(i:ℝ)) hkq
      have hkk : k=(m:ℝ)-1 := k_real hm
      nlinarith only [hkq,hh,mul_sub (i:ℝ) (m:ℝ) 1,congrArg (fun x : ℝ => x*(i:ℝ)) hkk]
    change (m:ℝ)*((i:ℝ)+(m:ℝ))/k^2*q^i =
      (B*k)*(((i+1:ℕ):ℝ)*q^(i+1)-(i:ℝ)*q^i)
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    calc
      (m:ℝ)*((i:ℝ)+(m:ℝ))/k^2*q^i = B*((i:ℝ)+(m:ℝ))*q^i := by
        dsimp [B,profileSlope,k]
        ring
      _ = (B*k)*(((i:ℝ)+1)*(q^i*q)-(i:ℝ)*q^i) := by
        rw [← hc]
        ring
  rw [psum_congr (fun i _ => htel i), psum_mul_left]
  have hs : ∀ j, psum (fun i => v (i+1)-v i) j = v j-v 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [psum_succ,ih]; ring
  rw [hs,criticalMu_eq_expansion hm]
  dsimp only [B,profileSlope,v]
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  change ((m:ℝ)/k^2*k)*(k*q^(m-1))=(m:ℝ)*q^(m-1)
  have hk' : (m:ℝ)-1≠0 := k_real hm ▸ hk.ne'
  field_simp [hk.ne',hk'] <;> ring

/-- The selected unbounded equality sequence is unique among all nonnegative
sequences with the two startup equations and the infinite tight recurrence. -/
theorem critical_profile_unique {m : ℕ} (hm : 2≤m) {a : ℕ → ℝ}
    (hpos : ∀ i, 0≤a i) (hs : psum a (m-1)=criticalMu m)
    (hstart : a (m-1)=criticalMu m*(a 0-1))
    (hrec : ∀ i, a (i+m)=criticalMu m*(a (i+1)-a i)) :
    ∀ i, a i=limitProfile m i := by
  let b := base m
  let q := expansionBase m
  let f : ℕ → ℝ := fun i => b^i*a i
  have hb : 0<b := base_pos hm
  have hμ : 0<criticalMu m := inv_pos.mpr (criticalT_pos hm)
  have hfR : ∀ i, f (i+m) = (((m-1:ℕ):ℝ)*b^i)*(a (i+1)-a i) := by
    intro i
    dsimp [f]
    rw [hrec,pow_add]
    calc
      b^i*b^m*(criticalMu m*(a (i+1)-a i)) =
          (criticalMu m*b^m)*b^i*(a (i+1)-a i) := by ring
      _ = _ := by rw [show b=base m by rfl,criticalMu_mul_base_pow_m hm]
  have hbM : (m:ℝ)*b=((m-1:ℕ):ℝ) := by
    dsimp [b,base]
    rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast (by omega : m≠0))]
  have hf : Harmonic m f := by
    intro i
    rw [hfR]
    change (m:ℝ)*(b^(i+1)*a (i+1)) =
      ((m:ℝ)-1)*(b^i*a i)+(((m-1:ℕ):ℝ)*b^i)*(a (i+1)-a i)
    rw [← k_real hm,pow_succ]
    calc
      (m:ℝ)*(b^i*b*a (i+1)) = ((m:ℝ)*b)*b^i*a (i+1) := by ring
      _ = _ := by rw [hbM]; ring
  have ha_inc : ∀ i, a i≤a (i+1) := by
    intro i
    have h := hpos (i+m)
    rw [hrec] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hμ)
  have hfpos : ∀ i, 0≤f i := fun i => mul_nonneg (pow_nonneg hb.le _) (hpos _)
  have hfgeom : ∀ i, base m*f i≤f (i+1) := by
    intro i
    change b*(b^i*a i)≤b^(i+1)*a (i+1)
    rw [pow_succ]
    calc
      b*(b^i*a i) = b^i*b*a i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha_inc i) (mul_nonneg (pow_nonneg hb.le _) hb.le)
  let A := f 0
  let B := f 1-f 0
  let Bstar := profileSlope m
  have hAff : ∀ i, f i=A+(i:ℝ)*B := harmonic_affine hm hf hfpos hfgeom
  have h0 : A=a 0 := by simp [A,f]
  have hq_mul : q*b=1 := inv_mul_cancel₀ hb.ne'
  have ha : ∀ i, a i=q^i*(A+(i:ℝ)*B) := by
    intro i
    rw [← hAff i]
    change a i=q^i*(b^i*a i)
    rw [← mul_assoc,← mul_pow,hq_mul,one_pow,one_mul]
  have hAB : A=B+q := by
    have h := hAff (m-1)
    change b^(m-1)*a (m-1)=A+((m-1:ℕ):ℝ)*B at h
    rw [hstart, ← mul_assoc, mul_comm (b^(m-1)), criticalMu_mul_base_pow hm, ← h0] at h
    have hqk : q*((m-1:ℕ):ℝ)=(m:ℝ) := qk hm
    have he : ((m-1:ℕ):ℝ)*(A-B-q)=0 := by
      rw [k_real hm] at *
      nlinarith only [h,hqk]
    have hn0 : ((m-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : m-1≠0)
    have h := (mul_eq_zero.mp he).resolve_left hn0
    linarith
  have hStar : Bstar*(m:ℝ)=Bstar+q := by
    have hqk : q*((m-1:ℕ):ℝ)=(m:ℝ) := qk hm
    have hn0 : ((m-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : m-1≠0)
    have he : Bstar*((m-1:ℕ):ℝ)=q := by
      apply mul_right_cancel₀ hn0
      rw [hqk]
      dsimp [Bstar,profileSlope]
      have hn0' : (m:ℝ)-1≠0 := k_real hm ▸ hn0
      field_simp [hn0,hn0'] <;> ring
    rw [k_real hm] at he
    linarith
  let w : ℕ → ℝ := fun i => q^i*((i:ℝ)+1)
  have hdiff : ∀ i, a i-limitProfile m i=(B-Bstar)*w i := by
    intro i
    rw [ha i,hAB]
    change q^i*(B+q+(i:ℝ)*B)-(m:ℝ)*((i:ℝ)+(m:ℝ))/(((m-1:ℕ):ℝ)^2)*q^i =
      (B-Bstar)*(q^i*((i:ℝ)+1))
    have h1 : (m:ℝ)*((i:ℝ)+(m:ℝ))/(((m-1:ℕ):ℝ)^2) =
        Bstar*(i:ℝ)+(Bstar+q) := by
      rw [← hStar]
      dsimp [Bstar,profileSlope]
      ring
    rw [h1]
    ring
  have hz : (B-Bstar)*psum w (m-1)=0 := by
    rw [← psum_mul_left,psum_congr (fun i _ => (hdiff i).symm),psum_sub,hs,profile_sum hm,sub_self]
  have hwp : 0<psum w (m-1) := by
    have h0p : 0<w 0 := by simp [w]
    exact h0p.trans_le (value_le_psum (by omega : 0<m-1) (fun j _ =>
      mul_nonneg (pow_nonneg (inv_pos.mpr hb).le _) (by positivity)))
  have hbEq := (mul_eq_zero.mp hz).resolve_right hwp.ne'
  exact fun i => sub_eq_zero.mp (by rw [hdiff,hbEq,zero_mul])

#print axioms profile_sum
#print axioms critical_profile_unique

end
end BoundedRay
