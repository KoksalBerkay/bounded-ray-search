import BoundedRay.Polynomials

/-! # Exact identification of the original polynomial cutoffs -/

namespace BoundedRay
open Finset Set
noncomputable section

theorem normScale_eq_reciprocal {m N : ℕ} (hm : 2≤m) (hN : m-1≤N) :
    normScale hm N = 1 / U m (threshold hm (N-1)) N := by
  let t := threshold hm (N-1)
  have hn : 0<N := by omega
  have ht := (threshold_firstZero hm (N-1)).pos
  have hU : 0 < U m t N :=
    (threshold_firstZero hm (N-1)).earlier _ (by omega)
  have hs : psum (ext0 (eigVec hm N)) (m-1) =
      psum (U m t) N-psum (U m t) (N-(m-1)) := by
    rw [← psum_reflected hN (U m t)]
    apply psum_congr
    intro i hi
    have hh := hi.trans_le hN
    simp [ext0,dite_eq_left hh,eigVec,t]
  have hz : U m t (N+m-1)=0 := by
    rw [show N+m-1=m+(N-1) by omega]
    exact (threshold_firstZero hm _).zero
  have hrow := U_telescope (by omega : 0<m) t N
  rw [hz] at hrow
  have hp := U_telescope (by omega : 0<m) t (N-(m-1))
  rw [show N-(m-1)+m-1=N by omega] at hp
  rw [normScale,eigVal_of_pos hm hn,hs]
  change t⁻¹ / (psum (U m t) N-psum (U m t) (N-(m-1))) = 1/U m t N
  have he : t*(psum (U m t) N-psum (U m t) (N-(m-1))) = U m t N := by
    linarith
  have hsum : psum (U m t) N-psum (U m t) (N-(m-1)) ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    linarith
  change 0<t at ht
  rw [← he]
  field_simp [ht.ne',hsum]

theorem alpha_threshold {m : ℕ} (hm : 2≤m) (n : ℕ) :
    alphaSeq hm (n+m-1) n=T hm n := by
  let N := n+m-1
  have h : n<N := by dsimp [N]; omega
  have hw : eigVec hm N ⟨n,h⟩=1 := eigVec_last hm _ (by dsimp [N]; omega)
  change alphaSeq hm N n=eigVal hm N/head m (V hm (eigVal_lower_lt hm n))
  simp only [alphaSeq,pad,dite_eq_left h,hw,mul_one,normScale]
  congr 1
  rw [V_lower_eq_restrict]
  unfold head
  apply psum_congr
  intro i hi
  symm
  exact pad_restrict_of_tail _ _ (fun j hj => eigVec_last hm j (by dsimp [N] at *; omega))
    (hi.trans_le (by omega))

theorem alpha_next_threshold {m : ℕ} (hm : 2≤m) (n : ℕ) :
    alphaSeq hm (n+m) n=T hm (n+1) := by
  let N := n+m
  have h : n<N := by dsimp [N]; omega
  have hw : eigVec hm N ⟨n,h⟩=1 := eigVec_last hm _ (by dsimp [N]; omega)
  rw [T_next]
  change alphaSeq hm N n=eigVal hm N/head m (V hm (eigVal_upper_lt hm n))
  simp only [alphaSeq,pad,dite_eq_left h,hw,mul_one,normScale]
  congr 1
  rw [V_upper_eq_restrict]
  unfold head
  apply psum_congr
  intro i hi
  symm
  exact pad_restrict_of_tail _ _ (fun j hj => eigVec_last hm j (by dsimp [N] at *; omega))
    (hi.trans_le (by omega))

theorem threshold_reciprocal {m : ℕ} (hm : 2≤m) (n : ℕ) :
    T hm n=1/U m (threshold hm (n+m-1-1)) (n+m-1) := by
  have hn : n<n+m-1 := by omega
  have hw : eigVec hm (n+m-1) ⟨n,hn⟩=1 := eigVec_last hm _ (by
    change (n+m-1)-1-n<m
    omega)
  rw [← alpha_threshold,alphaSeq,pad,dite_eq_left hn,hw,mul_one]
  exact normScale_eq_reciprocal hm (by omega)

theorem candidate_bose {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) :
    let ρ := R hm hx
    let a : Vec n := fun i => ρ*V hm hx i
    BoseTerminal m n ρ (pad ρ a) := by
  dsimp only
  refine ⟨(bosePrefix_iff_rows hm _).mpr ?_, fun _ hj _ => ?_⟩
  · intro i hi
    rw [(candidate_eq hm hx).1, (candidate_eq hm hx).2 ⟨i,hi⟩]
    simp [pad,hi]
  · simp [pad,dite_eq_right (not_lt_of_ge hj)]

theorem candidate_ordered {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x)
    (hcut : eigVal hm (n+m-1)≤x) :
    OrderedInitial m (pad (R hm hx) (fun i => R hm hx*V hm hx i)) := by
  let ρ := R hm hx
  let a : Vec n := fun i => ρ * V hm hx i
  have hp : 0<ρ := R_pos hm hx
  have ha := candidate_feasible hm hx (V_cap_of_cut hm hx hcut)
  refine ⟨?_,?_⟩
  · intro i _
    by_cases h : i<n
    · simp only [pad,dite_eq_left h]
      exact zero_le_one.trans (ha.1 ⟨i,h⟩).1
    · simp only [pad,dite_eq_right h]
      exact hp.le
  · intro i j hij _
    by_cases hj : j<n
    · have hi := hij.trans_lt hj
      simp only [pad,dite_eq_left hi,dite_eq_left hj]
      exact mul_le_mul_of_nonneg_left (candidate_monotone hm hx
        (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)) hp.le
    · simp only [pad,dite_eq_right hj]
      by_cases hi : i<n
      · simp only [pad,dite_eq_left hi]
        exact (ha.1 ⟨i,hi⟩).2
      · simp only [pad,dite_eq_right hi,le_rfl]

theorem R_sufficiently_large {m n : ℕ} (hm : 2≤m) (ρ : ℝ) (hρ : 0≤ρ) :
    ∃ (y : ℝ) (h : eigVal hm (n+m-1)≤y),
      ρ≤R hm ((eigVal_lower_lt hm n).trans_le h) := by
  let y := max (eigVal hm (n+m-1)) (ρ*((m-1:ℕ):ℝ))
  have h := le_max_left (eigVal hm (n+m-1)) (ρ*((m-1:ℕ):ℝ))
  let hy := (eigVal_lower_lt hm n).trans_le h
  refine ⟨y,h,(le_div_iff₀ (head_V_pos hm hy)).mpr ?_⟩
  have hs : head m (V hm hy)≤((m-1:ℕ):ℝ) := by
    have hh : psum (pad 1 (V hm hy)) (m-1)≤psum (fun _ => 1) (m-1) := by
      apply psum_mono_fn
      intro i _
      unfold pad
      split
      · exact V_cap_of_cut hm hy h _
      · exact le_rfl
    simpa [head,psum] using hh
  exact (mul_le_mul_of_nonneg_left hs hρ).trans (le_max_right _ _)

theorem R_root_of_lower_threshold {m n : ℕ} (hm : 2≤m) {ρ : ℝ} (hr : T hm n≤ρ) :
    ∃ (x : ℝ) (hlo : eigVal hm (n+m-1)≤x),
      R hm ((eigVal_lower_lt hm n).trans_le hlo)=ρ := by
  have hρ : 0≤ρ := (R_pos hm (eigVal_lower_lt hm n)).le.trans hr
  obtain ⟨u, hlu, hru⟩ := R_sufficiently_large (n := n) hm ρ hρ
  let l := eigVal hm (n+m-1)
  have hc : ContinuousOn (Rbar m n) (Icc l u) :=
    fun x hx => (continuousAt_Rbar hm ((eigVal_lower_lt hm n).trans_le hx.1)).continuousWithinAt
  have hrl : Rbar m n l≤ρ := by rw [Rbar_eq_R hm (eigVal_lower_lt hm n)]; exact hr
  have hru' : ρ≤Rbar m n u := by rw [Rbar_eq_R hm ((eigVal_lower_lt hm n).trans_le hlu)]; exact hru
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hlu hc ⟨hrl,hru'⟩
  exact ⟨x,hx.1, (Rbar_eq_R hm ((eigVal_lower_lt hm n).trans_le hx.1)).symm.trans he⟩

/-- At a short nominal length an ordered polynomial root exists exactly
when its last partial depth can stay below the cap. -/
theorem R_parameter_congr {m n : ℕ} (hm : 2≤m) {x y : ℝ} (e : x=y)
    {hx : eigVal hm n<x} {hy : eigVal hm n<y} : R hm hx=R hm hy := by
  subst y
  rfl

theorem bose_short_iff_threshold {m n : ℕ} (hm : 2≤m) (hn : n<m-1)
    {ρ : ℝ} (hρ : 1≤ρ) :
    (∃ p : ℕ → ℝ, BoseTerminal m n ρ p ∧ OrderedInitial m p) ↔ T hm n≤ρ := by
  constructor
  · rintro ⟨p,hp,ho⟩
    cases n with
    | zero => rwa [T_zero]
    | succ n =>
        have hx := hp.pos_prefix_s_gt hm (Nat.succ_pos n) (zero_lt_one.trans_le hρ)
          (fun i hi => ho.1 i (hi.trans hn))
        have hu : p (n+1)=ρ := hp.2 (n+1) le_rfl (by omega)
        have hcap : V hm hx ⟨n+1-1,by omega⟩≤1 := by
          let i : Fin (n+1) := ⟨n+1-1,by omega⟩
          change V hm hx i≤1
          have hip : p i.val≤ρ := by
            rw [← hu]
            exact ho.2 i.val (n+1) i.isLt.le hn
          have he : p i.val=ρ*V hm hx i :=
            congrFun (hp.resolvent hm (zero_lt_one.trans_le hρ) hx) i
          rw [he] at hip
          have hc : V hm hx i*ρ≤1*ρ := by simpa only [one_mul,mul_one,mul_comm] using hip
          exact le_of_mul_le_mul_right hc (zero_lt_one.trans_le hρ)
        have hcut := cut_of_V_last hm (Nat.succ_pos n) hx hcap
        rw [← hp.reach hm (zero_lt_one.trans_le hρ) hx]
        rcases lt_or_eq_of_le hcut with h|h
        · exact (R_strictMono hm (eigVal_lower_lt hm (n+1)) hx h).le
        · exact le_of_eq (R_parameter_congr hm h)
  · intro hr
    obtain ⟨x,hx,hR⟩ := R_root_of_lower_threshold hm hr
    let hxl := (eigVal_lower_lt hm n).trans_le hx
    have hb := candidate_bose hm hxl
    have ho := candidate_ordered hm hxl hx
    rw [hR] at hb ho
    exact ⟨_,hb,ho⟩

#print axioms alpha_threshold
#print axioms threshold_reciprocal
#print axioms bose_short_iff_threshold

end
end BoundedRay
