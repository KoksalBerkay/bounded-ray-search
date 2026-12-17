import BoundedRay.Crossover
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-! # Existence of every optimal radius and the exact schedule theorem -/

namespace BoundedRay
open Finset Set Matrix
noncomputable section

def sysMatrix (m n : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (residualLinear m x)

theorem sysMatrix_mulVec {m n : ℕ} (x : ℝ) (a : Vec n) :
    (sysMatrix m n x).mulVec a = residual m x a := by
  change (Matrix.toLin' (sysMatrix m n x)) a = _
  rw [sysMatrix, Matrix.toLin'_toMatrix']
  rfl

theorem sysMatrix_injective {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) : Function.Injective (sysMatrix m n x).mulVec := by
  intro a b hab
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n =>
      apply residual_injective hm (Nat.succ_pos n) hx
      simpa only [sysMatrix_mulVec] using hab

theorem sysMatrix_det_ne_zero {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) : (sysMatrix m n x).det≠0 :=
  ((sysMatrix m n x).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp (sysMatrix_injective hm hx))).ne_zero

theorem continuous_sysMatrix (m n : ℕ) : Continuous (sysMatrix m n) := by
  apply continuous_matrix
  intro i j
  simp only [sysMatrix, LinearMap.toMatrix'_apply]
  change Continuous (fun x : ℝ =>
    x * (Pi.single j (1 : ℝ) : Vec n) i - row m (Pi.single j (1 : ℝ) : Vec n) i)
  fun_prop

def Vbar (m n : ℕ) (x : ℝ) : Vec n :=
  fun i => (sysMatrix m n x).cramer (tail m) i / (sysMatrix m n x).det

theorem Vbar_eq_V {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) :
    Vbar m n x=V hm hx := by
  let A := sysMatrix m n x
  have hv : A.mulVec (V hm hx)=tail m := by
    funext i
    change (sysMatrix m n x).mulVec (V hm hx) i=_
    rw [sysMatrix_mulVec,V_residual]
  have hl : A.mulVec (A.cramer (tail m))=A.mulVec (A.det • V hm hx) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hv]
  have he := sysMatrix_injective hm hx hl
  funext i
  change A.cramer (tail m) i / A.det = V hm hx i
  apply (div_eq_iff (sysMatrix_det_ne_zero hm hx)).mpr
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun he i

def Rbar (m n : ℕ) (x : ℝ) : ℝ := x/head m (Vbar m n x)

theorem Rbar_eq_R {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) :
    Rbar m n x = R hm hx := by rw [Rbar, Vbar_eq_V hm hx]; rfl

theorem continuousAt_Vbar {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x)
    (i : Fin n) : ContinuousAt (fun y => Vbar m n y i) x := by
  let hc := (continuous_sysMatrix m n).matrix_cramer
    (continuous_const : Continuous (fun _ : ℝ => (tail m : Vec n)))
  have hci : Continuous (fun y => (sysMatrix m n y).cramer (tail m) i) :=
    (continuous_apply i).comp hc
  exact hci.continuousAt.div (continuous_sysMatrix m n).matrix_det.continuousAt
    (sysMatrix_det_ne_zero hm hx)

theorem continuousAt_Rbar {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) :
    ContinuousAt (Rbar m n) x := by
  have hp : ∀ i, ContinuousAt (fun y => pad 1 (Vbar m n y) i) x := by
    intro i
    by_cases h : i<n
    · simp only [pad, dite_eq_left h]
      exact continuousAt_Vbar hm hx _
    · simp only [pad, dite_eq_right h]
      exact continuousAt_const
  have hs : ∀ k, ContinuousAt (fun y => psum (pad 1 (Vbar m n y)) k) x := by
    intro k
    induction k with
    | zero => simpa only [psum_zero] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) x)
    | succ k ih => simpa only [psum_succ] using! ih.add (hp k)
  have hd : ContinuousAt (fun y => head m (Vbar m n y)) x := hs _
  have h0 : head m (Vbar m n x)≠0 := by
    rw [Vbar_eq_V hm hx]
    exact (head_V_pos hm hx).ne'
  exact continuousAt_id.div hd h0

theorem R_root_of_thresholds {m n : ℕ} (hm : 2≤m) {ρ : ℝ}
    (hrl : T hm n≤ρ) (hrh : ρ<T hm (n+1)) :
    ∃ (x : ℝ) (hlo : eigVal hm (n+m-1)≤x) (_ : x<eigVal hm (n+m)),
      R hm ((eigVal_lower_lt hm n).trans_le hlo)=ρ := by
  let l := eigVal hm (n+m-1)
  let u := eigVal hm (n+m)
  have hl : eigVal hm n<l := eigVal_lower_lt hm n
  have hu : eigVal hm n<u := eigVal_upper_lt hm n
  have hlu : l≤u := (eigVal_strictMono hm).monotone (by omega)
  have hc : ContinuousOn (Rbar m n) (Icc l u) :=
    fun x hx => (continuousAt_Rbar hm (hl.trans_le hx.1)).continuousWithinAt
  have hrl' : Rbar m n l≤ρ := by rw [Rbar_eq_R hm hl]; exact hrl
  have hrh' : ρ<Rbar m n u := by rw [Rbar_eq_R hm hu,← T_next]; exact hrh
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hlu hc ⟨hrl',hrh'.le⟩
  have hxu : x<u := by
    by_contra! h
    have e : x=u := le_antisymm hx.2 h
    rw [e] at he
    linarith
  refine ⟨x,hx.1,hxu,?_⟩
  rwa [Rbar_eq_R hm (hl.trans_le hx.1)] at he

theorem eigVal_lt_two_pow {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    eigVal hm n<(2:ℝ)^m := by
  let z : Vec n := fun i => (2:ℝ)^i.val
  have hz : ∀ i, 0 ≤ z i := fun i => pow_nonneg (by norm_num) _
  have ps : ∀ k : ℕ, psum (fun j => (2:ℝ)^j) k = (2:ℝ)^k-1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [psum_succ, ih, pow_succ]; ring
  have hres : ∀ i, 0 < residual m ((2:ℝ)^m) z i := by
    intro i
    let k := min n (i.val+m)
    change 0 < (2:ℝ)^m * (2:ℝ)^i.val - psum (ext0 z) k
    rw [psum_congr (g := fun j => (2:ℝ)^j) (fun j hj => by
      have hh : j<n := hj.trans_le (min_le_left _ _)
      simp only [ext0,dite_eq_left hh,z]), ps, ← pow_add, add_comm m i.val]
    have hb : (2:ℝ)^k≤(2:ℝ)^(i.val+m) :=
      pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
    linarith
  by_contra! h
  have hi := hres ⟨0,hn⟩
  linarith [residual_obstruction hm hn h hz (fun i => (hres i).le) ⟨0,hn⟩]

theorem T_mul_eigVal_ge {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    (n:ℝ)≤ T hm n*eigVal hm (n+m-1) := by
  let x := eigVal hm (n+m-1)
  let hx : eigVal hm n<x := eigVal_lower_lt hm n
  let ρ := T hm n
  let a : Vec n := fun i => ρ*V hm hx i
  let i : Fin n := ⟨n-1,by omega⟩
  have hρ : 0<ρ := R_pos hm hx
  have ha : Feasible m ρ x a := candidate_feasible hm hx (V_cap_of_cut hm hx le_rfl)
  have he : psum (pad ρ a) (i.val+m)=x*a i := (candidate_eq hm hx).2 i
  have hlast : a i=ρ := by
    change ρ*V hm hx ⟨n-1,by omega⟩=ρ
    rw [V_last_lower hm hn,mul_one]
  rw [hlast,padded_row,tail_last hn] at he
  have hrow : row m a i = psum (ext0 a) n := by
    change psum (ext0 a) (min n (n-1+m))=_
    rw [min_eq_left (by omega)]
  rw [hrow] at he
  have hb : (n:ℝ)≤psum (ext0 a) n := by
    have ht : psum (fun _ => (1:ℝ)) n≤psum (ext0 a) n := by
      apply psum_mono_fn
      intro j hj
      simpa only [ext0,dite_eq_left hj] using (ha.1 ⟨j,hj⟩).1
    simpa [psum] using ht
  change (n:ℝ)≤ρ*x
  nlinarith [mul_nonneg hρ.le (by positivity : 0≤((m-1:ℕ):ℝ))]

theorem T_unbounded {m : ℕ} (hm : 2≤m) (ρ : ℝ) : ∃ n, ρ<T hm n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ρ*(2:ℝ)^m)
  have hp : 0 < n := by
    have ha : (0:ℝ)≤max 0 ρ*(2:ℝ)^m := by positivity
    exact_mod_cast ha.trans_lt hn
  refine ⟨n,?_⟩
  by_contra! h
  have hT : 0<T hm n := R_pos hm (eigVal_lower_lt hm n)
  have eigb : eigVal hm (n+m-1)<(2:ℝ)^m := eigVal_lt_two_pow hm (by omega)
  have hbound := (T_mul_eigVal_ge hm hp).trans_lt (mul_lt_mul_of_pos_left eigb hT)
  have hprod := mul_le_mul_of_nonneg_right (h.trans (le_max_right 0 ρ))
    (by positivity : 0≤(2:ℝ)^m)
  linarith

theorem exists_index {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1≤ρ) :
    ∃ n, T hm n≤ρ ∧ ρ<T hm (n+1) := by
  let s := Nat.find (T_unbounded hm ρ)
  have hs : ρ<T hm s := Nat.find_spec (T_unbounded hm ρ)
  have hs0 : 0<s := by
    by_contra! h
    have e : s=0 := by omega
    rw [e,T_zero] at hs
    linarith
  refine ⟨s-1, ?_, ?_⟩
  · have hb := Nat.find_min (T_unbounded hm ρ) (show s-1<s by omega)
    exact le_of_not_gt hb
  · rwa [show s-1+1=s by omega]

theorem index_unique {m : ℕ} (hm : 2≤m) {ρ : ℝ} {a b : ℕ}
    (ha : T hm a≤ρ ∧ ρ<T hm (a+1))
    (hb : T hm b≤ρ ∧ ρ<T hm (b+1)) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have h' := (T_strictMono hm).monotone (by omega : a+1≤b)
    linarith [ha.2,hb.1]
  · exact h
  · have h' := (T_strictMono hm).monotone (by omega : b+1≤a)
    linarith [hb.2,ha.1]

/-- Every capped input has a global optimal solution of the canonical
inequality model, with the exact half-open threshold and resolvent formula. -/
theorem optimal_capped_schedule {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1≤ρ) :
    ∃ (n : ℕ) (x : ℝ) (hlo : eigVal hm (n+m-1)≤x),
      x<eigVal hm (n+m) ∧ T hm n≤ρ ∧ ρ<T hm (n+1) ∧
      R hm ((eigVal_lower_lt hm n).trans_le hlo)=ρ ∧
      Feasible m ρ x (fun i => ρ*V hm ((eigVal_lower_lt hm n).trans_le hlo) i) ∧
      ∀ (k : ℕ) (y : ℝ) (b : Vec k), Feasible m ρ y b → x≤y := by
  obtain ⟨n,hl,hh⟩ := exists_index hm hρ
  obtain ⟨x,hlo,hhi,hR⟩ := R_root_of_thresholds hm hl hh
  refine ⟨n,x,hlo,hhi,hl,hh,hR,?_⟩
  rw [← hR]
  refine ⟨candidate_feasible hm _ (V_cap_of_cut hm _ hlo), ?_⟩
  exact (R_global_optimal hm hlo hhi).2

#print axioms continuousAt_Rbar
#print axioms T_unbounded
#print axioms optimal_capped_schedule

end
end BoundedRay
