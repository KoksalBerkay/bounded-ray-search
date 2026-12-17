import BoundedRay.Spectral
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Exact inverse strategy at a fixed half ratio -/

namespace BoundedRay
open Finset
noncomputable section

def tail {n : ℕ} (m : ℕ) (i : Fin n) : ℝ := ((i.val+m-n : ℕ) : ℝ)

def head {n : ℕ} (m : ℕ) (a : Vec n) : ℝ := psum (pad 1 a) (m-1)

theorem psum_pad {n : ℕ} (a : Vec n) (r : ℝ) (k : ℕ) :
    psum (pad r a) k = psum (ext0 a) (min n k) + ((k-n : ℕ) : ℝ)*r := by
  induction k with
  | zero => simp
  | succ k ih =>
      change psum (pad r a) (k+1) = psum (ext0 a) (min n (k+1)) + (((k+1)-n : ℕ) : ℝ)*r
      rw [psum_succ, ih]
      by_cases h : k<n
      · have hk : k≤n := h.le
        have hks : k+1≤n := by omega
        rw [min_eq_right hk, min_eq_right hks, Nat.sub_eq_zero_of_le hk,
          Nat.sub_eq_zero_of_le hks, psum_succ]
        simp only [pad, ext0, dite_eq_left h, Nat.cast_zero, zero_mul, add_zero]
      · have hkn : n≤k := by omega
        have hkns : n≤k+1 := by omega
        rw [min_eq_left hkn, min_eq_left hkns, show k+1-n=(k-n)+1 by omega, Nat.cast_add, Nat.cast_one]
        simp only [pad, dite_eq_right h]
        ring

theorem pad_scale {n : ℕ} (r : ℝ) (a : Vec n) (i : ℕ) :
    pad r (fun j => r*a j) i = r * pad 1 a i := by
  unfold pad
  split <;> simp_all

theorem padded_row {m n : ℕ} (a : Vec n) (r : ℝ) (i : Fin n) :
    psum (pad r a) (i.val+m) = row m a i + r*tail m i := by
  rw [psum_pad]
  simp only [row, tail, mul_comm]

theorem tail_nonneg {m n : ℕ} (i : Fin n) : 0 ≤ tail m i := by
  unfold tail
  positivity

theorem tail_last {m n : ℕ} (hn : 0<n) :
    tail m (⟨n-1, by omega⟩ : Fin n) = ((m-1 : ℕ) : ℝ) := by
  simp only [tail, show (n-1)+m-n=m-1 by omega]

theorem tail_has_pos {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    ∃ i : Fin n, 0 < tail m i := by
  refine ⟨⟨n-1,by omega⟩, ?_⟩
  rw [tail_last hn]
  exact_mod_cast (by omega : 0<m-1)

def residualLinear {n : ℕ} (m : ℕ) (x : ℝ) : Vec n →ₗ[ℝ] Vec n where
  toFun := residual m x
  map_add' a b := by
    funext i
    change x*(a i+b i)-row m (fun j => a j+b j) i =
      (x*a i-row m a i)+(x*b i-row m b i)
    rw [row_add]
    ring
  map_smul' s a := by
    funext i
    change residual m x (fun j => s * a j) i = s * residual m x a i
    exact residual_scale x s a i

theorem residual_exists {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) (c : Vec n) : ∃ a : Vec n, residual m x a=c := by
  cases n with
  | zero => exact ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
  | succ n =>
      have hinj : Function.Injective (residualLinear m x : Vec (n+1) →ₗ[ℝ] Vec (n+1)) :=
        residual_injective hm (by omega) hx
      exact LinearMap.injective_iff_surjective.mp hinj c

/-- The nonnegative unit-cap resolvent vector. -/
noncomputable def V {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) : Vec n :=
  Classical.choose (residual_exists hm hx (tail m))

theorem V_residual {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) (i : Fin n) : residual m x (V hm hx) i=tail m i :=
  congrFun (Classical.choose_spec (residual_exists hm hx (tail m))) i

theorem V_positive {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) (i : Fin n) : 0 < V hm hx i := by
  have hn : 0<n := by have := i.isLt; omega
  apply residual_positive hm hn hx (z := V hm hx)
  · intro j
    rw [V_residual]
    exact tail_nonneg j
  · obtain ⟨j,hj⟩ := tail_has_pos hm hn
    exact ⟨j, by rwa [V_residual]⟩

theorem V_padded_eq {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) (i : Fin n) :
    psum (pad 1 (V hm hx)) (i.val+m) = x*V hm hx i := by
  have he := V_residual hm hx i
  rw [padded_row, one_mul]
  unfold residual at he
  linarith

theorem V_unique {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) {a : Vec n}
    (ha : ∀ i, psum (pad 1 a) (i.val+m) = x*a i) :
    a = V hm hx := by
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n =>
      apply residual_injective hm (Nat.succ_pos n) hx
      funext i
      change residual m x a i = residual m x (V hm hx) i
      rw [V_residual]
      have h := ha i
      rw [padded_row, one_mul] at h
      unfold residual
      linarith

theorem V_strictAnti {m n : ℕ} (hm : 2≤m) {x y : ℝ}
    (hx : eigVal hm n < x) (hy : eigVal hm n < y)
    (hxy : x<y) (i : Fin n) : V hm hy i<V hm hx i := by
  have hn : 0<n := by have := i.isLt; omega
  let z : Vec n := fun i => V hm hx i-V hm hy i
  have hr : ∀ j, residual m x z j = (y-x)*V hm hy j := by
    intro j
    unfold z
    rw [residual_sub, V_residual, residual_parameter x y, V_residual]
    ring
  have hp := residual_positive hm hn hx (z := z)
    (fun j => by rw [hr]; exact mul_nonneg (sub_nonneg.mpr hxy.le) (V_positive hm hy j).le)
    ⟨i, by rw [hr]; exact mul_pos (sub_pos.mpr hxy) (V_positive hm hy i)⟩
  exact sub_pos.mp (hp i)

theorem pad_V_pos {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) (j : ℕ) : 0 < pad 1 (V hm hx) j := by
  unfold pad
  split
  · exact V_positive hm hx _
  · exact zero_lt_one

theorem head_V_pos {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hx : eigVal hm n < x) : 0 < head m (V hm hx) :=
  (pad_V_pos hm hx 0).trans_le
    (value_le_psum (by omega : 0<m-1) (fun j _ => (pad_V_pos hm hx j).le))

noncomputable def R {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) : ℝ :=
  x / head m (V hm hx)

theorem R_pos {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x) :
    0 < R hm hx := by
  have h0 : 0 ≤ eigVal hm n := by
    cases n with
    | zero => simp
    | succ k => exact (eigVal_pos hm (Nat.succ_pos k)).le
  exact div_pos (h0.trans_lt hx) (head_V_pos hm hx)

theorem R_strictMono {m n : ℕ} (hm : 2≤m) {x y : ℝ}
    (hx : eigVal hm n < x) (hy : eigVal hm n < y) (hxy : x<y) :
    R hm hx < R hm hy := by
  have hden : head m (V hm hy) ≤ head m (V hm hx) := by
    apply psum_mono_fn
    intro j _
    unfold pad
    split
    · exact (V_strictAnti hm hx hy hxy _).le
    · exact le_rfl
  have hy0 : 0 ≤ y := by
    have h0 : 0 ≤ eigVal hm n := by
      cases n with
      | zero => simp
      | succ k => exact (eigVal_pos hm (Nat.succ_pos k)).le
    exact h0.trans hy.le
  exact (div_lt_div_of_pos_right hxy (head_V_pos hm hx)).trans_le
    (div_le_div_of_nonneg_left hy0 (head_V_pos hm hy) hden)

/-- Feasibility inequalities for a canonical capped schedule, inclusive at
shared thresholds. The separate reduction from arbitrary trajectories explains
why these inequalities describe the original star-search problem. -/
def Feasible {n : ℕ} (m : ℕ) (ρ x : ℝ) (a : Vec n) : Prop :=
  (∀ i, 1 ≤ a i ∧ a i ≤ ρ) ∧ psum (pad ρ a) (m-1) ≤ x ∧
  ∀ i, psum (pad ρ a) (i.val+m) ≤ x*a i

theorem feasible_eigVal_lt {m n : ℕ} (hm : 2≤m) {ρ x : ℝ} (hρ : 0<ρ)
    {a : Vec n} (ha : Feasible m ρ x a) : eigVal hm n < x := by
  cases n with
  | zero =>
      have hb : ∀ j, 0 < pad ρ a j := by intro j; simpa [pad] using hρ
      have hh := value_le_psum (f := pad ρ a) (by omega : 0<m-1) (fun i _ => (hb i).le)
      exact (hb 0).trans_le (hh.trans ha.2.1)
  | succ n =>
      have hn : 0<n+1 := Nat.succ_pos n
      by_contra! h
      have reslo : ∀ i, ρ*tail m i ≤ residual m x a i := by
        intro i
        have hh := ha.2.2 i
        rw [padded_row] at hh
        unfold residual
        linarith
      have ha0 : ∀ i, 0 ≤ a i := fun i => zero_le_one.trans (ha.1 i).1
      have hres : ∀ i, 0 ≤ residual m x a i :=
        fun i => (mul_nonneg hρ.le (tail_nonneg i)).trans (reslo i)
      obtain ⟨j,hj⟩ := tail_has_pos hm hn
      have hh := (mul_pos hρ hj).trans_le (reslo j)
      linarith [residual_obstruction hm hn h ha0 hres j]

theorem feasible_ge_candidate {m n : ℕ} (hm : 2≤m) {ρ x : ℝ}
    (hx : eigVal hm n < x) {a : Vec n} (ha : Feasible m ρ x a) :
    ∀ i, ρ*V hm hx i ≤ a i := by
  intro i
  have hn : 0<n := by have := i.isLt; omega
  have h : ∀ j, 0 ≤ residual m x (fun k => a k-ρ*V hm hx k) j := by
    intro j
    rw [residual_sub, residual_scale, V_residual]
    have hh := ha.2.2 j
    rw [padded_row] at hh
    unfold residual
    linarith
  exact sub_nonneg.mp (residual_comparison hm hn hx h i)

theorem feasible_le_R {m n : ℕ} (hm : 2≤m) {ρ x : ℝ}
    (hx : eigVal hm n < x) {a : Vec n} (ha : Feasible m ρ x a) :
    ρ ≤ R hm hx := by
  apply (le_div_iff₀ (head_V_pos hm hx)).mpr
  rw [head, ← psum_mul_left]
  apply le_trans _ ha.2.1
  apply psum_mono_fn
  intro j _
  by_cases hj : j<n
  · simpa only [pad, dite_eq_left hj] using feasible_ge_candidate hm hx ha ⟨j,hj⟩
  · simp only [pad, dite_eq_right hj, mul_one, le_rfl]

theorem candidate_eq {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n<x) :
    let ρ := R hm hx
    let a : Vec n := fun j => ρ*V hm hx j
    psum (pad ρ a) (m-1)=x ∧ ∀ i, psum (pad ρ a) (i.val+m)=x*a i := by
  dsimp only
  have ep : pad (R hm hx) (fun j => R hm hx*V hm hx j) =
      (fun i => R hm hx*pad 1 (V hm hx) i) := funext (pad_scale _ _)
  rw [ep]
  simp only [psum_mul_left]
  refine ⟨?_, ?_⟩
  · change R hm hx*head m (V hm hx)=x
    unfold R
    exact div_mul_cancel₀ _ (head_V_pos hm hx).ne'
  · intro i
    rw [V_padded_eq]
    ring

theorem candidate_strict_succ {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n<x)
    (i : ℕ) (hi : i+1<n) : V hm hx ⟨i,by omega⟩ < V hm hx ⟨i+1,hi⟩ := by
  have h1 := V_padded_eq hm hx ⟨i,by omega⟩
  have h2 := V_padded_eq hm hx ⟨i+1,hi⟩
  change psum (pad 1 (V hm hx)) (i+m)=x*V hm hx ⟨i,by omega⟩ at h1
  change psum (pad 1 (V hm hx)) (i+1+m)=x*V hm hx ⟨i+1,hi⟩ at h2
  rw [show i+1+m=(i+m)+1 by omega, psum_succ, h1] at h2
  have hx0 := (eigVal_pos hm (by omega : 0<n)).trans hx
  have hz := pad_V_pos hm hx (i+m)
  by_contra! hn
  have hb := mul_le_mul_of_nonneg_left hn hx0.le
  linarith

theorem candidate_monotone {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n<x) :
    Monotone (V hm hx) := by
  intro i j hij
  have aux : ∀ k (hk : k<n), i.val≤k → V hm hx i≤V hm hx ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
        intro h hi
        have he : i=⟨0,h⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
        rw [he]
    | succ k ih =>
        intro h hi
        rcases lt_or_eq_of_le hi with hlt | he
        · exact (ih (by omega) (by omega)).trans (candidate_strict_succ hm hx k h).le
        · have e : i=⟨k+1,h⟩ := Fin.ext he
          rw [e]
  exact aux j.val j.isLt hij

theorem candidate_first_gt_one {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n<x)
    (hn : 0<n) : 1 < R hm hx*V hm hx ⟨0,hn⟩ := by
  let ρ := R hm hx
  let a : Vec n := fun i => ρ*V hm hx i
  have hc : psum (pad ρ a) (m-1)=x ∧
    ∀ i : Fin n, psum (pad ρ a) (i.val+m)=x*a i := candidate_eq hm hx
  have hh : psum (pad ρ a) m=x*a ⟨0,hn⟩ := by simpa using hc.2 ⟨0,hn⟩
  rw [show m=(m-1)+1 by omega, psum_succ, hc.1] at hh
  have hpos : 0 < pad ρ a (m-1) := by
    change 0 < pad (R hm hx) (fun i => R hm hx*V hm hx i) (m-1)
    rw [pad_scale]
    exact mul_pos (R_pos hm hx) (pad_V_pos hm hx _)
  have hx0 := (eigVal_pos hm hn).trans hx
  change 1 < a ⟨0,hn⟩
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_left h hx0.le
  linarith

theorem candidate_feasible {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n < x)
    (hcap : ∀ i, V hm hx i≤1) :
    Feasible m (R hm hx) x (fun i => R hm hx*V hm hx i) := by
  have hc := candidate_eq hm hx
  refine ⟨?_, hc.1.le, fun i => (hc.2 i).le⟩
  intro i
  have hn : 0<n := by have := i.isLt; omega
  have hlo := mul_le_mul_of_nonneg_left
    (candidate_monotone hm hx (show (⟨0,hn⟩ : Fin n) ≤ i by
      change (0:ℕ) ≤ i.val
      exact Nat.zero_le _)) (R_pos hm hx).le
  have hhi := mul_le_mul_of_nonneg_left (hcap i) (R_pos hm hx).le
  rw [mul_one] at hhi
  exact ⟨(candidate_first_gt_one hm hx hn).le.trans hlo, hhi⟩

#print axioms feasible_le_R
#print axioms candidate_feasible

end
end BoundedRay
