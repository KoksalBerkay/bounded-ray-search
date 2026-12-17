import BoundedRay.Recurrence

/-! # The finite row system and its positive eigenvector -/

namespace BoundedRay
open Finset
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

def ext0 {n : ℕ} (a : Vec n) (i : ℕ) : ℝ :=
  if hi : i < n then a ⟨i,hi⟩ else 0

def pad {n : ℕ} (ρ : ℝ) (a : Vec n) (i : ℕ) : ℝ :=
  if hi : i < n then a ⟨i,hi⟩ else ρ

@[simp] theorem ext0_fin {n : ℕ} (a : Vec n) (i : Fin n) : ext0 a i = a i := by
  simp [ext0, i.isLt]

@[simp] theorem pad_fin {n : ℕ} (a : Vec n) (ρ : ℝ) (i : Fin n) : pad ρ a i = a i := by
  simp [pad, i.isLt]

theorem ext0_nonneg {n : ℕ} {a : Vec n} (h : ∀ i, 0 ≤ a i) :
    ∀ j, 0 ≤ ext0 a j := by
  intro j
  unfold ext0
  split
  · exact h _
  · exact le_rfl

/-- Row \(i\) of the nonnegative \(n\)-by-\(n\) 0–1 matrix. -/
def row {n : ℕ} (m : ℕ) (a : Vec n) (i : Fin n) : ℝ :=
  psum (ext0 a) (min n (i.val+m))

/-- The diagonal-minus-row operator \(xI-A_n\). -/
def residual {n : ℕ} (m : ℕ) (x : ℝ) (a : Vec n) (i : Fin n) : ℝ :=
  x * a i - row m a i

theorem row_mono {m n : ℕ} {a b : Vec n} (hab : ∀ i, a i ≤ b i) (i : Fin n) :
    row m a i ≤ row m b i := by
  apply psum_mono_fn
  intro j hj
  have hn : j < n := hj.trans_le (min_le_left _ _)
  simpa only [ext0, dite_eq_left hn] using hab ⟨j,hn⟩

theorem row_scale {m n : ℕ} (s : ℝ) (a : Vec n) (i : Fin n) :
    row m (fun j => s*a j) i = s * row m a i := by
  unfold row
  rw [← psum_mul_left]
  apply psum_congr
  intro j hj
  have hn : j < n := hj.trans_le (min_le_left _ _)
  simp only [ext0, dite_eq_left hn]

theorem row_sub {m n : ℕ} (a b : Vec n) (i : Fin n) :
    row m (fun j => a j-b j) i = row m a i-row m b i := by
  unfold row
  rw [← psum_sub]
  apply psum_congr
  intro j hj
  have hn : j < n := hj.trans_le (min_le_left _ _)
  simp only [ext0, dite_eq_left hn]

theorem row_add {m n : ℕ} (a b : Vec n) (i : Fin n) :
    row m (fun j => a j+b j) i = row m a i+row m b i := by
  unfold row psum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hn : j < n := (mem_range.mp hj).trans_le (min_le_left _ _)
  simp only [ext0, dite_eq_left hn]

theorem residual_sub {m n : ℕ} (x : ℝ) (a b : Vec n) (i : Fin n) :
    residual m x (fun j => a j-b j) i =
      residual m x a i-residual m x b i := by
  simp only [residual, row_sub, mul_sub]
  ring

theorem residual_scale {m n : ℕ} (x s : ℝ) (a : Vec n) (i : Fin n) :
    residual m x (fun j => s*a j) i = s * residual m x a i := by
  simp only [residual, row_scale]
  ring

@[simp] theorem residual_zero {m n : ℕ} (x : ℝ) (i : Fin n) :
    residual m x (fun _ => 0) i = 0 := by
  rw [show (fun _ : Fin n => (0:ℝ)) = fun _ => 0*(0:ℝ) by simp, residual_scale, zero_mul]

theorem residual_parameter {m n : ℕ} (x y : ℝ) (a : Vec n) (i : Fin n) :
    residual m x a i = residual m y a i+(x-y)*a i := by
  unfold residual
  ring

theorem psum_reflected {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    psum (fun i => f (n-1-i)) k = psum f n - psum f (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [psum_succ, ih (by omega), show n-1-k=n-(k+1) by omega]
      have h : n-k = (n-(k+1))+1 := by omega
      conv_lhs => rw [h, psum_succ]
      ring

noncomputable def eigVal {m : ℕ} (hm : 2 ≤ m) : ℕ → ℝ
  | 0 => 0
  | k+1 => (threshold hm k)⁻¹

noncomputable def eigVec {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : Vec n :=
  fun i => U m (threshold hm (n-1)) (n-1-i.val)

@[simp] theorem eigVal_zero {m : ℕ} (hm : 2 ≤ m) : eigVal hm 0 = 0 := rfl

theorem eigVal_of_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    eigVal hm n = (threshold hm (n-1))⁻¹ := by cases n <;> simp_all [eigVal]

theorem eigVal_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) : 0 < eigVal hm n := by
  rw [eigVal_of_pos hm hn]
  exact inv_pos.mpr (threshold_firstZero hm _).pos

theorem eigVal_strictMono {m : ℕ} (hm : 2 ≤ m) : StrictMono (eigVal hm) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact eigVal_pos hm (by omega)
  | succ n =>
      change (threshold hm n)⁻¹ < (threshold hm (n+1))⁻¹
      simpa only [one_div] using one_div_lt_one_div_of_lt
        (threshold_firstZero hm (n+1)).pos (threshold_succ_lt hm n)

theorem eigVec_pos {m n : ℕ} (hm : 2 ≤ m) (i : Fin n) :
    0 < eigVec hm n i := by
  exact (threshold_firstZero hm (n-1)).earlier _ (by have := i.isLt; omega)

theorem row_eigVec {m n : ℕ} (hm : 2 ≤ m) (i : Fin n) :
    row m (eigVec hm n) i = eigVal hm n * eigVec hm n i := by
  have hi := i.isLt
  have hn : 0 < n := by omega
  let t := threshold hm (n-1)
  let k := min n (i.val+m)
  let l := n-1-i.val
  have ht : 0 < t := (threshold_firstZero hm _).pos
  have hzero : U m t (n+m-1)=0 := by
    rw [show n+m-1=m+(n-1) by omega]
    exact (threshold_firstZero hm _).zero
  have hrow : row m (eigVec hm n) i = psum (U m t) n - psum (U m t) (n-k) := by
    unfold row
    change psum (ext0 (eigVec hm n)) k = _
    rw [← psum_reflected (min_le_left n (i.val+m)) (U m t)]
    apply psum_congr
    intro j hj
    have hjn : j < n := hj.trans_le (min_le_left _ _)
    simp only [ext0, dite_eq_left hjn, eigVec, t]
  have hterm : U m t l=1-t*psum (U m t) (n-k) := by
    by_cases h : l < m-1
    · have hnk : n-k=0 := by dsimp [l,k] at *; omega
      rw [U_initial (by omega : l<m), hnk, psum_zero, mul_zero, sub_zero]
    · have he : l=(n-k)+m-1 := by dsimp [l,k] at *; omega
      rw [he, U_telescope (by omega : 0<m)]
  have htel := U_telescope (by omega : 0<m) t n
  rw [hzero] at htel
  rw [hrow, eigVal_of_pos hm hn]
  change psum (U m t) n - psum (U m t) (n-k) = t⁻¹ * U m t l
  rw [inv_mul_eq_div]
  apply (eq_div_iff ht.ne').2
  nlinarith
  
theorem eigVec_last {m n : ℕ} (hm : 2 ≤ m) (i : Fin n) (hi : n-1-i.val < m) :
    eigVec hm n i = 1 := U_initial hi _

/-- If all coordinates of a nonnegative vector satisfy the homogeneous row
inequalities, a zero coordinate forces the vector to vanish. -/
theorem residual_zero_propagates {m n : ℕ} (hm : 2 ≤ m) (x : ℝ)
    {z : Vec n} (hz : ∀ i, 0 ≤ z i)
    (hr : ∀ i, 0 ≤ residual m x z i)
    {i : Fin n} (hi : z i=0) : ∀ j, z j=0 := by
  have hstep : ∀ a b : Fin n, z a=0 → b.val<a.val+m → z b=0 := by
    intro a b ha hb
    have hupper : row m z a ≤ 0 := by
      have hh := hr a
      rw [residual, ha, mul_zero, zero_sub] at hh
      linarith
    have hlow : z b ≤ row m z a := by
      have hh := value_le_psum (f := ext0 z)
        (lt_min b.isLt hb) (fun j _ => ext0_nonneg hz j)
      simpa only [ext0_fin, row] using hh
    exact le_antisymm (hlow.trans hupper) (hz b)
  have hn : 0 < n := by have := i.isLt; omega
  have go : ∀ (k : ℕ) (hk : k<n), z ⟨k,hk⟩=0 := by
    intro k
    induction k with
    | zero =>
        intro h
        exact hstep i ⟨0,h⟩ hi (by simp; omega)
    | succ k ih =>
        intro h
        have hprev : k<n := by omega
        exact hstep ⟨k,hprev⟩ ⟨k+1,h⟩ (ih hprev) (by simp; omega)
  exact fun j => go j.val j.isLt

theorem exists_min_ratio {n : ℕ} (hn : 0<n) (w z : Vec n) :
    ∃ i : Fin n, ∀ j : Fin n, z i/w i≤z j/w j := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun j => z j/w j) ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  exact ⟨i,fun j => hi j (Finset.mem_univ j)⟩

theorem residual_eigVec {m n : ℕ} (hm : 2 ≤ m) (x : ℝ) (i : Fin n) :
    residual m x (eigVec hm n) i = (x-eigVal hm n)*eigVec hm n i := by
  rw [residual, row_eigVec]
  ring

theorem residual_comparison {m n : ℕ} (hm : 2 ≤ m) (hn : 0<n)
    {x : ℝ} (hx : eigVal hm n<x) {z : Vec n}
    (hr : ∀ i, 0 ≤ residual m x z i) : ∀ i, 0 ≤ z i := by
  let w := eigVec hm n
  obtain ⟨i,hi⟩ := exists_min_ratio hn w z
  let s := z i/w i
  have hw : ∀ i, 0 < w i := eigVec_pos hm
  have hlo : ∀ j, s*w j≤z j := fun j => (le_div_iff₀ (hw j)).mp (hi j)
  have he : s*w i=z i := (div_mul_cancel₀ _ (hw i).ne')
  have hrw := row_mono (m := m) hlo i
  rw [row_scale] at hrw
  have hmrow := row_eigVec hm i
  change row m w i = eigVal hm n * w i at hmrow
  rw [hmrow, ← mul_left_comm, he] at hrw
  have hb : 0 ≤ (x-eigVal hm n)*z i := by
    have hh := hr i
    unfold residual at hh
    nlinarith
  have hzi := nonneg_of_mul_nonneg_right hb (sub_pos.mpr hx)
  have hs : 0 ≤ s := div_nonneg hzi (hw i).le
  exact fun j => (mul_nonneg hs (hw j).le).trans (hlo j)

theorem residual_positive {m n : ℕ} (hm : 2 ≤ m) (hn : 0<n)
    {x : ℝ} (hx : eigVal hm n<x) {z : Vec n}
    (hr : ∀ i, 0 ≤ residual m x z i)
    (hnz : ∃ i, 0 < residual m x z i) : ∀ i, 0 < z i := by
  have h0 := residual_comparison hm hn hx hr
  intro i
  by_contra! h
  have hi := le_antisymm h (h0 i)
  have he := residual_zero_propagates hm x h0 hr hi
  obtain ⟨j,hj⟩ := hnz
  have hzz : z = fun _ => 0 := funext he
  rw [hzz, residual_zero] at hj
  exact (lt_irrefl 0) hj

theorem residual_obstruction {m n : ℕ} (hm : 2 ≤ m) (hn : 0<n)
    {x : ℝ} (hx : x≤eigVal hm n) {z : Vec n}
    (hz : ∀ i, 0 ≤ z i) (hr : ∀ i, 0 ≤ residual m x z i) :
    ∀ i, residual m x z i=0 := by
  let w := eigVec hm n
  obtain ⟨i,hi⟩ := exists_min_ratio hn w z
  let s := z i/w i
  let a := fun j => z j-s*w j
  have hw : ∀ j, 0 < w j := eigVec_pos hm
  have hs : 0 ≤ s := div_nonneg (hz i) (hw i).le
  have ha0 : a i=0 := by dsimp [a,s]; rw [div_mul_cancel₀ _ (hw i).ne', sub_self]
  have ha : ∀ j, 0 ≤ a j :=
    fun j => sub_nonneg.mpr ((le_div_iff₀ (hw j)).mp (hi j))
  have hs' : ∀ j, residual m x (fun k => s*w k) j ≤ 0 := by
    intro j
    rw [residual_scale]
    change s * residual m x (eigVec hm n) j≤0
    rw [residual_eigVec]
    exact mul_nonpos_of_nonneg_of_nonpos hs
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (hw j).le)
  have hra : ∀ j, 0 ≤ residual m x a j := by
    intro j
    rw [show a = (fun j => z j-s*w j) by rfl, residual_sub]
    linarith [hr j, hs' j]
  have haz : ∀ j, a j=0 := residual_zero_propagates hm x ha hra ha0
  have he : z = fun j => s*w j := funext (fun j => sub_eq_zero.mp (haz j))
  intro j
  exact le_antisymm (by rw [he]; exact hs' j) (hr j)

theorem residual_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 0<n)
    {x : ℝ} (hx : eigVal hm n<x) :
    Function.Injective (fun z : Vec n => residual m x z) := by
  intro a b hab
  have eqi : ∀ i : Fin n, residual m x a i = residual m x b i := congrFun hab
  have h1 : ∀ i, 0 ≤ residual m x (fun j => a j-b j) i := by
    intro i
    rw [residual_sub, eqi i, sub_self]
  have h2 : ∀ i, 0 ≤ residual m x (fun j => b j-a j) i := by
    intro i
    rw [residual_sub, eqi i, sub_self]
  exact funext (fun i => le_antisymm (sub_nonneg.mp (residual_comparison hm hn hx h2 i))
    (sub_nonneg.mp (residual_comparison hm hn hx h1 i)))

#print axioms row_eigVec
#print axioms residual_injective
#print axioms residual_obstruction

end
end BoundedRay
