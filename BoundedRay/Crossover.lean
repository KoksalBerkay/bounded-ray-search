import BoundedRay.Reach
import Mathlib.Algebra.BigOperators.Intervals

/-! # The cut at which one more partial trip becomes feasible -/

namespace BoundedRay
open Finset
noncomputable section

def restrictVec {n N : ℕ} (h : n≤N) (a : Vec N) : Vec n :=
  fun i => a ⟨i.val,i.isLt.trans_le h⟩

theorem pad_restrict_of_tail {n N : ℕ} (h : n≤N) (a : Vec N)
    (ht : ∀ i : Fin N, n ≤ i.val → a i=1) {j : ℕ} (hj : j<N) :
    pad 1 (restrictVec h a) j=ext0 a j := by
  by_cases hjn : j<n
  · simp [pad, ext0, restrictVec, hjn, hj]
  · simp only [pad, ext0, dite_eq_right hjn, dite_eq_left hj]
    exact (ht ⟨j,hj⟩ (Nat.le_of_not_gt hjn)).symm

theorem V_at_eigen_prefix {m n N : ℕ} (hm : 2≤m) (hn : n<N)
    (hnm : n+m-1≤N) (ht : ∀ i : Fin N, n ≤ i.val → eigVec hm N i=1) :
    V hm (eigVal_strictMono hm hn)=restrictVec hn.le (eigVec hm N) := by
  symm
  apply V_unique hm (eigVal_strictMono hm hn)
  intro i
  have hib : i.val+m≤N := by have := i.isLt; omega
  calc
    psum (pad 1 (restrictVec hn.le (eigVec hm N))) (i.val+m) =
        psum (ext0 (eigVec hm N)) (i.val+m) := by
      exact psum_congr (fun j hj => pad_restrict_of_tail _ _ ht (hj.trans_le hib))
    _ = row m (eigVec hm N) ⟨i.val,i.isLt.trans hn⟩ := by
      simp only [row, min_eq_right hib]
    _ = eigVal hm N * restrictVec hn.le (eigVec hm N) i :=
      row_eigVec hm ⟨i.val,i.isLt.trans hn⟩

theorem V_lower_eq_restrict {m : ℕ} (hm : 2≤m) (n : ℕ) :
    V hm (eigVal_strictMono hm (by omega : n<n+m-1)) =
      restrictVec (by omega : n≤n+m-1) (eigVec hm (n+m-1)) := by
  apply V_at_eigen_prefix hm (by omega) le_rfl
  intro i hi
  apply eigVec_last hm
  omega

theorem V_upper_eq_restrict {m : ℕ} (hm : 2≤m) (n : ℕ) :
    V hm (eigVal_strictMono hm (by omega : n<n+m)) =
      restrictVec (by omega : n≤n+m) (eigVec hm (n+m)) := by
  apply V_at_eigen_prefix hm (by omega) (by omega)
  intro i hi
  apply eigVec_last hm
  omega

theorem V_last_lower {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    V hm (eigVal_strictMono hm (by omega : n<n+m-1)) ⟨n-1,by omega⟩=1 := by
  rw [V_lower_eq_restrict]
  apply eigVec_last hm
  simp only [restrictVec]
  omega

theorem eigVal_lower_lt {m : ℕ} (hm : 2≤m) (n : ℕ) :
    eigVal hm n < eigVal hm (n+m-1) :=
  eigVal_strictMono hm (by omega)

theorem eigVal_upper_lt {m : ℕ} (hm : 2≤m) (n : ℕ) :
    eigVal hm n < eigVal hm (n+m) :=
  eigVal_strictMono hm (by omega)

theorem V_cap_of_cut {m n : ℕ} (hm : 2≤m) {x : ℝ} (hx : eigVal hm n<x)
    (hcut : eigVal hm (n+m-1)≤x) (i : Fin n) : V hm hx i≤1 := by
  have hi := i.isLt
  have hn : 0<n := by omega
  let h0 := eigVal_lower_lt hm n
  have hlast : V hm h0 ⟨n-1,by omega⟩=1 := V_last_lower hm hn
  have hbase := (candidate_monotone hm h0
    (show i≤(⟨n-1,by omega⟩ : Fin n) by change i.val≤n-1; omega))
  rw [hlast] at hbase
  rcases lt_or_eq_of_le hcut with h|h
  · exact (V_strictAnti hm h0 hx h i).le.trans hbase
  · subst x
    exact hbase

theorem cut_of_V_last {m n : ℕ} (hm : 2≤m) (hn : 0<n)
    {x : ℝ} (hx : eigVal hm n<x) (hcap : V hm hx ⟨n-1,by omega⟩≤1) :
    eigVal hm (n+m-1)≤x := by
  by_contra! h
  have hh := V_strictAnti hm hx (eigVal_lower_lt hm n) h ⟨n-1,by omega⟩
  rw [V_last_lower hm hn] at hh
  exact (not_lt_of_ge hcap) hh

theorem eigVal_small {m n : ℕ} (hm : 2≤m) (hn : 0<n) (hsmall : n≤m) :
    eigVal hm n = (n:ℝ) := by
  let i : Fin n := ⟨0,hn⟩
  have hones : ∀ j : Fin n, eigVec hm n j=1 :=
    fun j => eigVec_last hm j (by have := j.isLt; omega)
  have he : row m (eigVec hm n) i = eigVal hm n := by
    rw [row_eigVec, hones, mul_one]
  rw [← he]
  change psum (ext0 (eigVec hm n)) (min n (0+m)) = _
  rw [Nat.zero_add, min_eq_left hsmall]
  rw [psum_congr (g := fun _ => 1) (fun j hj => by simp only [ext0,dite_eq_left hj,hones])]
  simp [psum]

theorem feasible_lower_cut {m n : ℕ} (hm : 2≤m) {ρ x : ℝ} (hρ : 1≤ρ)
    {a : Vec n} (ha : Feasible m ρ x a) : eigVal hm (n+m-1)≤x := by
  have hρ' : 0<ρ := zero_lt_one.trans_le hρ
  have hx := feasible_eigVal_lt hm hρ' ha
  cases n with
  | zero =>
      have he := eigVal_small hm (by omega : 0<m-1) (by omega : m-1≤m)
      rw [Nat.zero_add, he]
      have h := ha.2.1
      rw [psum_pad, min_eq_left (Nat.zero_le _), psum_zero, zero_add, Nat.sub_zero] at h
      have hh := mul_le_mul_of_nonneg_left hρ (by positivity : 0≤((m-1:ℕ):ℝ))
      rw [mul_one] at hh
      exact hh.trans h
  | succ n =>
      apply cut_of_V_last hm (Nat.succ_pos n) hx
      let i : Fin (n+1) := ⟨n+1-1,by omega⟩
      change V hm hx i≤1
      have h := (feasible_ge_candidate hm hx ha i).trans (ha.1 i).2
      have hm' : V hm hx i*ρ≤1*ρ := by simpa only [one_mul, mul_one, mul_comm] using h
      exact le_of_mul_le_mul_right hm' hρ'

theorem R_glue {m : ℕ} (hm : 2≤m) (n : ℕ) :
    R hm (eigVal_upper_lt hm n) =
      R hm (show eigVal hm (n+1)<eigVal hm (n+m) from eigVal_strictMono hm (by omega)) := by
  let N := n+m
  let h₁ := eigVal_upper_lt hm n
  let h₂ : eigVal hm (n+1)<eigVal hm N := eigVal_strictMono hm (by dsimp [N]; omega)
  have he : (n+1)+m-1=N := by dsimp [N]; omega
  have hv₁ := V_upper_eq_restrict hm n
  have hv₂ : V hm h₂ = restrictVec (show n+1≤N by dsimp [N]; omega) (eigVec hm N) := by
    apply V_at_eigen_prefix hm (by dsimp [N]; omega) he.le
    intro i hi
    apply eigVec_last hm
    dsimp [N] at *
    omega
  have hl : head m (V hm h₁)=head m (V hm h₂) := by
    unfold head
    apply psum_congr
    intro j hj
    change pad 1 (V hm (eigVal_upper_lt hm n)) j=pad 1 (V hm h₂) j
    rw [hv₁,hv₂]
    have hjN : j<N := by dsimp [N]; omega
    rw [pad_restrict_of_tail _ _ _ hjN, pad_restrict_of_tail _ _ _ hjN]
    · intro i hi
      exact eigVec_last hm i (by dsimp [N] at *; omega)
    · intro i hi
      exact eigVec_last hm i (by dsimp [N] at *; omega)
  change eigVal hm N / head m (V hm h₁) = eigVal hm N / head m (V hm h₂)
  rw [hl]

theorem R_adjacent_le {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (h₁ : eigVal hm n<x) (h₂ : eigVal hm (n+1)<x)
    (hcut : eigVal hm (n+m)≤x) :
    R hm h₁≤R hm h₂ := by
  let a := V hm h₁
  let b := V hm h₂
  let z := restrictVec (Nat.le_succ n) b
  have bcap : ∀ i, b i≤1 := V_cap_of_cut hm h₂ (by
    simpa only [show n+1+m-1=n+m by omega] using hcut)
  have hp : ∀ j, pad 1 b j≤pad 1 z j := by
    intro j
    by_cases hj : j<n
    · have hjs : j<n+1 := by omega
      simp only [pad, dite_eq_left hj, dite_eq_left hjs, z, restrictVec, le_rfl]
    · by_cases hjs : j<n+1
      · simp only [pad, dite_eq_right hj, dite_eq_left hjs]
        exact bcap _
      · simp only [pad, dite_eq_right hj, dite_eq_right hjs, le_rfl]
  have hr : ∀ i : Fin n, residual m x z i≤tail m i := by
    intro i
    have hl := psum_mono_fn (k := i.val+m) (fun j _ => hp j)
    have hb := V_padded_eq hm h₂ ⟨i.val,i.isLt.trans (Nat.lt_succ_self n)⟩
    change psum (pad 1 b) (i.val+m)=x*z i at hb
    rw [hb,padded_row,one_mul] at hl
    unfold residual
    linarith
  have ha : ∀ i : Fin n, z i≤a i := by
    intro i
    have hn : 0<n := by have := i.isLt; omega
    have h : ∀ j, 0≤residual m x (fun k => a k-z k) j := by
      intro j
      rw [residual_sub, show a=V hm h₁ by rfl, V_residual]
      exact sub_nonneg.mpr (hr j)
    exact sub_nonneg.mp (residual_comparison hm hn h₁ h i)
  have hh : head m b ≤ head m a := by
    apply psum_mono_fn
    intro j _
    apply (hp j).trans
    unfold pad
    split
    · exact ha _
    · exact le_rfl
  have hx0 : 0≤x := by
    have hpos := R_pos hm h₁
    exact (div_pos_iff.mp hpos).elim (fun h => h.1.le)
      (fun h => False.elim ((not_lt_of_ge (head_V_pos hm h₁).le) h.2))
  exact div_le_div_of_nonneg_left hx0 (head_V_pos hm h₂) hh

noncomputable def T {m : ℕ} (hm : 2≤m) (n : ℕ) : ℝ :=
  R hm (eigVal_lower_lt hm n)

theorem R_eigVal_index_congr {m : ℕ} (hm : 2≤m) {n j k : ℕ} (e : j=k)
    {hj : eigVal hm n<eigVal hm j} {hk : eigVal hm n<eigVal hm k} :
    R hm hj=R hm hk := by
  subst k
  rfl

theorem T_next {m : ℕ} (hm : 2≤m) (n : ℕ) :
    T hm (n+1)=R hm (eigVal_upper_lt hm n) := by
  rw [R_glue]
  unfold T
  exact R_eigVal_index_congr hm (by omega : n+1+m-1=n+m)

theorem T_strictMono {m : ℕ} (hm : 2≤m) : StrictMono (T hm) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [T_next]
  exact R_strictMono hm (eigVal_lower_lt hm n) (eigVal_upper_lt hm n)
    (eigVal_strictMono hm (by omega))

theorem T_zero {m : ℕ} (hm : 2≤m) : T hm 0=1 := by
  have hk : ∀ j, pad 1 (V hm (eigVal_lower_lt hm 0)) j=1 := by
    intro j
    simp [pad]
  have hhead : head m (V hm (eigVal_lower_lt hm 0)) = ((m-1 : ℕ) : ℝ) := by
    unfold head
    rw [psum_congr (g := fun _ => 1) (fun i _ => hk i)]
    simp [psum]
  change eigVal hm (0+m-1)/head m (V hm (eigVal_lower_lt hm 0))=1
  rw [hhead,Nat.zero_add,eigVal_small hm (by omega : 0<m-1) (by omega : m-1≤m)]
  exact div_self (by exact_mod_cast (by omega : m-1≠0))

/-- A half-ratio in its spectral interval is globally optimal for the radius
given by its reach: any canonical capped schedule at that radius needs at
least the same half-ratio. -/
theorem R_global_optimal {m n : ℕ} (hm : 2≤m) {x : ℝ}
    (hlo : eigVal hm (n+m-1)≤x) (hhi : x<eigVal hm (n+m)) :
    let hx : eigVal hm n<x := (eigVal_lower_lt hm n).trans_le hlo
    let ρ := R hm hx
    (∃ a : Vec n, Feasible m ρ x a) ∧
    ∀ (k : ℕ) (y : ℝ) (b : Vec k), Feasible m ρ y b → x≤y := by
  let hx := (eigVal_lower_lt hm n).trans_le hlo
  let ρ := R hm hx
  have hρ : 1≤ρ := by
    rw [← T_zero hm]
    apply (T_strictMono hm).monotone (Nat.zero_le n) |>.trans
    rcases lt_or_eq_of_le hlo with h|h
    · exact (R_strictMono hm (eigVal_lower_lt hm n) hx h).le
    · subst x; exact le_rfl
  refine ⟨⟨_,candidate_feasible hm hx (V_cap_of_cut hm hx hlo)⟩, ?_⟩
  intro k y b hb
  by_contra! hy
  have hcut := feasible_lower_cut hm hρ hb
  have hyk := feasible_eigVal_lt hm (zero_lt_one.trans_le hρ) hb
  have hkn : k≤n := by
    by_contra! h
    have hc : eigVal hm (n+m) ≤ eigVal hm (k+m-1) :=
      (eigVal_strictMono hm).monotone (by omega)
    exact (not_lt_of_ge (hc.trans hcut)) (hy.trans hhi)
  have upper : ∀ j≤n, eigVal hm j<x := fun j hj =>
    lt_of_le_of_lt ((eigVal_strictMono hm).monotone hj) hx
  have chain : ∀ (j : ℕ) (hj : j≤n), R hm (upper j hj)≤ρ := by
    have aux : ∀ (d j : ℕ) (e : j+d=n), R hm (upper j (by omega))≤ρ := by
      intro d
      induction d with
      | zero =>
          intro j e
          have ej : j=n := by omega
          subst j
          exact le_rfl
      | succ d ih =>
          intro j e
          have he : (j+1)+d=n := by omega
          have hnext := ih (j+1) he
          have hcut' : eigVal hm (j+m)≤x := by
            exact ((eigVal_strictMono hm).monotone (by omega : j+m≤n+m-1)).trans hlo
          exact (R_adjacent_le hm (upper j (by omega)) (upper (j+1) (by omega)) hcut').trans hnext
    intro j hj
    exact aux (n-j) j (by omega)
  have hreach := feasible_le_R hm hyk hb
  have hstrict := R_strictMono hm hyk (upper k hkn) hy
  exact (not_lt_of_ge ((chain k hkn).trans hreach)) hstrict

#print axioms V_last_lower
#print axioms R_glue
#print axioms T_strictMono
#print axioms R_global_optimal

end
end BoundedRay
