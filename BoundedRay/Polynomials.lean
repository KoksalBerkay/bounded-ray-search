import BoundedRay.Existence

/-! # The polynomial formulation of Bose, De Carufel and Durocher
The finite recurrence predicate below fixes exactly the prefix of their
polynomials needed by the terminal equations. No sign hypothesis is placed on
the non-initial entries of a putative zero-boundary root.
-/

namespace BoundedRay
open Finset
noncomputable section

/-- The portion of the paper's polynomial recurrence before the terminal block. -/
def BosePrefix (m n : ℕ) (p : ℕ → ℝ) : Prop :=
  (0<n → p (m-1)=psum p (m-1)*(p 0-1)) ∧
  ∀ i, i+1<n → p (i+m)=psum p (m-1)*(p (i+1)-p i)

def BoseTerminal (m n : ℕ) (ρ : ℝ) (p : ℕ → ℝ) : Prop :=
  BosePrefix m n p ∧ ∀ j, n≤j → j<n+m-1 → p j=ρ

def OrderedInitial (m : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ i<m-1, 0≤p i) ∧ ∀ i j, i≤j → j<m-1 → p i≤p j

theorem bosePrefix_iff_rows {m n : ℕ} (hm : 2≤m) (p : ℕ → ℝ) :
    BosePrefix m n p ↔ ∀ i<n, psum p (i+m)=psum p (m-1)*p i := by
  constructor
  · intro h i
    induction i with
    | zero =>
        intro hi
        rw [Nat.zero_add, show m=(m-1)+1 by omega, psum_succ]
        rw [show (m-1)+1-1=m-1 by omega, h.1 hi]
        ring
    | succ i ih =>
        intro hi
        rw [show i+1+m=(i+m)+1 by omega, psum_succ, ih (by omega), h.2 i hi]
        ring
  · intro h
    refine ⟨?_, ?_⟩
    · intro hn
      have hh := h 0 hn
      rw [Nat.zero_add, show m=(m-1)+1 by omega, psum_succ] at hh
      rw [show (m-1)+1-1=m-1 by omega] at hh
      nlinarith
    · intro i hi
      have h1 := h i (by omega)
      have h2 := h (i+1) hi
      rw [show i+1+m=(i+m)+1 by omega, psum_succ, h1] at h2
      nlinarith

def takeVec (n : ℕ) (p : ℕ → ℝ) : Vec n := fun i => p i.val

theorem BoseTerminal.pad_eq {m n : ℕ} {ρ : ℝ} {p : ℕ → ℝ}
    (h : BoseTerminal m n ρ p) {j : ℕ} (hj : j<n+m-1) :
    pad ρ (takeVec n p) j=p j := by
  by_cases hn : j<n
  · simp [pad,dite_eq_left hn,takeVec]
  · simp only [pad,dite_eq_right hn]
    exact (h.2 j (by omega) hj).symm

theorem BoseTerminal.psum_pad_eq {m n : ℕ} {ρ : ℝ} {p : ℕ → ℝ}
    (h : BoseTerminal m n ρ p) {k : ℕ} (hk : k≤n+m-1) :
    psum (pad ρ (takeVec n p)) k=psum p k :=
  psum_congr (fun _ hj => h.pad_eq (hj.trans_le hk))

theorem BoseTerminal.residual_eq {m n : ℕ} (hm : 2≤m) {ρ : ℝ} {p : ℕ → ℝ}
    (h : BoseTerminal m n ρ p) (i : Fin n) :
    residual m (psum p (m-1)) (takeVec n p) i=ρ*tail m i := by
  have r := (bosePrefix_iff_rows hm p).mp h.1 i.val i.isLt
  have hh := h.psum_pad_eq (show i.val+m≤n+m-1 by have := i.isLt; omega)
  rw [padded_row] at hh
  change psum p (m-1)*p i.val-row m (takeVec n p) i=ρ*tail m i
  linarith

theorem BoseTerminal.pos_prefix_s_gt {m n : ℕ} (hm : 2≤m) (hn : 0<n)
    {ρ : ℝ} (hρ : 0<ρ) {p : ℕ → ℝ}
    (h : BoseTerminal m n ρ p) (hp : ∀ i<n, 0≤p i) :
    eigVal hm n<psum p (m-1) := by
  by_contra! contra
  have hres : ∀ i : Fin n, 0≤residual m (psum p (m-1)) (takeVec n p) i := by
    intro i
    rw [h.residual_eq hm]
    exact mul_nonneg hρ.le (tail_nonneg i)
  obtain ⟨i,hi⟩ := tail_has_pos hm hn
  have he := residual_obstruction hm hn contra (z := takeVec n p)
    (fun i : Fin n => hp _ i.isLt) hres i
  rw [h.residual_eq hm] at he
  exact (mul_pos hρ hi).ne' he

theorem BoseTerminal.resolvent {m n : ℕ} (hm : 2≤m) {ρ : ℝ} (_hρ : 0<ρ)
    {p : ℕ → ℝ} (h : BoseTerminal m n ρ p)
    (hx : eigVal hm n<psum p (m-1)) :
    takeVec n p=(fun i => ρ*V hm hx i) := by
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n =>
      apply residual_injective hm (Nat.succ_pos n) hx
      funext i
      change residual m (psum p (m-1)) (takeVec (n+1) p) i =
        residual m (psum p (m-1)) (fun j => ρ*V hm hx j) i
      rw [h.residual_eq hm,residual_scale,V_residual]

theorem BoseTerminal.reach {m n : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 0<ρ)
    {p : ℕ → ℝ} (h : BoseTerminal m n ρ p)
    (hx : eigVal hm n<psum p (m-1)) : R hm hx=ρ := by
  have hsum := h.psum_pad_eq (show m-1≤n+m-1 by omega)
  rw [h.resolvent hm hρ hx] at hsum
  rw [show pad ρ (fun i => ρ*V hm hx i) =
      fun j => ρ*pad 1 (V hm hx) j by exact funext (pad_scale ρ _)] at hsum
  rw [psum_mul_left] at hsum
  change ρ*head m (V hm hx)=psum p (m-1) at hsum
  exact (div_eq_iff (head_V_pos hm hx).ne').mpr hsum.symm

theorem bose_ordered_root_unique {m n : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 0<ρ)
    {p q : ℕ → ℝ} (hp : BoseTerminal m n ρ p) (hq : BoseTerminal m n ρ q)
    (hxp : eigVal hm n<psum p (m-1)) (hxq : eigVal hm n<psum q (m-1)) :
    ∀ j<n+m-1, p j=q j := by
  have ep := hp.reach hm hρ hxp
  have eq := hq.reach hm hρ hxq
  have hs : psum p (m-1)=psum q (m-1) := by
    rcases lt_trichotomy (psum p (m-1)) (psum q (m-1)) with h|h|h
    · have h' := R_strictMono hm hxp hxq h
      rw [ep,eq] at h'
      exact (lt_irrefl _ h').elim
    · exact h
    · have h' := R_strictMono hm hxq hxp h
      rw [ep,eq] at h'
      exact (lt_irrefl _ h').elim
  have hv : V hm hxp=V hm hxq := by
    have a := (V_residual hm hxp)
    have b := (V_residual hm hxq)
    cases n with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n =>
        apply residual_injective hm (Nat.succ_pos n) hxp
        funext i
        change residual m (psum p (m-1)) (V hm hxp) i =
          residual m (psum p (m-1)) (V hm hxq) i
        rw [a i,hs,b i]
  intro j hj
  rw [← hp.pad_eq hj, ← hq.pad_eq hj, hp.resolvent hm hρ hxp, hq.resolvent hm hρ hxq, hv]

theorem bose_zero_early {m n : ℕ} (hm : 2≤m) (hn : n<m-1)
    {p : ℕ → ℝ} (hp : BoseTerminal m n 0 p) (ha : OrderedInitial m p) :
    ∀ i<m-1, p i=0 := by
  intro i hi
  by_cases h : i≤n
  · have hzero := hp.2 n le_rfl (by omega)
    have hle := ha.2 i n h hn
    rw [hzero] at hle
    exact le_antisymm hle (ha.1 i hi)
  · exact hp.2 i (by omega) (by omega)

theorem bose_zero_sum_le {m n : ℕ} (hm : 2≤m) {p : ℕ → ℝ}
    (hp : BoseTerminal m n 0 p) (ha : OrderedInitial m p) :
    psum p (m-1)≤eigVal hm n := by
  by_cases hn : n<m-1
  · have he := psum_congr (g := fun _ => 0) (bose_zero_early hm hn hp ha)
    have h0 : psum p (m-1)=0 := by simpa [psum] using he
    rw [h0]
    cases n with
    | zero => simp
    | succ n => exact (eigVal_pos hm (Nat.succ_pos n)).le
  · have hn0 : 0<n := by omega
    by_contra! hh
    have he : takeVec n p=(fun _ => 0) := by
      apply residual_injective hm hn0 hh
      funext i
      change residual m (psum p (m-1)) (takeVec n p) i =
        residual m (psum p (m-1)) (fun _ : Fin n => 0) i
      rw [hp.residual_eq hm,residual_zero,zero_mul]
    have hsum : psum p (m-1)=0 := by
      rw [psum_congr (g := fun _ => 0) (fun j hj => congrFun he ⟨j,by omega⟩)]
      simp [psum]
    rw [hsum] at hh
    exact (not_lt_of_ge (eigVal_pos hm hn0).le) hh

def normScale {m : ℕ} (hm : 2≤m) (n : ℕ) : ℝ :=
  eigVal hm n / psum (ext0 (eigVec hm n)) (m-1)

theorem pad_zero_eq_ext0 {n : ℕ} (a : Vec n) : pad 0 a=ext0 a := rfl

theorem psum_ext0 {n : ℕ} (a : Vec n) (k : ℕ) :
    psum (ext0 a) k=psum (ext0 a) (min n k) := by
  simpa only [pad_zero_eq_ext0,mul_zero,add_zero] using psum_pad a 0 k

theorem eigVec_monotone {m n : ℕ} (hm : 2≤m) : Monotone (eigVec hm n) := by
  intro i j hij
  have hi := i.isLt
  have hn : 0<n := by omega
  have hrow : row m (eigVec hm n) i≤row m (eigVec hm n) j := by
    apply psum_le_psum (min_le_min_left n (by have h : i.val≤j.val := hij; omega))
    exact fun k _ => ext0_nonneg (fun l : Fin n => (eigVec_pos hm l).le) k
  rw [row_eigVec,row_eigVec] at hrow
  exact le_of_mul_le_mul_left hrow (eigVal_pos hm hn)

theorem alphaSum_pos {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    0 < psum (ext0 (eigVec hm n)) (m-1) := by
  have h := value_le_psum (f := ext0 (eigVec hm n)) (by omega : 0<m-1)
    (fun j _ => ext0_nonneg (fun i => (eigVec_pos hm i).le) j)
  have hp : 0<ext0 (eigVec hm n) 0 := by
    rw [ext0,dite_eq_left hn]
    exact eigVec_pos hm (⟨0,hn⟩ : Fin n)
  exact hp.trans_le h

/-- The positive extremal zero-boundary vector, extended by its zero tail. -/
def alphaSeq {m : ℕ} (hm : 2≤m) (n : ℕ) : ℕ → ℝ :=
  pad 0 (fun i => normScale hm n*eigVec hm n i)

theorem alpha_earlier_sum {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    psum (alphaSeq hm n) (m-1)=eigVal hm n := by
  have he : alphaSeq hm n =
      (fun j => normScale hm n*ext0 (eigVec hm n) j) := by
    funext j
    by_cases hj : j<n <;> simp [alphaSeq,pad,ext0,hj]
  rw [he,psum_mul_left,normScale]
  exact div_mul_cancel₀ _ (alphaSum_pos hm hn).ne'

theorem alpha_zero_terminal {m n : ℕ} (hm : 2≤m) (hn : 0<n) :
    BoseTerminal m n 0 (alphaSeq hm n) := by
  refine ⟨(bosePrefix_iff_rows hm _).mpr ?_, fun j hj _ => ?_⟩
  · intro i hi
    have hrow := row_eigVec hm ⟨i,hi⟩
    rw [alpha_earlier_sum hm hn]
    unfold alphaSeq
    rw [pad_zero_eq_ext0, psum_ext0]
    change row m (fun j => normScale hm n*eigVec hm n j) ⟨i,hi⟩ =
      eigVal hm n * ext0 (fun j => normScale hm n*eigVec hm n j) i
    rw [row_scale,hrow]
    simp only [ext0,dite_eq_left hi]
    ring
  · simp [alphaSeq,pad,dite_eq_right (not_lt_of_ge hj)]

theorem alpha_ordered {m n : ℕ} (hm : 2≤m) (hn : m-1≤n) :
    OrderedInitial m (alphaSeq hm n) := by
  have hn0 : 0<n := by omega
  have hs : 0≤normScale hm n := (div_pos (eigVal_pos hm hn0) (alphaSum_pos hm hn0)).le
  refine ⟨?_,?_⟩
  · intro i hi
    have hin := hi.trans_le hn
    simp only [alphaSeq,pad,dite_eq_left hin]
    exact mul_nonneg hs (eigVec_pos hm _).le
  · intro i j hij hj
    have hjn := hj.trans_le hn
    have hin := hij.trans_lt hjn
    simp only [alphaSeq,pad,dite_eq_left hin,dite_eq_left hjn]
    exact mul_le_mul_of_nonneg_left (eigVec_monotone hm (show (⟨i,hin⟩ : Fin n)≤⟨j,hjn⟩ from hij)) hs

/-- The extremal zero-boundary sum in the original conjecture. -/
theorem alpha_attains_maximum {m n : ℕ} (hm : 2≤m) (hn : m-1≤n) :
    (BoseTerminal m n 0 (alphaSeq hm n) ∧ OrderedInitial m (alphaSeq hm n) ∧
      psum (alphaSeq hm n) (m-1)=eigVal hm n) ∧
    ∀ p : ℕ → ℝ, BoseTerminal m n 0 p → OrderedInitial m p →
      psum p (m-1)≤psum (alphaSeq hm n) (m-1) := by
  have hn0 : 0<n := by omega
  refine ⟨⟨alpha_zero_terminal hm hn0, alpha_ordered hm hn, alpha_earlier_sum hm hn0⟩,
    ?_⟩
  intro p h1 h2
  rw [alpha_earlier_sum hm hn0]
  exact bose_zero_sum_le hm h1 h2

/-- Counterexample to the literal unrestricted ordered-root claim:
three rays, one partial trip and radius \(5/4\). -/
theorem bose_unrestricted_false :
    ¬ ∃ p : ℕ → ℝ, BoseTerminal 3 1 (5/4) p ∧ OrderedInitial 3 p := by
  rintro ⟨p,h,ho⟩
  have h1 : p 1=5/4 := h.2 1 (by norm_num) (by norm_num)
  have h2 : p 2=5/4 := h.2 2 (by norm_num) (by norm_num)
  have h01 : p 0≤p 1 := ho.2 0 1 (by norm_num) (by norm_num)
  have h0 := ho.1 0 (by norm_num)
  have hf := h.1.1 (by norm_num : 0<(1:ℕ))
  change p 2=psum p 2 * (p 0-1) at hf
  have hs : psum p 2=p 0+p 1 := by rw [psum_succ,psum_succ,psum_zero,zero_add]
  rw [hs,h1,h2] at hf
  have hupper : (p 0+(5/4:ℝ))*(p 0-1)≤(5/2:ℝ)*(1/4) := by
    have hab : p 0+(5/4:ℝ)≤5/2 := by linarith
    have hbc : p 0-1≤(1/4:ℝ) := by linarith
    have hA : 0≤p 0+(5/4:ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left hbc hA).trans (mul_le_mul_of_nonneg_right hab (by norm_num))
  linarith

#print axioms bose_ordered_root_unique
#print axioms alpha_attains_maximum
#print axioms bose_unrestricted_false

end
end BoundedRay
