import BoundedRay.RatioGap

/-! # Uniqueness of the nonnegative equality profile

A harmonic comparison gives linear growth. The second differences then
vanish by a weighted supremum contraction. In particular this proof does not
assume a decomposition into characteristic roots.
-/

namespace BoundedRay
open Finset Set Filter Real
open scoped Topology
noncomputable section

def Harmonic (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, (m:ℝ)*f (i+1)=((m:ℝ)-1)*f i+f (i+m)

def delta (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i+1)-f i
def dd (f : ℕ → ℝ) (i : ℕ) : ℝ := delta f (i+1)-delta f i

theorem psum_add (f g : ℕ → ℝ) (k : ℕ) :
    psum (fun j => f j+g j) k=psum f k+psum g k := by
  simp only [psum,sum_add_distrib]

theorem psum_succ_head (f : ℕ → ℝ) (k : ℕ) :
    psum f (k+1)=f 0+psum (fun j => f (j+1)) k := by
  simpa only [psum,add_comm] using sum_range_succ' f k

theorem psum_dd (f : ℕ → ℝ) (i k : ℕ) :
    psum (fun j => dd f (i+j)) k=delta f (i+k)-delta f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [psum_succ,ih,dd,Nat.add_assoc]; ring

def W (f : ℕ → ℝ) (i k : ℕ) : ℝ :=
  psum (fun j => ((k-j:ℕ):ℝ)*dd f (i+j)) k

theorem W_telescope (f : ℕ → ℝ) (i k : ℕ) :
    W f i k=f (i+k+1)-f i-((k+1:ℕ):ℝ)*delta f i := by
  induction k with
  | zero => simp [W,delta]
  | succ k ih =>
      have he : psum (fun j => ((k+1-j:ℕ):ℝ)*dd f (i+j)) k =
          W f i k+psum (fun j => dd f (i+j)) k := by
        unfold W
        rw [← psum_add]
        apply psum_congr
        intro j hj
        rw [show k+1-j=(k-j)+1 by omega,Nat.cast_add,Nat.cast_one]
        ring
      change psum (fun j => ((k+1-j:ℕ):ℝ)*dd f (i+j)) (k+1)=_
      rw [psum_succ,he,ih,psum_dd,
        show k+1-k=1 by omega,Nat.cast_one,one_mul,dd]
      simp only [delta,Nat.cast_add,Nat.cast_one,Nat.add_assoc]
      ring

theorem W_zero {m : ℕ} (hm : 2≤m) {f : ℕ → ℝ} (hf : Harmonic m f) (i : ℕ) :
    W f i (m-1)=0 := by
  rw [W_telescope,show i+(m-1)+1=i+m by omega,show m-1+1=m by omega]
  unfold delta
  nlinarith only [hf i]

theorem W_split (f : ℕ → ℝ) (i k : ℕ) :
    W f i k = (k:ℝ)*dd f i+psum (fun j => ((k-(j+1):ℕ):ℝ)*dd f (i+1+j)) k := by
  cases k with
  | zero => simp [W]
  | succ k =>
      change psum (fun j => ((k+1-j:ℕ):ℝ)*dd f (i+j)) (k+1)=_
      rw [psum_succ_head]
      simp only [Nat.sub_zero,Nat.add_zero,psum_succ,nsmul_eq_mul,Nat.succ_eq_add_one,
        Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
      rw [show ((k+1:ℕ):ℝ)*dd f i+
          psum (fun j => ((k+1-(j+1):ℕ):ℝ)*dd f (i+1+j)) k =
          ((k+1:ℕ):ℝ)*dd f i+
          psum (fun j => ((k+1-(j+1):ℕ):ℝ)*dd f (i+(j+1))) k by
        congr 1
        exact psum_congr (fun j _ => by rw [show i+1+j=i+(j+1) by omega])]
  
theorem dd_weighted {m : ℕ} (hm : 2≤m) {f : ℕ → ℝ} (hf : Harmonic m f) (i : ℕ) :
    psum (fun j => ((j+1:ℕ):ℝ)*dd f (i+1+j)) (m-1) =
      (((m-1:ℕ):ℝ)*(m:ℝ))*dd f i := by
  let k := m-1
  let S := psum (fun j => dd f (i+1+j)) k
  let B := psum (fun j => ((k-(j+1):ℕ):ℝ)*dd f (i+1+j)) k
  have hw₁ : (k:ℝ)*dd f i+B=0 := (W_split f i k).symm.trans (W_zero hm hf i)
  have he : W f (i+1) k=B+S := by
    unfold B S W
    rw [← psum_add]
    apply psum_congr
    intro j hj
    rw [show k-j=(k-(j+1))+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  have hw₂ : B+S=0 := he.symm.trans (W_zero hm hf (i+1))
  have hs : S=(k:ℝ)*dd f i := by linarith
  have hh : psum (fun j => ((j+1:ℕ):ℝ)*dd f (i+1+j)) k =
      ((k+1:ℕ):ℝ)*S-W f (i+1) k := by
    unfold S W
    rw [← psum_mul_left,← psum_sub]
    apply psum_congr
    intro j hj
    rw [Nat.cast_sub (by omega : j ≤ k),Nat.cast_add,Nat.cast_add,Nat.cast_one]
    ring
  change _=((k:ℝ)*(m:ℝ))*dd f i
  rw [hh,hs,W_zero hm hf,show k+1=m by dsimp [k]; omega,sub_zero]
  ring

theorem psum_nat_plus_one (k : ℕ) :
    psum (fun j => ((j+1:ℕ):ℝ)) k = (k:ℝ)*((k+1:ℕ):ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      change psum (fun j => ((j+1:ℕ):ℝ)) (k+1)=_
      rw [psum_succ,ih]
      push_cast
      ring

theorem harmonic_minimum {m N : ℕ} (hm : 2≤m) {f : ℕ → ℝ} (hf : Harmonic m f)
    (h0 : 0≤f 0) (ht : ∀ i, N ≤ i → i<N+m-1 → 0≤f i) :
    ∀ i<N+m-1, 0≤f i := by
  classical
  intro i hi
  by_contra! hni
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (range (N+m-1)) f ⟨i,mem_range.mpr hi⟩
  have hjv : f j<0 := (hmin i (mem_range.mpr hi)).trans_lt hni
  have hx : ∃ k, k<N+m-1 ∧ f k=f j := ⟨j,mem_range.mp hj,rfl⟩
  let k := Nat.find hx
  have hk : k<N+m-1 ∧ f k=f j := Nat.find_spec hx
  have hkv : f k<0 := hk.2 ▸ hjv
  have hk0 : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e] at hkv
    exact (not_lt_of_ge h0) hkv
  have hkN : k<N := by
    by_contra! h
    exact (not_lt_of_ge (ht k h hk.1)) hkv
  have h₁ : f k≤f (k-1) := by
    rw [hk.2]
    exact hmin _ (mem_range.mpr (by omega))
  have h₂ : f k≤f (k-1+m) := by
    rw [hk.2]
    exact hmin _ (mem_range.mpr (by omega))
  have he := hf (k-1)
  rw [show k-1+1=k by omega] at he
  have hm' : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hkEq : f (k-1)=f k := by
    apply le_antisymm _ h₁
    by_contra! hc
    nlinarith only [he,h₂,mul_pos (show 0<(m:ℝ)-1 by linarith) (sub_pos.mpr hc)]
  exact (Nat.find_min hx (show k-1<k by omega)) ⟨by omega,hkEq.trans hk.2⟩

theorem harmonic_linear_growth {m : ℕ} (hm : 2≤m) {f : ℕ → ℝ}
    (hf : Harmonic m f) (hf0 : ∀ i, 0≤f i)
    (hgeom : ∀ i, base m*f i≤f (i+1)) :
    ∃ B≥0, ∀ i, |f i|≤B*((i:ℝ)+1) := by
  let b := base m
  let D := b^(m-2)
  have hb : 0<b := base_pos hm
  have hb1 : b≤1 := (base_lt_one hm).le
  have hD : 0<D := pow_pos hb _
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  let C := (m:ℝ)*f 1/D
  have hC : 0≤C := div_nonneg (mul_nonneg hm0.le (hf0 1)) hD.le
  refine ⟨f 0+C,add_nonneg (hf0 _) hC,?_⟩
  intro n
  rw [abs_of_nonneg (hf0 n)]
  by_cases hn : n=0
  · subst n
    simp
    linarith
  have hn0 : 0<n := by omega
  let R := ((n+m-2:ℕ):ℝ)
  have hR : 0<R := by dsimp [R]; exact_mod_cast (by omega : 0<n+m-2)
  let s := D*f n/R
  have hs : 0≤s := div_nonneg (mul_nonneg hD.le (hf0 n)) hR.le
  let g : ℕ → ℝ := fun i => f i-(i:ℝ)*s
  have hg : Harmonic m g := by
    intro i
    dsimp [g]
    push_cast
    nlinarith only [hf i]
  have htail : ∀ i, n ≤ i → i<n+m-1 → 0≤g i := by
    intro i hni hi
    have hic : (i:ℝ)≤R := by dsimp [R]; exact_mod_cast (by omega : i ≤ n+m-2)
    have hgeo := geometric_lower (y := f) hb.le n (i-n) (fun d _ => hgeom (n+d))
    rw [show n+(i-n)=i by omega] at hgeo
    have hd : D≤b^(i-n) := pow_le_pow_of_le_one hb.le hb1 (by omega)
    have hbound := (mul_le_mul_of_nonneg_right hd (hf0 n)).trans hgeo
    have hmulti := mul_le_mul_of_nonneg_right hic hs
    have hresolve : R*s=D*f n := by dsimp [s]; field_simp [hR.ne']
    dsimp [g]
    rw [hresolve] at hmulti
    linarith
  have hmin := harmonic_minimum hm hg (show 0≤g 0 by simpa [g] using hf0 0) htail
    1 (by omega : 1<n+m-1)
  have hsle : s≤f 1 := by simpa [g] using sub_nonneg.mp hmin
  have hfn : D*f n≤f 1*R := (div_le_iff₀ hR).mp hsle
  have hRbound : R≤(m:ℝ)*((n:ℝ)+1) := by
    dsimp [R]
    rw [Nat.cast_sub (by omega : 2 ≤ n+m),Nat.cast_add,Nat.cast_ofNat]
    have hm' : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (by linarith : 0≤(m:ℝ)-1) (Nat.cast_nonneg (α := ℝ) n)]
  have href : f n≤C*((n:ℝ)+1) := by
    have hh := hfn.trans (mul_le_mul_of_nonneg_left hRbound (hf0 1))
    have hh' := (le_div_iff₀ hD).mpr (by simpa only [mul_comm D] using hh)
    dsimp [C]
    convert hh' using 1
    ring
  exact href.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hf0 0)) (by positivity))

theorem harmonic_affine {m : ℕ} (hm : 2≤m) {f : ℕ → ℝ} (hf : Harmonic m f)
    (hf0 : ∀ i, 0≤f i) (hgeom : ∀ i, base m*f i≤f (i+1)) :
    ∀ i, f i=f 0+(i:ℝ)*(f 1-f 0) := by
  obtain ⟨B,hB,hgrow⟩ := harmonic_linear_growth hm hf hf0 hgeom
  let k := m-1
  have hk : 0<k := by dsimp [k]; omega
  let C := 2*(m:ℝ)
  have hC : (4:ℝ)≤C := by
    dsimp [C]
    have hh : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    linarith
  let η := fun i : ℕ => |dd f i|/((i:ℝ)+C)
  have hD : ∀ i : ℕ, 0<(i:ℝ)+C := fun i => by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hfB : ∀ i, f i≤B*((i:ℝ)+1) := fun i => (le_abs_self _).trans (hgrow i)
  have hη : ∀ i, η i≤4*B := by
    intro i
    apply (div_le_iff₀ (hD i)).mpr
    change |dd f i|≤4*B*((i:ℝ)+C)
    unfold dd delta
    rw [abs_le]
    have h1 := hfB (i+1)
    have h2 := hfB (i+1+1)
    push_cast at h1 h2
    constructor <;>
      nlinarith only [hfB i,h1,h2,hf0 i,hf0 (i+1),hf0 (i+1+1),
        mul_nonneg hB (show 0≤C-3 by linarith)]
  let M := sSup (range η)
  have hb : BddAbove (range η) := ⟨4*B,by rintro _ ⟨i,rfl⟩; exact hη i⟩
  have hle : ∀ i, η i≤M := fun i => le_csSup hb ⟨i,rfl⟩
  have hM : 0≤M := (div_nonneg (abs_nonneg _) (hD 0).le).trans (hle 0)
  have hηM : ∀ i, η i≤3*M/4 := by
    intro i
    have hr : ∀ j, |dd f j|≤M*((j:ℝ)+C) := fun j => (div_le_iff₀ (hD j)).mp (hle j)
    have hk' : 0 < (k:ℝ)*((m:ℝ)) := by
      exact mul_pos (by exact_mod_cast hk) (by exact_mod_cast (by omega : 0<m))
    have hwt := dd_weighted hm hf i
    change psum (fun j => ((j+1:ℕ):ℝ)*dd f (i+1+j)) k =
        ((k:ℝ)*(m:ℝ))*dd f i at hwt
    have hab := abs_sum_le_sum_abs (f := fun j => ((j+1:ℕ):ℝ)*dd f (i+1+j)) (range k)
    change |psum (fun j => ((j+1:ℕ):ℝ)*dd f (i+1+j)) k| ≤ _ at hab
    rw [hwt,abs_mul,abs_of_pos hk'] at hab
    have hw : (∑ j ∈ range k, |((j+1:ℕ):ℝ)*dd f (i+1+j)|)≤
        (M*((i:ℝ)+C+(k:ℝ)))*psum (fun j => ((j+1:ℕ):ℝ)) k := by
      rw [← psum_mul_left]
      apply psum_mono_fn
      intro j hj
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (hr (i+1+j)).trans
      apply mul_le_mul_of_nonneg_left _ hM
      have hh : (((i+1+j:ℕ):ℝ)+C)≤(i:ℝ)+C+(k:ℝ) := by
        have hcast : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast (by omega : j+1 ≤ k)
        push_cast at *
        linarith
      exact hh
    have hden := hab.trans hw
    rw [psum_nat_plus_one,show k+1=m by dsimp [k]; omega] at hden
    have hda : |dd f i|≤ M*((i:ℝ)+C+(k:ℝ))/2 := by
      apply le_of_mul_le_mul_left _ hk'
      nlinarith only [hden]
    have hkcap : 2*(k:ℝ)≤(i:ℝ)+C := by dsimp [k,C]; exact_mod_cast (by omega : 2*(m-1) ≤ i+2*m)
    apply (div_le_iff₀ (hD i)).mpr
    apply hda.trans
    have ht := mul_le_mul_of_nonneg_left hkcap hM
    nlinarith only [ht]
  have hupper : M≤3*M/4 := csSup_le ⟨η 0,⟨0,rfl⟩⟩ (by rintro _ ⟨i,rfl⟩; exact hηM i)
  have hz : M=0 := by linarith
  have hd0 : ∀ i, dd f i=0 := by
    intro i
    have hu := hle i
    rw [hz] at hu
    have hv := (div_le_iff₀ (hD i)).mp hu
    have hv' : |dd f i|≤0 := by simpa using hv
    exact abs_eq_zero.mp (le_antisymm hv' (abs_nonneg _))
  have hΔ : ∀ i, delta f i=delta f 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
        exact (sub_eq_zero.mp (hd0 i)).trans ih
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
      have he := hΔ i
      unfold delta at he
      simp only [Nat.cast_succ]
      nlinarith only [he,ih]

#print axioms harmonic_minimum
#print axioms harmonic_affine

end
end BoundedRay
