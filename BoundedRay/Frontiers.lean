import BoundedRay.Existence
import Mathlib.Data.List.Sort

/-! # Reduction of arbitrary finite excursion lists to a sorted frontier queue -/

namespace BoundedRay
namespace Frontiers
noncomputable section

abbrev Sorted (F : List ℝ) : Prop := F.Pairwise (· ≤ ·)

def ins (d : ℝ) (F : List ℝ) : List ℝ := F.orderedInsert (· ≤ ·) d

def raise (F : List ℝ) (f d : ℝ) : List ℝ := ins d (F.erase f)

def Ready (ρ x S : ℝ) (F : List ℝ) : Prop := ∀ f ∈ F, f < ρ → S ≤ x*f

/-- An admissible list of useful completed excursions, in normalized units.
Entries equal to the cap denote completed rays. Head-only selection is enabled
when `greedy` is true. Readiness is the condition at the start of an excursion,
including targets not on the ray selected by that excursion. -/
inductive Run (ρ x : ℝ) (greedy : Bool) : ℝ → List ℝ → List ℝ → Prop
  | done {S F} (h : ∀ f ∈ F, f = ρ) : Run ρ x greedy S F []
  | step {S F f d ds} (ready : Ready ρ x S F) (mem : f ∈ F)
      (adv : f < d) (cap : d ≤ ρ) (choice : greedy = true → F.head? = some f)
      (next : Run ρ x greedy (S+d) (raise F f d) ds) :
      Run ρ x greedy S F (d::ds)

theorem raise_sorted {F : List ℝ} (hF : Sorted F) (f d : ℝ) :
    Sorted (raise F f d) :=
  List.Pairwise.orderedInsert d (F.erase f) (hF.sublist List.erase_sublist)

theorem raise_head (f d : ℝ) (F : List ℝ) :
    raise (f::F) f d = ins d F := by
  simp [raise]

theorem raise_lower {a : ℝ} {F : List ℝ} (hF : ∀ f ∈ F, a ≤ f)
    {f d : ℝ} (hf : f ∈ F) (hd : f ≤ d) : ∀ v ∈ raise F f d, a ≤ v := by
  intro v hv
  have hh := (List.perm_orderedInsert (· ≤ ·) d (F.erase f)).subset hv
  rcases List.mem_cons.mp hh with hv | hv
  · exact hv ▸ (hF f hf).trans hd
  · exact hF v (List.erase_sublist.subset hv)

theorem raise_length {F : List ℝ} {f d : ℝ} (hf : f ∈ F) :
    (raise F f d).length = F.length := by
  unfold raise ins
  rw [List.orderedInsert_length]
  simpa [Nat.add_comm] using (List.perm_cons_erase hf).length_eq.symm

def countBelow (t : ℝ) (F : List ℝ) : ℕ := F.countP fun f => decide (f < t)

def Dom (G F : List ℝ) : Prop := ∀ t, countBelow t G ≤ countBelow t F

theorem countBelow_pos {t : ℝ} {F : List ℝ} :
    0 < countBelow t F ↔ ∃ f ∈ F, f < t := by
  simp [countBelow, List.countP_pos_iff]

theorem countBelow_eq_zero {t : ℝ} {F : List ℝ} :
    countBelow t F = 0 ↔ ∀ f ∈ F, t ≤ f := by
  simp [countBelow, List.countP_eq_zero, not_lt]

theorem countBelow_raise (t : ℝ) {F : List ℝ} {f d : ℝ}
    (hf : f ∈ F) :
    countBelow t (raise F f d) + (if f < t then 1 else 0) =
    countBelow t F + (if d < t then 1 else 0) := by
  unfold countBelow raise ins
  rw [(List.perm_orderedInsert (· ≤ ·) d (F.erase f)).countP_eq,
    (List.perm_cons_erase hf).countP_eq]
  simp only [List.countP_cons, decide_eq_true_eq]
  omega

theorem countBelow_raise_mono {F : List ℝ} {f d : ℝ}
    (hf : f ∈ F) (had : f < d) (t : ℝ) :
    countBelow t (raise F f d) ≤ countBelow t F := by
  have hh := countBelow_raise t (d := d) hf
  by_cases ht : d < t
  · simp [ht, had.trans ht] at hh
    omega
  · by_cases hf' : f < t <;> simp [ht, hf'] at hh <;> omega

theorem move_dom {F Z : List ℝ} {f g d : ℝ}
    (hD : Dom (g::Z) F) (hG : Sorted (g::Z)) (hf : f ∈ F)
    (had : f < d) (hg : g < d) :
    Dom (raise (g::Z) g d) (raise F f d) := by
  intro t
  have h0 := hD t
  have h1 := countBelow_raise t (d := d) hf
  have h2 := countBelow_raise t (d := d) (List.mem_cons_self (a := g) (l := Z))
  by_cases hd : d < t
  · simp [hd, had.trans hd, hg.trans hd] at h1 h2
    omega
  · by_cases hf' : f < t
    · by_cases hg' : g < t
      · simp [hd, hf', hg'] at h1 h2
        omega
      · have hz : countBelow t (g::Z) = 0 :=
          countBelow_eq_zero.mpr (fun z hz =>
            (not_lt.mp hg').trans (by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact le_rfl
              · exact List.rel_of_pairwise_cons hG hz))
        have hm := countBelow_raise_mono (List.mem_cons_self (a := g) (l := Z)) hg t
        omega
    · simp [hd, hf'] at h1
      have hm := countBelow_raise_mono (List.mem_cons_self (a := g) (l := Z)) hg t
      omega

theorem skip_dom {F Z : List ℝ} {f g d : ℝ}
    (hD : Dom (g::Z) F) (hG : Sorted (g::Z)) (hf : f ∈ F)
    (had : f < d) (hg : d ≤ g) :
    Dom (g::Z) (raise F f d) := by
  intro t
  have h0 := hD t
  have h1 := countBelow_raise t (d := d) hf
  by_cases hd : d < t
  · simp [hd, had.trans hd] at h1
    omega
  · have hz : countBelow t (g::Z) = 0 :=
        countBelow_eq_zero.mpr (fun z hz =>
          (not_lt.mp hd).trans (hg.trans (by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact le_rfl
            · exact List.rel_of_pairwise_cons hG hz)))
    omega

theorem replay_ready {ρ x S T : ℝ} {F G : List ℝ}
    (hx : 0 ≤ x) (hS : S ≤ T) (hD : Dom G F)
    (hF : Sorted F) (hR : Ready ρ x T F) :
    Ready ρ x S G := by
  intro g hgm hg
  cases F with
  | nil =>
      have hp := countBelow_pos.mpr ⟨g, hgm, lt_add_one g⟩
      have hl := hD (g+1)
      have hz : countBelow (g+1) [] = 0 := rfl
      rw [hz] at hl
      omega
  | cons f F =>
      have hfg : f ≤ g := by
        by_contra h
        have hp : 0 < countBelow f G := countBelow_pos.mpr ⟨g, hgm, lt_of_not_ge h⟩
        have hz : countBelow f (f::F) = 0 := countBelow_eq_zero.mpr (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact le_rfl
          · exact List.rel_of_pairwise_cons hF ht)
        have hl := hD f
        omega
      exact hS.trans ((hR f List.mem_cons_self (hfg.trans_lt hg)).trans
        (mul_le_mul_of_nonneg_left hfg hx))

/-- Replay an arbitrary frontier run using only smallest-frontier assignments,
omitting any excursion no longer useful. -/
theorem greedy_replay {ρ x T : ℝ} (hx : 0 ≤ x) {F ds : List ℝ}
    (h : Run ρ x false T F ds) (hF : Sorted F) (hFloor : ∀ f ∈ F, 1 ≤ f)
    {S : ℝ} {G : List ℝ} (hS : S ≤ T) (hG : Sorted G) (hD : Dom G F)
    (hCap : ∀ g ∈ G, g ≤ ρ) :
    ∃ qs, Run ρ x true S G qs := by
  induction h generalizing S G with
  | done hDone =>
      refine ⟨[], Run.done (fun g hg => ?_)⟩
      apply le_antisymm (hCap g hg)
      have hh := hD ρ
      have hz : countBelow ρ _ = 0 :=
        countBelow_eq_zero.mpr (fun f hf => (hDone f hf).ge)
      rw [hz] at hh
      exact countBelow_eq_zero.mp (Nat.eq_zero_of_le_zero hh) g hg
  | @step T F f d ds hR hf hfd hd _ hNext ih =>
      have hFn := raise_sorted hF f d
      have hfloorN := raise_lower hFloor hf hfd.le
      cases G with
      | nil => exact ⟨[], Run.done (by simp)⟩
      | cons g Z =>
          by_cases hg : g < d
          · have hGnext : ∀ v ∈ raise (g::Z) g d, v ≤ ρ := by
              intro v hv
              rw [raise_head] at hv
              have hh := (List.perm_orderedInsert (· ≤ ·) d Z).subset hv
              rcases List.mem_cons.mp hh with rfl | hv
              · exact hd
              · exact hCap v (List.mem_cons_of_mem _ hv)
            obtain ⟨qs,hq⟩ := ih hFn hfloorN (add_le_add_left hS d)
              (raise_sorted hG g d) (move_dom hD hG hf hfd hg) hGnext
            exact ⟨d::qs, Run.step (replay_ready hx hS hD hF hR)
              List.mem_cons_self hg hd (fun _ => rfl) hq⟩
          · have hd0 : 0 ≤ d := (zero_le_one.trans (hFloor f hf)).trans hfd.le
            exact ih hFn hfloorN (by linarith) hG
              (skip_dom hD hG hf hfd (not_lt.mp hg)) hCap

theorem ins_comm {F : List ℝ} (hF : Sorted F) (a b : ℝ) :
    ins a (ins b F) = ins b (ins a F) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.Pairwise.orderedInsert a _ (List.Pairwise.orderedInsert b _ hF)
  · exact List.Pairwise.orderedInsert b _ (List.Pairwise.orderedInsert a _ hF)
  · have h₁ := (List.perm_orderedInsert (· ≤ ·) a (ins b F)).trans
        ((List.perm_orderedInsert (· ≤ ·) b F).cons a)
    have h₂ := (List.perm_orderedInsert (· ≤ ·) b (ins a F)).trans
        ((List.perm_orderedInsert (· ≤ ·) a F).cons b)
    exact h₁.trans ((List.Perm.swap b a F).trans h₂.symm)

theorem ready_of_head {ρ x S g : ℝ} {F : List ℝ} (hx : 0 ≤ x)
    (hF : Sorted (g::F)) (h : g < ρ → S ≤ x*g) : Ready ρ x S (g::F) := by
  intro f hf hfρ
  have hh : g ≤ f := by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hF hf
  exact (h (hh.trans_lt hfρ)).trans (mul_le_mul_of_nonneg_left hh hx)

theorem ins_of_gt {a b : ℝ} (h : b < a) (F : List ℝ) :
    ins a (b::F) = b :: ins a F := by
  simp [ins, List.orderedInsert, not_le.mpr h]

/-- Removing an adjacent inversion of useful greedy excursions preserves
the intermediate least frontier, lowers the intermediate cost, and preserves
the state after the two excursions. -/
theorem swap_run {ρ x S L K : ℝ} (hx : 0 ≤ x) {F ds : List ℝ}
    (hF : Sorted F) (hKL : K<L) (h : Run ρ x true S F (L::K::ds)) :
    Run ρ x true S F (K::L::ds) := by
  cases h with
  | @step _ _ a _ _ hr ha haL hL hcg hn =>
      cases F with
      | nil => simp at ha
      | cons g W =>
          have he : g = a := by simpa using hcg rfl
          subst a
          rw [raise_head] at hn
          cases W with
          | nil =>
              have ht : ins L [] = [L] := rfl
              rw [ht] at hn
              cases hn with
              | @step _ _ f _ _ _ _ hfd _ hchoose _ =>
                  have he : L = f := by simpa using hchoose rfl
                  subst f
                  exact (hKL.asymm hfd).elim
          | cons b W =>
              have hbK : b<K := by
                by_contra hb
                have hKb : K≤b := le_of_not_gt hb
                have hnone : ∀ f ∈ ins L (b::W), K≤f := by
                  intro f hf
                  have ht := (List.perm_orderedInsert (· ≤ ·) L (b::W)).subset hf
                  rcases List.mem_cons.mp ht with rfl | ht
                  · exact hKL.le
                  · rcases List.mem_cons.mp ht with rfl | ht
                    · exact hKb
                    · exact hKb.trans (List.rel_of_pairwise_cons hF.of_cons ht)
                cases hn with
                | @step _ _ f _ _ _ hm had _ _ _ =>
                    exact (not_le.mpr had (hnone f hm))
              have hgb : g≤b := List.rel_of_pairwise_cons hF List.mem_cons_self
              rw [ins_of_gt (hbK.trans hKL)] at hn
              cases hn with
              | @step _ _ f _ _ hrk _ _ hK hcf hrest =>
                  have he : b = f := by simpa using hcf rfl
                  subst f
                  rw [raise_head] at hrest
                  have hW : Sorted W := hF.of_cons.of_cons
                  have hnew : Run ρ x true (S+K+L) (ins L (ins K W)) ds := by
                    rw [ins_comm hW L K, show S+K+L=S+L+K by ring]
                    exact hrest
                  refine Run.step hr List.mem_cons_self (hgb.trans_lt hbK)
                    hK (fun _ => rfl) ?_
                  rw [raise_head, ins_of_gt hbK]
                  refine Run.step ?_ List.mem_cons_self (hbK.trans hKL) hL (fun _ => rfl) ?_
                  · have hSK : Sorted (b::ins K W) := by
                      rw [←ins_of_gt hbK]
                      exact List.Pairwise.orderedInsert K _ hF.of_cons
                    exact ready_of_head hx hSK (fun h => (by linarith : S+K≤S+L).trans
                      (hrk b List.mem_cons_self h))
                  · rw [raise_head]
                    exact hnew

theorem insert_run {ρ x : ℝ} (hx : 0 ≤ x) {ds : List ℝ}
    {d S : ℝ} {F : List ℝ} (hF : Sorted F) (h : Run ρ x true S F (d::ds)) :
    Run ρ x true S F (ins d ds) := by
  induction ds generalizing S F with
  | nil => exact h
  | cons a ds ih =>
      by_cases hda : d ≤ a
      · rw [ins, List.orderedInsert_cons_of_le (· ≤ ·) ds hda]
        exact h
      · rw [ins_of_gt (not_le.mp hda)]
        have hh := swap_run hx hF (not_le.mp hda) h
        cases hh with
        | @step _ _ f _ _ hr hm hh hc hg hn =>
            exact Run.step hr hm hh hc hg (ih (raise_sorted hF f a) hn)

theorem sort_run {ρ x S : ℝ} (hx : 0 ≤ x) {F ds : List ℝ}
    (hF : Sorted F) (h : Run ρ x true S F ds) :
    Run ρ x true S F (ds.insertionSort (· ≤ ·)) := by
  induction h with
  | done h => exact Run.done h
  | @step S F f d ds hr hm ha hc hg hn ih =>
      exact insert_run hx hF (Run.step hr hm ha hc hg (ih (raise_sorted hF f d)))

theorem ins_at_end {d : ℝ} {F : List ℝ} (hF : Sorted F)
    (hd : ∀ f ∈ F, f≤d) : ins d F = F++[d] := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.Pairwise.orderedInsert d _ hF
  · exact List.pairwise_append.mpr ⟨hF, List.pairwise_singleton _ _,
      fun a ha b hb => (List.mem_singleton.mp hb) ▸ hd a ha⟩
  · exact (List.perm_orderedInsert (· ≤ ·) d F).trans
      (List.perm_append_comm (l₁ := [d]) (l₂ := F))

theorem run_bounds {ρ x S : ℝ} {F ds : List ℝ}
    (h : Run ρ x true S F ds) (hF : ∀ f ∈ F, 1≤f) :
    ∀ d ∈ ds, 1<d ∧ d≤ρ := by
  induction h with
  | done _ => simp
  | @step _ _ f d _ _ hf hfd hd _ _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(hF f hf).trans_lt hfd, hd⟩
      · exact ih (raise_lower hF hf hfd.le) e he

/-- After `j` sorted excursions, the queue of frontiers is obtained by appending
those depths to the initial queue and removing its first `j` entries. -/
theorem run_window {ρ x S : ℝ} {F ds : List ℝ}
    (hF : Sorted (F++ds)) (h : Run ρ x true S F ds) {j : ℕ} (hj : j≤ds.length) :
    Run ρ x true (S+(ds.take j).sum) ((F++ds.take j).drop j) (ds.drop j) := by
  induction j generalizing S F ds with
  | zero => simpa using h
  | succ j ih =>
      cases ds with
      | nil => simp at hj
      | cons d ds =>
          cases h with
          | @step _ _ f _ _ _ hm _ _ hg hn =>
              cases F with
              | nil => simp at hm
              | cons g Z =>
                  have he : g=f := by simpa using hg rfl
                  subst f
                  have hZd : Sorted (Z++(d::ds)) := hF.of_cons
                  obtain ⟨hZ, _, hz⟩ := List.pairwise_append.mp hZd
                  have hraise : raise (g::Z) g d = Z++[d] := by
                    rw [raise_head]
                    exact ins_at_end hZ (fun z hz' => hz z hz' d List.mem_cons_self)
                  rw [hraise] at hn
                  have hNew : Sorted ((Z++[d])++ds) := by
                    simpa [List.append_assoc] using hZd
                  have hh := ih hNew hn (Nat.le_of_succ_le_succ hj)
                  simpa [List.append_assoc, add_assoc] using hh

theorem window_head {m : ℕ} (hm : 0<m) (ds : List ℝ) {j : ℕ} (hj : j≤ds.length) :
    ((List.replicate m (1:ℝ)++ds.take j).drop j).head? =
      some ((List.replicate m (1:ℝ)++ds.take j)[j]'(by
        simp [Nat.min_eq_left hj]; omega)) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by
        simp [Nat.min_eq_left hj]; omega), List.getElem_drop]
  rfl

theorem ready_before_step {ρ x S f : ℝ} {F ds : List ℝ}
    (h : Run ρ x true S F ds) (hd : ds ≠ []) (hf : F.head? = some f) :
    f<ρ ∧ S≤x*f := by
  cases h with
  | done _ => contradiction
  | @step _ _ g _ _ hr hm hgd hc hh _ =>
      have he : g=f := Option.some.inj ((hh rfl).symm.trans hf)
      subst f
      exact ⟨hgd.trans_le hc, hr g hm (hgd.trans_le hc)⟩

theorem finished {ρ x S : ℝ} {F : List ℝ} (h : Run ρ x true S F []) :
    ∀ f ∈ F, f=ρ := by
  cases h with
  | done hf => exact hf

theorem head_mem {f : ℝ} {F : List ℝ} (hf : F.head? = some f) : f ∈ F := by
  obtain ⟨W, rfl⟩ := List.head?_eq_some_iff.mp hf
  exact List.mem_cons_self

theorem sum_take_eq_psum {ds : List ℝ} (a : ℕ → ℝ)
    (ha : ∀ i (hi : i<ds.length), ds[i]=a i) {j : ℕ} (hj : j≤ds.length) :
    (ds.take j).sum = psum a j := by
  induction j with
  | zero => simp [psum]
  | succ j ih =>
      rw [List.sum_take_succ ds j (by omega), psum_succ, ih (by omega), ha]

/-- Every sorted complete run yields exactly the inequalities of the resolvent
model. The first-visit and revisit frontiers are read out of the sliding queue. -/
theorem sorted_run_feasible {m : ℕ} (hm : 2≤m) {ρ x : ℝ} (hρ : 1<ρ)
    {ds : List ℝ} (hds : Sorted ds)
    (h : Run ρ x true 0 (List.replicate m 1) ds) :
    ∃ (n : ℕ) (a : Vec n), Feasible m ρ x a := by
  have hh : ∀ d ∈ ds, 1<d ∧ d≤ρ := run_bounds h (fun f hf =>
    le_of_eq (List.eq_of_mem_replicate hf).symm)
  have hAll : Sorted (List.replicate m (1:ℝ)++ds) :=
    List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      hds, fun a ha b hb => (List.eq_of_mem_replicate ha) ▸ (hh b hb).1.le⟩
  have hFinal : ∀ f ∈ (List.replicate m (1:ℝ)++ds).drop ds.length, f=ρ := by
    have hr := run_window hAll h (j := ds.length) le_rfl
    simp only [List.take_length, List.drop_length] at hr
    exact finished hr
  have hm' : m≤ds.length := by
    by_contra hh
    have hd : ds.length<m := lt_of_not_ge hh
    have hf := window_head (by omega : 0<m) ds (j := ds.length) le_rfl
    rw [List.getElem_append_left (by simpa using hd), List.getElem_replicate,
      List.take_length] at hf
    exact (ne_of_lt hρ) (hFinal 1 (head_mem hf))
  let n := ds.length-m
  have hnm : n+m=ds.length := Nat.sub_add_cancel hm'
  let a : Vec n := fun i => ds[i.val]'(by have := i.isLt; omega)
  have htail : ∀ j (hj : j<ds.length), n≤j → ds[j]=ρ := by
    intro j hj hnj
    let k := j-n
    let F := (List.replicate m (1:ℝ)++ds).drop ds.length
    have hk : k<F.length := by
      dsimp [F, k]
      simp only [List.length_drop, List.length_append, List.length_replicate]
      omega
    have hfk := hFinal F[k] (List.getElem_mem hk)
    rw [show F[k] = ds[j] by
      change ((List.replicate m (1:ℝ)++ds).drop ds.length)[k] = ds[j]
      rw [List.getElem_drop, List.getElem_append_right (by simpa using
        (show m≤ds.length+k by omega))]
      have he : ds.length+k-(List.replicate m (1:ℝ)).length=j := by
        simp [k]; omega
      congr 1] at hfk
    exact hfk
  have hpsum : ∀ j ≤ ds.length, (ds.take j).sum = psum (pad ρ a) j := by
    intro j hj
    apply sum_take_eq_psum _ ?_ hj
    intro i hi
    by_cases hn : i<n
    · simp [pad, hn, a]
    · simpa [pad, hn] using htail i hi (not_lt.mp hn)
  have hReady : ∀ j (hj : j<ds.length) (f : ℝ),
      (List.replicate m (1:ℝ)++ds.take j)[j]'(by
        simp [Nat.min_eq_left hj.le]; omega)=f →
        f<ρ ∧ psum (pad ρ a) j≤x*f := by
    intro j hj f he
    have hr := run_window hAll h hj.le
    have hdrop : ds.drop j ≠ [] := by
      intro hh
      have hh' : (ds.drop j).length=0 := by rw [hh]; rfl
      simp only [List.length_drop] at hh'
      omega
    have hhead := window_head (by omega : 0<m) ds hj.le
    rw [he] at hhead
    have hReady := ready_before_step hr hdrop hhead
    simpa [hpsum j hj.le] using hReady
  refine ⟨n,a,?_,?_,?_⟩
  · intro i
    have hi : i.val<ds.length := by have := i.isLt; omega
    exact ⟨(hh ds[i.val] (List.getElem_mem hi)).1.le,
      (hh ds[i.val] (List.getElem_mem hi)).2⟩
  · have hj : m-1<ds.length := by omega
    have hr := hReady (m-1) hj 1 (by
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate])
    simpa using hr.2
  · intro i
    have hi : i.val<n := i.isLt
    have hj : i.val+m<ds.length := by omega
    exact (hReady (i.val+m) hj (a i) (by
      rw [List.getElem_append_right (by simp), List.getElem_take]
      have he : i.val+m-(List.replicate m (1:ℝ)).length=i.val := by simp
      simp [a, he])).2

/-- Any admissible finite deterministic excursion schedule is bounded below
by the exact canonical model, without assuming cyclic order in advance. -/
theorem arbitrary_run_feasible {m : ℕ} (hm : 2≤m) {ρ x : ℝ} (hρ : 1<ρ)
    (hx : 0≤x) {ds : List ℝ} (h : Run ρ x false 0 (List.replicate m 1) ds) :
    ∃ (n : ℕ) (a : Vec n), Feasible m ρ x a := by
  have hF : Sorted (List.replicate m (1:ℝ)) :=
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hAll : ∀ f ∈ List.replicate m (1:ℝ), f = 1 :=
    fun f hf => List.eq_of_mem_replicate hf
  obtain ⟨qs, hq⟩ := greedy_replay hx h hF (fun f hf => (hAll f hf).ge)
    le_rfl hF (fun _ => le_rfl) (fun f hf => (hAll f hf).trans_le hρ.le)
  exact sorted_run_feasible hm hρ (List.pairwise_insertionSort _ _)
    (sort_run hx hF hq)

theorem run_start_le {ρ x T : ℝ} {F ds : List ℝ} {g : Bool}
    (h : Run ρ x g T F ds) {S : ℝ} (hS : S≤T) :
    Run ρ x g S F ds := by
  induction h generalizing S with
  | done h => exact Run.done h
  | @step T F f d ds hr hm ha hc hg hn ih =>
      exact Run.step (fun f hf hρ => hS.trans (hr f hf hρ)) hm ha hc hg
        (ih (add_le_add_left hS d))

theorem forget_greedy {ρ x S : ℝ} {F ds : List ℝ} (h : Run ρ x true S F ds) :
    Run ρ x false S F ds := by
  induction h with
  | done h => exact Run.done h
  | step hR hm ha hc _ _ ih => exact Run.step hR hm ha hc (by simp) ih

/-- Conditions for an ordered plan given by its queue windows. A non-useful
stopping-boundary duplicate can be omitted from such a plan. -/
def QueuePlan (ρ x S : ℝ) (F ds : List ℝ) : Prop :=
  (∀ f ∈ (F++ds).drop ds.length, f=ρ) ∧
  ∀ j < ds.length, Ready ρ x (S+(ds.take j).sum) ((F++ds.take j).drop j)

theorem run_of_queue_plan {ρ x S : ℝ} {F ds : List ℝ}
    (hn : F ≠ []) (hs : Sorted (F++ds)) (h : QueuePlan ρ x S F ds)
    (hd : ∀ d ∈ ds, 0≤d ∧ d≤ρ) :
    ∃ qs, Run ρ x true S F qs := by
  induction ds generalizing S F with
  | nil => exact ⟨[], Run.done (by simpa using h.1)⟩
  | cons d ds ih =>
      cases F with
      | nil => contradiction
      | cons g Z =>
          have hReady : Ready ρ x S (g::Z) := by simpa using h.2 0 (by simp)
          have hSorted : Sorted (Z++(d::ds)) := hs.of_cons
          obtain ⟨hZ,_,hZd⟩ := List.pairwise_append.mp hSorted
          have hg : g≤d := List.rel_of_pairwise_cons hs
            (List.mem_append.mpr (Or.inr List.mem_cons_self))
          have hEq : raise (g::Z) g d = Z++[d] := by
            rw [raise_head]
            exact ins_at_end hZ (fun z hz => hZd z hz d List.mem_cons_self)
          have hNew : Sorted ((Z++[d])++ds) := by simpa [List.append_assoc] using hSorted
          have hPlan : QueuePlan ρ x (S+d) (Z++[d]) ds := by
            refine ⟨?_,?_⟩
            · simpa [List.append_assoc] using h.1
            · intro j hj
              simpa [List.append_assoc, add_assoc] using h.2 (j+1) (by simpa using Nat.succ_lt_succ hj)
          obtain ⟨qs, hq⟩ := ih (by simp) hNew hPlan
            (fun v hv => hd v (List.mem_cons_of_mem _ hv))
          rw [←hEq] at hq
          rcases hg.lt_or_eq with hgd | rfl
          · exact ⟨d::qs, Run.step hReady List.mem_cons_self hgd
              (hd d List.mem_cons_self).2 (fun _ => rfl) hq⟩
          · have hSame : raise (g::Z) g g = g::Z := by
              rw [raise_head]
              apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
              · exact List.Pairwise.orderedInsert g _ hZ
              · exact hs.sublist (List.sublist_append_left _ _)
              · exact List.perm_orderedInsert (· ≤ ·) g Z
            rw [hSame] at hq
            exact ⟨qs, run_start_le hq (by have := (hd g List.mem_cons_self).1; linarith)⟩

theorem pad_sorted {n : ℕ} {ρ : ℝ} {a : Vec n} (ha : Monotone a)
    (hcap : ∀ i, a i≤ρ) : Monotone (pad ρ a) := by
  intro i j hij
  by_cases hj : j<n
  · have hi : i<n := hij.trans_lt hj
    simpa [pad, hi, hj] using ha (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
  · by_cases hi : i<n
    · simpa [pad, hi, hj] using hcap ⟨i,hi⟩
    · simp [pad, hi, hj]

/-- Every nondecreasing feasible padded vector is implementable as a finite
useful run. This includes shared thresholds, where a redundant cap is omitted. -/
theorem run_of_feasible {m n : ℕ} (hm : 2≤m) {ρ x : ℝ}
    (hρ : 1≤ρ) (hx : 0≤x) {a : Vec n} (ha : Feasible m ρ x a) (hMono : Monotone a) :
    ∃ ds, Run ρ x false 0 (List.replicate m 1) ds := by
  let ds := List.ofFn (fun j : Fin (n+m) => pad ρ a j.val)
  have hl : ds.length=n+m := List.length_ofFn
  have hd : ∀ j (hj : j<ds.length), ds[j]=pad ρ a j := fun j hj => List.getElem_ofFn hj
  have hb : ∀ j, 1≤pad ρ a j ∧ pad ρ a j≤ρ := by
    intro j
    by_cases hj : j<n
    · simpa [pad, hj] using ha.1 ⟨j,hj⟩
    · simp [pad, hj, hρ]
  have hMono' := pad_sorted hMono (fun i => (ha.1 i).2)
  have hSorted : Sorted (List.replicate m (1:ℝ)++ds) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_iff_getElem.mpr ?_, ?_⟩
    · intro i j hi hj hij
      rw [hd i hi, hd j hj]
      exact hMono' hij.le
    · intro z hz y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.eq_of_mem_replicate hz, hd]
      exact (hb j).1
  have hPlan : QueuePlan ρ x 0 (List.replicate m 1) ds := by
    refine ⟨?_,?_⟩
    · intro f hf
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hf
      rw [List.getElem_drop, List.getElem_append_right (by simp [hl]; omega), hd]
      have hcap : ¬ds.length+j-m<n := by rw [hl]; omega
      simp only [List.length_replicate, pad, dite_eq_right hcap]
    · intro j hj
      let F := (List.replicate m (1:ℝ)++ds.take j).drop j
      have hh := window_head (by omega : 0<m) ds hj.le
      have hF : Sorted F := hSorted.sublist ((List.drop_sublist j _).trans
        ((List.take_sublist j ds).append_left _))
      have hpsum : (ds.take j).sum = psum (pad ρ a) j := sum_take_eq_psum _ hd hj.le
      by_cases hjm : j<m
      · rw [List.getElem_append_left (by simpa using hjm), List.getElem_replicate] at hh
        obtain ⟨U,hU⟩ := List.head?_eq_some_iff.mp hh
        change F = _ at hU
        change Ready ρ x (0+(ds.take j).sum) F
        rw [hU, zero_add, hpsum]
        apply ready_of_head hx (hU ▸ hF)
        intro _
        rw [mul_one]
        exact (psum_le_psum (by omega) (fun i _ => zero_le_one.trans (hb i).1)).trans ha.2.1
      · have hmn : m≤j := not_lt.mp hjm
        have hn : j-m<n := by rw [hl] at hj; omega
        have hcheck : (List.replicate m (1:ℝ)++ds.take j)[j]'(by
          simp [Nat.min_eq_left hj.le]; omega)=a ⟨j-m,hn⟩ := by
          rw [List.getElem_append_right (by simpa using hmn), List.getElem_take, hd]
          simp [pad, hn]
        rw [hcheck] at hh
        obtain ⟨U,hU⟩ := List.head?_eq_some_iff.mp hh
        change F = _ at hU
        change Ready ρ x (0+(ds.take j).sum) F
        rw [hU, zero_add, hpsum]
        apply ready_of_head hx (hU ▸ hF)
        intro _
        simpa [Nat.sub_add_cancel hmn] using ha.2.2 ⟨j-m,hn⟩
  obtain ⟨qs,hq⟩ := run_of_queue_plan (by simp; omega) hSorted hPlan (fun y hy => by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
    rw [hd]
    exact ⟨zero_le_one.trans (hb j).1,(hb j).2⟩)
  exact ⟨qs,forget_greedy hq⟩

/-- Exact optimum over all finite normalized deterministic runs, with no
assumption on order in the comparison class. Here `x` is half the excess ratio. -/
theorem optimal_deterministic_runs {m : ℕ} (hm : 2≤m) {ρ : ℝ} (hρ : 1<ρ) :
    ∃ (n : ℕ) (x : ℝ) (hlo : eigVal hm (n+m-1)≤x),
      x<eigVal hm (n+m) ∧ T hm n≤ρ ∧ ρ<T hm (n+1) ∧
      R hm ((eigVal_lower_lt hm n).trans_le hlo)=ρ ∧
      (∃ ds, Run ρ x false 0 (List.replicate m 1) ds) ∧
      ∀ y ds, Run ρ y false 0 (List.replicate m 1) ds → x≤y := by
  obtain ⟨n,x,hlo,hhi,hT,hTnext,hR,hF,hOpt⟩ := optimal_capped_schedule hm hρ.le
  let hx := (eigVal_lower_lt hm n).trans_le hlo
  have hx0 : 0≤x := psum_nonneg (fun _ _ => by
    unfold pad
    split
    · exact zero_le_one.trans (hF.1 _).1
    · exact zero_le_one.trans hρ.le) |>.trans hF.2.1
  refine ⟨n,x,hlo,hhi,hT,hTnext,hR,run_of_feasible hm hρ.le hx0 hF ?_,?_⟩
  · exact fun i j hij => mul_le_mul_of_nonneg_left (candidate_monotone hm hx hij)
      (zero_le_one.trans hρ.le)
  · intro y ds h
    have hy : 0≤y := by
      cases h with
      | done h =>
          have hbad := h 1 (List.mem_replicate.mpr ⟨by omega,rfl⟩)
          linarith
      | step hR _ _ _ _ _ =>
          have hy := hR 1 (List.mem_replicate.mpr ⟨by omega,rfl⟩) hρ
          simpa using hy
    obtain ⟨k,b,hb⟩ := arbitrary_run_feasible hm hρ hy h
    exact hOpt k y b hb

#print axioms greedy_replay
#print axioms sort_run
#print axioms arbitrary_run_feasible
#print axioms optimal_deterministic_runs

end
end Frontiers
end BoundedRay
