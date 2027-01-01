import bath_shock

/-! Local translation identities for the heated packet. On paths remaining
in the water, the relaxation coefficient is common to every translate.
No spatial differentiability of the solution is used here. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {d : Release.Branch} {β r t : ℝ} {u : Flow} {A : ℝ → ℝ} {w x : Fin 6 → ℝ}

theorem weighted_paths (h : PacketRun d β A u) (j : Idx)
    (ht : t ∈ slab) (y : Fin 6 → ℝ) (hy : ∀ i, y i ∈ Icc t 1)
    (hp : (∑ i, w i * packet j (y i-t)) = 0)
    (hf : ∀ s ∈ Icc 0 t,
      |∑ i, w i * drive β A packet u j s (y i-t+s)| ≤ r) :
    |∑ i, w i * u j t (y i)| ≤ t*r := by
  have ht₀ : (0:ℝ) ∈ slab := ⟨le_rfl,zero_le_one⟩
  have ht₁ : 0+t ≤ 1 := by simpa using ht.2
  have hx (i : Fin 6) : y i-t ∈ slab :=
    ⟨sub_nonneg.mpr (hy i).1,(sub_le_self _ ht.1).trans (hy i).2⟩
  have hj (i : Fin 6) : y i-t+t ≤ 1 := by simpa using (hy i).2
  let F (i : Fin 6) (s : ℝ) := w i * drive β A packet u j (0+s) (y i-t+s)
  have he (i : Fin 6) : (∫ s in (0:ℝ)..t, F i s) =
      w i * u j t (y i) - w i * packet j (y i-t) := by
    unfold F
    rw [intervalIntegral.integral_const_mul,← (run_system h).along j 0 ht₀ (y i-t)
      (hx i) t ht ht₁ (hj i),zero_add,sub_add_cancel,h.initial j _ (hx i),mul_sub]
  have hi (i : Fin 6) : IntervalIntegrable (F i) volume 0 t :=
    ((ray_slice ((run_system h).cont j) ht₀ (hx i) ht₁ (hj i)).intervalIntegrable_of_Icc
      (μ := volume) ht.1).const_mul _
  have hs : IntervalIntegrable (fun s => ∑ i, F i s) volume 0 t := by
    simpa only [← Finset.sum_apply] using
      (IntervalIntegrable.sum (f := F) Finset.univ (fun i _ => hi i))
  have hb := integral_error ht.1 hs (intervalIntegrable_const (c := (0:ℝ))) (e := r)
    (fun s hst => by simpa only [F,zero_add,sub_zero] using hf s hst)
  rw [intervalIntegral.integral_finset_sum (f := F) (fun i _ => hi i)] at hb
  simpa only [he,Finset.sum_sub_distrib,hp,intervalIntegral.integral_zero,sub_zero] using hb

def WeightedCone (u : Flow) (w x : Fin 6 → ℝ) (r : ℝ) : Prop :=
  ∀ t ∈ slab, ∀ a : ℝ, (∀ i, x i+a ∈ Icc t (1-t)) →
    |∑ i, w i * u 2 t (x i+a)| ≤ r ∧ |∑ i, w i * u 3 t (1-(x i+a))| ≤ r

theorem weighted_drives (hβ : β ∈ slab) (hw : WeightedCone u w x r)
    (ht : t ∈ slab) (a : ℝ) (ha : ∀ i, x i+a ∈ Icc t (1-t)) :
    |∑ i, w i * drive β A packet u 2 t (x i+a)| ≤ r/8 ∧
    |∑ i, w i * drive β A packet u 3 t (1-(x i+a))| ≤ r/8 := by
  obtain ⟨hp,hq⟩ := hw _ ht _ ha
  have hb {p q : ℝ} (hl : |p| ≤ r) (hr : |q| ≤ r) :
      |rateK β A packet u t * (p-q)| ≤ r/8 := by
    rw [abs_mul,abs_of_nonneg (le_trans (by norm_num) (rate_window hβ A packet u t).1)]
    have hd := (abs_sub _ _).trans (add_le_add hl hr)
    linarith only [mul_le_mul (rate_window hβ A packet u t).2 hd
      (abs_nonneg _) (by norm_num)]
  have hs (p q : Fin 6 → ℝ) :
      (∑ i, w i * (rateK β A packet u t * (p i-q i))) =
        rateK β A packet u t * ((∑ i, w i * p i)-(∑ i, w i * q i)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp only [drive,source,show flipRay 2 = 3 from rfl,show flipRay 3 = 2 from rfl,
    sub_sub_cancel]
  rw [hs (fun i => u 3 t (1-(x i+a))) (fun i => u 2 t (x i+a)),
    hs (fun i => u 2 t (x i+a)) (fun i => u 3 t (1-(x i+a)))]
  exact ⟨hb hq hp,hb hp hq⟩

theorem weighted_iterate (hβ : β ∈ slab) (h : PacketRun d β A u)
    (hp : ∀ a : ℝ, (∑ i, w i * pulse (x i + a)) = 0) (n : ℕ) :
    WeightedCone u w x ((∑ i, |w i|)*(1/2)^n) := by
  induction n with
  | zero =>
    intro t ht a ha
    have hu := solution_bound (mix_range d) hβ (packet_fits _) h
    have hd (j : Idx) (y : Fin 6 → ℝ) (hy : ∀ i, y i ∈ slab) :
        |∑ i, w i * u j t (y i)| ≤ (∑ i, |w i|)*(1/2)^0 := by
      rw [pow_zero,mul_one]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu j t ht _ (hy i))
    exact ⟨hd 2 (fun i => x i+a) (fun i =>
      ⟨ht.1.trans (ha i).1,(ha i).2.trans (sub_le_self _ ht.1)⟩),
      hd 3 (fun i => 1-(x i+a)) (fun i => by
        dsimp only; constructor <;> linarith only [(ha i).1,(ha i).2,ht.1])⟩
  | succ n ih =>
    intro t ht a ha
    let M := (∑ i, |w i|)*(1/2:ℝ)^n
    have hm : 0 ≤ M := by unfold M; positivity
    have hb : t*(M/8) ≤ (∑ i, |w i|)*(1/2)^(n+1) := by
      rw [pow_succ,← mul_assoc]
      change t*(M/8) ≤ M*(1/2)
      linarith only [hm,mul_le_of_le_one_left (show 0 ≤ M/8 by positivity) ht.2]
    have hs {s : ℝ} (h : s ∈ Icc 0 t) : s ∈ slab := ⟨h.1,h.2.trans ht.2⟩
    constructor
    · apply le_trans _ hb
      apply weighted_paths h 2 ht (fun i => x i+a)
        (fun i => ⟨(ha i).1,(ha i).2.trans (sub_le_self _ ht.1)⟩)
      · change (∑ i, w i * pulse (x i+a-t)) = 0
        simpa only [← add_sub_assoc] using hp (a-t)
      · intro s hst
        have hd := (weighted_drives (A := A) hβ ih (hs hst) (a-t+s)
          (fun i => by constructor <;> linarith only [(ha i).1,(ha i).2,hst.2])).1
        simpa only [← add_assoc,← add_sub_assoc] using hd
    · apply le_trans _ hb
      apply weighted_paths h 3 ht (fun i => 1-(x i+a))
        (fun i => by dsimp only; constructor <;> linarith only [(ha i).1,(ha i).2,ht.1])
      · change (∑ i, w i * pulse (1-(x i+a)-t)) = 0
        have he (i : Fin 6) : pulse (1-(x i+a)-t) = pulse (x i+(a+t)) := by
          unfold pulse
          ring
        simp only [he,hp]
      · intro s hst
        have hd := (weighted_drives (A := A) hβ ih (hs hst) (a+t-s)
          (fun i => by constructor <;> linarith only [(ha i).1,(ha i).2,hst.2])).2
        have he (i : Fin 6) : 1-(x i+(a+t-s)) = 1-(x i+a)-t+s := by ring
        simpa only [he] using hd

theorem water_linear (hβ : β ∈ slab) (h : PacketRun d β A u) (w x : Fin 6 → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0.87:ℝ) 0.925)
    (hp : ∀ a : ℝ, (∑ i, w i * pulse (x i + a)) = 0) :
    (∑ i, w i * waterV u (1/16) (x i)) = 0 := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (∑ i, |w i|)
  rw [mul_zero] at hl
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto' hl (fun n => ?_)
  obtain ⟨ha,hb⟩ := weighted_iterate hβ h hp n (1/16) (by norm_num [slab]) 0
    (fun i => by constructor <;> linarith only [(hx i).1,(hx i).2])
  simp only [add_zero] at ha hb
  simp only [waterV,speed,← mul_div_assoc,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_div]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.weighted_paths
#print axioms Kasumi.Bath.weighted_drives
#print axioms Kasumi.Bath.weighted_iterate
#print axioms Kasumi.Bath.water_linear
