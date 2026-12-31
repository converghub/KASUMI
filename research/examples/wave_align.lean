import wave_volume
import wave_fields

/-! WP 53. A physical velocity minimizes the volume of incorrect binary decisions even among arbitrary measurable classifications. At zero laboratory Mach number the best strength is the harmonic mean. -/
noncomputable section

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

/-- Inverse of the signed area. The range of the forward map is (-1,1). -/
def recoverSpeed {K : Type*} [Field K] [LinearOrder K] (y : K) :=
  if y < -1/2 then -(1/(2*(1+y))) else
    if 1/2 < y then 1/(2*(1-y)) else 2*y

theorem ramp_range (h : 0 ≤ s) : ramp s ∈ Ico 0 1 := by
  unfold ramp
  split_ifs with i
  · exact ⟨by linarith,by linarith⟩
  have g : 0 < 2*s := by linarith
  have k := (div_lt_iff₀ g).mpr (show (1:ℝ) < 1*(2*s) by linarith)
  exact ⟨by linarith,sub_lt_self _ (one_div_pos.mpr g)⟩

theorem area_small (s : ℝ) (h : s ∈ Icc (-1:ℝ) 1) : area s = s/2 := by
  unfold area ramp
  split_ifs <;> linarith [h.1,h.2]

theorem area_range (s : ℝ) : area s ∈ Ioo (-1:ℝ) 1 := by
  rw [area]
  split_ifs with h
  · obtain ⟨a,b⟩ := ramp_range h
    exact ⟨by linarith,b⟩
  obtain ⟨a,b⟩ := ramp_range (s := -s) (by linarith)
  exact ⟨by linarith,by linarith⟩

theorem inverse_left (s : ℝ) : recoverSpeed (area s) = s := by
  rcases lt_or_ge s (-1) with i|i
  · have n : 0 < 2*(-s) := by linarith
    have k := (div_lt_iff₀ n).mpr (show (1:ℝ) < (1/2)*(2*(-s)) by linarith)
    rw [area,if_neg (by linarith : ¬ 0 ≤ s),ramp,if_neg (by linarith : ¬ -s ≤ 1),
      recoverSpeed,if_pos (by linarith)]
    have e : 1+ -(1-1/(2*(-s))) = 1/(2*(-s)) := by ring
    rw [e]
    field_simp
  rcases lt_or_ge 1 s with j|j
  · have n : 0 < 2*s := by linarith
    have k := (div_lt_iff₀ n).mpr (show (1:ℝ) < (1/2)*(2*s) by linarith)
    rw [area,if_pos (by linarith : 0 ≤ s),ramp,if_neg (by linarith : ¬ s ≤ 1),
      recoverSpeed,if_neg (by linarith),if_pos (by linarith),sub_sub_cancel]
    field_simp
  rw [area_small _ ⟨i,j⟩,recoverSpeed,if_neg (by linarith),if_neg (by linarith)]
  ring

theorem area_strict : StrictMono (area (K := ℝ)) :=
  area_mono.strictMono_of_injective (Function.LeftInverse.injective inverse_left)

theorem inverse_right (h : s ∈ Ioo (-1:ℝ) 1) : area (recoverSpeed s) = s := by
  rw [recoverSpeed]
  split_ifs with i j
  · have h₀ : 0 < 2*(1+s) := by linarith [h.1]
    have g := (lt_div_iff₀ h₀).mpr (show (1:ℝ)*(2*(1+s)) < 1 by linarith)
    rw [area,if_neg (by linarith),neg_neg,ramp,if_neg (by linarith)]
    field_simp
  · have h₀ : 0 < 2*(1-s) := by linarith [h.2]
    have g := (lt_div_iff₀ h₀).mpr (show (1:ℝ)*(2*(1-s)) < 1 by linarith)
    rw [area,if_pos (by linarith),ramp,if_neg (by linarith)]
    field_simp
  rw [area_small _ ⟨by linarith,by linarith⟩]
  ring

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

def target {K : Type*} [Field K] [LinearOrder K] (M l u : K) :=
  (area (M-l) + area (M-u))/2

def align {K : Type*} [Field K] [LinearOrder K] (M l u : K) :=
  M - recoverSpeed (target M l u)

def optimal {K : Type*} [Field K] [LinearOrder K] (M l u R : K) :=
  (area (M-l)-area (M-u))/2*R^2*(2*R)^2

theorem target_range (M l u : ℝ) : target M l u ∈ Ioo (-1:ℝ) 1 := by
  have h := area_range (M-l)
  have i := area_range (M-u)
  unfold target
  exact ⟨by linarith [h.1,i.1],by linarith [h.2,i.2]⟩

theorem aligned_area (M l u : ℝ) : area (M-align M l u) = target M l u := by
  rw [align,sub_sub_cancel,inverse_right (target_range M l u)]

theorem aligned_interval (M : ℝ) (h : l ≤ u) : align M l u ∈ Icc l u := by
  have j := area_mono (sub_le_sub_left h M)
  have e := aligned_area M l u
  unfold target at e
  have h₀ := area_strict.le_iff_le.mp (show area (M-u) ≤ area (M-align M l u) by linarith)
  have h₁ := area_strict.le_iff_le.mp (show area (M-align M l u) ≤ area (M-l) by linarith)
  exact ⟨by linarith,by linarith⟩

theorem aligned_interior (M : ℝ) (h : l < u) : align M l u ∈ Ioo l u := by
  have j := area_strict (sub_lt_sub_left h M)
  have e := aligned_area M l u
  unfold target at e
  have h₀ := area_strict.lt_iff_lt.mp (show area (M-u) < area (M-align M l u) by linarith)
  have h₁ := area_strict.lt_iff_lt.mp (show area (M-align M l u) < area (M-l) by linarith)
  exact ⟨by linarith,by linarith⟩

theorem aligned_admissible (M : ℝ) (hl : 1 ≤ l) (h : l ≤ u) (hu : 1 < u) :
    1 < align M l u := by
  rcases h.eq_or_lt with i|i
  · exact (hu.trans_eq i.symm).trans_le (aligned_interval M h).1
  exact hl.trans_lt (aligned_interior M i).1

theorem aligned_cost (M : ℝ) (h : x ∈ Icc l u) (hR : 0 ≤ R) :
    volume.real (sweep (box R) (M-x) (M-align M l u)) ≤ optimal M l u R := by
  rw [Measure.real,sweep_volume_abs hR,ENNReal.toReal_ofReal (by positivity),aligned_area,target,optimal]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hl := area_mono (sub_le_sub_left h.1 M)
  have hu := area_mono (sub_le_sub_left h.2 M)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cast_speed (s : ℚ) : ((recoverSpeed s : ℚ) : ℝ) = recoverSpeed (s:ℝ) := by
  have p : ((s:ℝ) < -1/2) ↔ (s < -1/2) := by
    simpa using (Rat.cast_lt (K := ℝ) (p := s) (q := -1/2))
  have q : ((1:ℝ)/2 < s) ↔ ((1:ℚ)/2 < s) := by
    simpa using (Rat.cast_lt (K := ℝ) (p := 1/2) (q := s))
  simp only [recoverSpeed,p,q]
  split_ifs <;> simp

theorem cast_align (M l u : ℚ) :
    ((align M l u : ℚ) : ℝ) = align (M:ℝ) l u := by
  simp [align,target,cast_speed,cast_area]

theorem cast_optimal (M l u R : ℚ) :
    ((optimal M l u R : ℚ) : ℝ) = optimal (M:ℝ) l u R := by
  simp [optimal,cast_area]

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

open Impact.Atlas
open scoped symmDiff

def before (M x : ℝ) := Validation.Moving.lower (Shock.plane (M-x))

/-- Loss of any binary prediction, counted only in the forward observation box. -/
def loss (R M x : ℝ) (U : Set X) := (volume.restrict (box R)).real (before M x ∆ U)

def Works (R M : ℝ) (S : Set ℝ) (d : ℝ) (U : Set X) := ∀ x ∈ S, loss R M x U ≤ d

theorem before_measurable (M x : ℝ) : MeasurableSet (before M x) := lower_meas _

theorem loss_exact (hR : 0 ≤ R) (M x c : ℝ) :
    loss R M x (before M c) = |area (M-c)-area (M-x)| *R^2*(2*R)^2 := by
  change (volume.restrict (box R) (changed (Shock.plane (M-x)) (Shock.plane (M-c)))).toReal = _
  rw [Measure.restrict_apply' (measurable_box R)]
  change (volume (sweep (box R) (M-x) (M-c))).toReal = _
  rw [sweep_volume_abs hR,
    ENNReal.toReal_ofReal (by positivity)]

theorem triangle (hR : 0 ≤ R) (M x y : ℝ) (U : Set X) :
    loss R M x (before M y) ≤ loss R M x U + loss R M y U := by
  have hl : (volume.restrict (box R)) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ,volume_box hR]
    exact ENNReal.ofReal_ne_top
  rw [loss,loss,loss,symmDiff_comm (before M y) U]
  exact (measureReal_mono (symmDiff_triangle _ _ _)
    (ne_top_of_le_ne_top hl (measure_mono (subset_univ _)))).trans (measureReal_union_le _ _)

theorem extends_to_closure {S : Set ℝ} {U : Set X} {d : ℝ}
    (hR : 0 ≤ R) (h : Works R M S d U) {z : ℝ} (hz : z ∈ closure S) :
    loss R M z U ≤ d := by
  have A := area_continuous
  let F := fun x => |area (M-x)-area (M-z)| *R^2*(2*R)^2+d
  have hf : Continuous F := by unfold F; fun_prop
  have j : S ⊆ {x | loss R M z U ≤ F x} := by
    intro x hx
    have sub : before M z ∆ U ⊆ (before M z ∆ before M x) ∪ (before M x ∆ U) :=
      symmDiff_triangle _ _ _
    have hl : (volume.restrict (box R)) univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ,volume_box hR]
      exact ENNReal.ofReal_ne_top
    have m : loss R M z U ≤ loss R M z (before M x)+loss R M x U :=
      (measureReal_mono sub (ne_top_of_le_ne_top hl
        (measure_mono (subset_univ _)))).trans (measureReal_union_le _ _)
    rw [loss_exact hR] at m
    exact m.trans (add_le_add le_rfl (h _ hx))
  have q : loss R M z U ≤ F z := closure_minimal j (isClosed_le continuous_const hf) hz
  simpa [F] using q

theorem lower_cost {S : Set ℝ} {U : Set X} {d : ℝ} (hR : 0 ≤ R) (hl : l ∈ closure S)
    (hu : u ∈ closure S) (h : Works R M S d U) : optimal M l u R ≤ d := by
  have a := extends_to_closure hR h hl
  have b := extends_to_closure hR h hu
  have k := (triangle hR M u l U).trans (add_le_add b a)
  rw [loss_exact hR] at k
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self (area (M-l)-area (M-u))) (sq_nonneg R)) (sq_nonneg (2*R))
  unfold optimal
  linarith

theorem reaches {S : Set ℝ} (hR : 0 ≤ R) (h : S ⊆ Icc l u) (M : ℝ) :
    Works R M S (optimal M l u R) (before M (align M l u)) := by
  intro x hx
  rw [loss,Measure.real,Measure.restrict_apply' (measurable_box R)]
  exact aligned_cost M (h hx) hR

theorem optimum {S : Set ℝ} (hR : 0 ≤ R) (hl : l ∈ closure S)
    (hu : u ∈ closure S) (h : S ⊆ Icc l u) (M d : ℝ) :
    (∃ U, MeasurableSet U ∧ Works R M S d U) ↔ optimal M l u R ≤ d :=
  ⟨fun ⟨_,_,k⟩ => lower_cost hR hl hu k,fun g =>
    ⟨_,before_measurable _ _,fun _ hx => (reaches hR h M _ hx).trans g⟩⟩

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

theorem aligned_unique {S : Set ℝ} (hR : 0 < R) (hl : l ∈ closure S) (hu : u ∈ closure S)
    (h : S ⊆ Icc l u) (M c : ℝ) :
    Works R M S (optimal M l u R) (before M c) ↔ c = align M l u := by
  refine ⟨fun k => ?_,by rintro rfl; exact reaches hR.le h M⟩
  have inner (z : ℝ) (hz : z ∈ closure S) :
      |area (M-c)-area (M-z)| ≤ (area (M-l)-area (M-u))/2 := by
    have g := extends_to_closure hR.le k hz
    rw [loss_exact hR.le,optimal] at g
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right g (by positivity)) (by positivity)
  have eq : area (M-c) = area (M-align M l u) := by
    rw [aligned_area,target]
    linarith [(abs_le.mp (inner l hl)).1,(abs_le.mp (inner u hu)).2]
  linarith [area_strict.injective eq]

theorem optimal_for {S : Set ℝ} (hR : 0 ≤ R) (M z : ℝ) (h : l ≤ u) (g : closure S = Icc l u) :
    Works R M S (optimal M l u R) (before M (align M l u)) ∧
    ((∃ U, MeasurableSet U ∧ Works R M S z U) ↔ optimal M l u R ≤ z) ∧
    (0 < R → ∀ c, Works R M S (optimal M l u R) (before M c) ↔ c = align M l u) := by
  have j : l ∈ closure S := by rw [g]; exact left_mem_Icc.mpr h
  have k : u ∈ closure S := by rw [g]; exact right_mem_Icc.mpr h
  have sub : S ⊆ Icc l u := g ▸ subset_closure
  exact ⟨reaches hR sub M,optimum hR j k sub M z,fun hv => aligned_unique hv j k sub M⟩

variable {α β d e : ℝ}

/-- Both sensing coefficients and readings can vary in intervals.
The lower endpoint of the strength interval can be sonic. -/
theorem data (ha : 0 ≤ α) (hb : α ≤ β) (hd : d ≤ e) (he : 1/2 < e)
    (hR : 0 ≤ R) (M z : ℝ) :
    let l := recover β d
    let u := recover α e
    let S := candidates α β d e
    align M l u ∈ S ∧ Works R M S (optimal M l u R) (before M (align M l u)) ∧
    ((∃ U, MeasurableSet U ∧ Works R M S z U) ↔ optimal M l u R ≤ z) ∧
    (0 < R → ∀ c, Works R M S (optimal M l u R) (before M c) ↔ c = align M l u) := by
  intro l u S
  have h := corner_order ha hb hd he
  exact ⟨(corners ha hb hd he).mpr ⟨aligned_admissible M (recover_clipped (ha.trans hb) d).1 h
      (recover_spec ha he).1,aligned_interval M h⟩,optimal_for hR M z h (closed_range ha hb hd he)⟩

theorem admissible_alignment (M : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    align M (start c r) (c+r) ∈ interval c r := by
  have h := (interval_ends hc hr).1.trans (interval_ends hc hr).2
  have g := aligned_interval M h
  rw [interval,Real.closedBall_eq_Icc]
  exact ⟨aligned_admissible M (le_max_left _ _) h (hc.trans_le (le_add_of_nonneg_right hr)),
    (le_max_right _ _).trans g.1,g.2⟩

theorem interval_closure (hc : 1 < c) (hr : 0 ≤ r) :
    closure (interval c r) = Icc (start c r) (c+r) := by
  refine Set.Subset.antisymm (closure_minimal (fun _ => interval_contains) isClosed_Icc) ?_
  by_cases h : r = 0
  · subst r
    simp only [interval,start,sub_zero,add_zero,max_eq_right hc.le,Real.closedBall_eq_Icc]
    exact fun _ hx => subset_closure ⟨hc.trans_le hx.1,hx⟩
  have hg := lt_of_le_of_lt (interval_ends hc hr).1
    (lt_add_of_pos_right _ (lt_of_le_of_ne hr (Ne.symm h)))
  rw [← closure_Ioo hg.ne]
  apply closure_mono
  intro x hx
  rw [interval,Real.closedBall_eq_Icc]
  exact ⟨(le_max_left _ _).trans_lt hx.1,(le_max_right _ _).trans hx.1.le,hx.2.le⟩

theorem centered (hR : 0 ≤ R) (M z : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    let S := interval c r
    let l := start c r
    let u := c+r
    let v := align M l u
    v ∈ S ∧ Works R M S (optimal M l u R) (before M v) ∧
    ((∃ U, MeasurableSet U ∧ Works R M S z U) ↔ optimal M l u R ≤ z) ∧
    (0 < R → ∀ w, Works R M S (optimal M l u R) (before M w) ↔ w = v) :=
  ⟨admissible_alignment M hc hr,optimal_for hR M z ((interval_ends hc hr).1.trans
    (interval_ends hc hr).2) (interval_closure hc hr)⟩

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

theorem upstream (h : 1 < s) : area (0-s) = -1+1/(2*s) := by
  rw [area,if_neg (by linarith),neg_sub,sub_zero,ramp,if_neg (not_le.mpr h)]
  ring

theorem harmonic (hl : 1 < l) (hu : l ≤ u) :
    align 0 l u = 2*l*u/(l+u) := by
  let w := 2*l*u/(l+u)
  have hp : 0 < l := by linarith
  have hq : 0 < u := by linarith
  have k : l ≤ w := (le_div_iff₀ (by positivity : 0 < l+u)).mpr (by nlinarith)
  have e : area (0-w) = area (0-align 0 l u) := by
    rw [aligned_area,target,upstream (hl.trans_le k),upstream hl,upstream (hl.trans_le hu)]
    unfold w
    field_simp
    ring
  exact (sub_right_inj.mp (area_strict.injective e)).symm

theorem harmonic_loss (hl : 1 < l) (hu : l ≤ u) (R : ℝ) :
    optimal 0 l u R = (u-l)/(l*u)*R^4 := by
  have hp : 0 < l := by linarith
  have hq : 0 < u := by linarith
  rw [optimal,upstream hl,upstream (hl.trans_le hu)]
  field_simp
  ring

theorem midpoint_loss (hl : 1 < l) (hu : l ≤ u) (hR : 0 ≤ R) :
    loss R 0 l (before 0 ((l+u)/2)) = 2*u/(l+u)*optimal 0 l u R := by
  have hp : 0 < l := by linarith
  have hq : 0 < u := by linarith
  have hc : l ≤ (l+u)/2 := by linarith
  rw [loss_exact hR,abs_of_nonpos (sub_nonpos.mpr (area_mono (sub_le_sub_left hc 0))),
    upstream (hl.trans_le hc),upstream hl,harmonic_loss hl hu]
  field_simp
  ring

theorem center_ratio (hl : 1 < l) (hu : l ≤ u) (hR : 0 ≤ R) (d : ℝ) :
    Works R 0 (Icc l u) d (before 0 ((l+u)/2)) ↔ 2*u/(l+u)*optimal 0 l u R ≤ d := by
  rw [← midpoint_loss hl hu hR]
  refine ⟨fun k => k l ⟨le_rfl,hu⟩,?_⟩
  intro k x hx
  refine le_trans ?_ k
  have h₀ := area_mono (sub_le_sub_left (show l ≤ (l+u)/2 by linarith) 0)
  rw [loss_exact hR,loss_exact hR,abs_of_nonpos (sub_nonpos.mpr h₀)]
  have hp : 0 < l := by linarith
  have hq : 0 < u := by linarith
  have h₂ : align 0 l u ≤ (l+u)/2 := by
    rw [harmonic hl hu,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (l-u)]
  have h₃ := area_mono (sub_le_sub_left h₂ 0)
  rw [aligned_area,target] at h₃
  have h₄ := area_mono (sub_le_sub_left hx.1 0)
  have h₅ := area_mono (sub_le_sub_left hx.2 0)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith,by linarith⟩) (sq_nonneg _)) (sq_nonneg _)

open Filter Topology

theorem factor_limit (l : ℝ) :
    Filter.Tendsto (fun u : ℝ => 2*u/(l+u)) Filter.atTop (𝓝 2) := by
  have h : Filter.Tendsto (fun u : ℝ => l/u+1) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := l)).div_atTop (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop)
      |>.add_const 1
  have j := (tendsto_const_nhds (x := (2:ℝ))).div h (by norm_num)
  rw [div_one] at j
  apply j.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with u hu
  simp only [Pi.div_apply]
  rw [div_add_one hu.ne',div_div_eq_mul_div]

theorem example_cost :
    align (0:ℚ) 2 4 = 8/3 ∧ optimal (0:ℚ) 2 4 1 = 1/4 ∧ total (0:ℚ) 3 1 1 = 1/3 := by
  norm_num [align,recoverSpeed,optimal,total,reach,start,target,area,ramp,max_def]

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

open scoped symmDiff

/-- The interface itself is assigned to the upstream half. -/
def region (p : Active.Mixed) := (p.geo.cell true)ᶜ

theorem upstream_region {δ : ℝ} (hx : 1 < x)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) : region p = before M x := by
  ext z
  rw [region,hp.rows.geometry]
  change ¬ 0 < (1:ℝ)*(z 1-(M-(wave x).Q)*z 0) ↔ z 1-(M-x)*z 0 ≤ 0
  rw [one_mul,wave_Q hx,not_lt]

def fits (M Y Z b a α β d e : ℝ) (p : Active.Mixed) :=
  ∃ x δ, 1 < x ∧ Onset.Closed (wave x) M Y Z b a δ p ∧
    ∃ k ∈ Icc α β, signal k p ∈ Icc d e

def protects (M Y Z b a α β d e R z : ℝ) (U : Set X) :=
  ∀ p, fits M Y Z b a α β d e p → (volume.restrict (box R)).real (region p ∆ U) ≤ z

variable {α β d e z : ℝ}

theorem fits_field (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hx : x ∈ candidates α β d e) : fits M Y Z b a α β d e (field M Y Z b a x) := by
  obtain ⟨h,k,hk,g⟩ := hx
  have p := canonical M Y Z hb ha h
  exact ⟨x,1/8,h,p.2,k,hk,by rwa [measured M Y Z hb ha hM p]⟩

theorem protects_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (Y Z : ℝ) (U : Set X) :
    protects M Y Z b a α β d e R z U ↔ Works R M (candidates α β d e) z U := by
  constructor
  · intro g x hx
    have k := g _ (fits_field hb ha hM hx)
    rw [upstream_region hx.1 (canonical M Y Z hb ha hx.1).2] at k
    exact k
  rintro g p ⟨x,δ,hx,hp,k,hk,h⟩
  rw [upstream_region hx hp]
  rw [Heating.closed_signal M Y Z hb ha hM hx hp k] at h
  exact g x ⟨hx,k,hk,h⟩

theorem physical_optimum (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (Y Z : ℝ)
    (hα : 0 ≤ α) (hβ : α ≤ β) (hd : d ≤ e) (he : 1/2 < e) (hR : 0 ≤ R) (z : ℝ) :
    let l := recover β d
    let u := recover α e
    let v := align M l u
    let f := field M Y Z b a v
    let g := protects M Y Z b a α β d e R
    fits M Y Z b a α β d e f ∧ g (optimal M l u R) (region f) ∧
    ((∃ U, MeasurableSet U ∧ g z U) ↔ optimal M l u R ≤ z) ∧
    (0 < R → ∀ x δ p, 1 < x → Onset.Closed (wave x) M Y Z b a δ p →
      (g (optimal M l u R) (region p) ↔ x = v)) := by
  intro l u v f g
  obtain ⟨i,j,k,o⟩ := data hα hβ hd he hR M z
  refine ⟨fits_field hb ha hM i,?_,?_,?_⟩
  · rw [show region f = before M v from upstream_region i.1 (canonical M Y Z hb ha i.1).2]
    exact (protects_iff hb ha hM Y Z _).mpr j
  · unfold g
    simp only [protects_iff hb ha hM]
    exact k
  intro hv x δ p hx hp
  rw [upstream_region hx hp]
  exact (protects_iff hb ha hM Y Z _).trans (o hv x)

end Kasumi.Drive.Wave

end

#print axioms Kasumi.Drive.Wave.ramp_range
#print axioms Kasumi.Drive.Wave.area_small
#print axioms Kasumi.Drive.Wave.area_range
#print axioms Kasumi.Drive.Wave.inverse_left
#print axioms Kasumi.Drive.Wave.area_strict
#print axioms Kasumi.Drive.Wave.inverse_right
#print axioms Kasumi.Drive.Wave.target_range
#print axioms Kasumi.Drive.Wave.aligned_area
#print axioms Kasumi.Drive.Wave.aligned_interval
#print axioms Kasumi.Drive.Wave.aligned_interior
#print axioms Kasumi.Drive.Wave.aligned_admissible
#print axioms Kasumi.Drive.Wave.aligned_cost
#print axioms Kasumi.Drive.Wave.cast_speed
#print axioms Kasumi.Drive.Wave.cast_align
#print axioms Kasumi.Drive.Wave.cast_optimal
#print axioms Kasumi.Drive.Wave.before_measurable
#print axioms Kasumi.Drive.Wave.loss_exact
#print axioms Kasumi.Drive.Wave.triangle
#print axioms Kasumi.Drive.Wave.extends_to_closure
#print axioms Kasumi.Drive.Wave.lower_cost
#print axioms Kasumi.Drive.Wave.reaches
#print axioms Kasumi.Drive.Wave.optimum
#print axioms Kasumi.Drive.Wave.aligned_unique
#print axioms Kasumi.Drive.Wave.optimal_for
#print axioms Kasumi.Drive.Wave.data
#print axioms Kasumi.Drive.Wave.admissible_alignment
#print axioms Kasumi.Drive.Wave.interval_closure
#print axioms Kasumi.Drive.Wave.centered
#print axioms Kasumi.Drive.Wave.upstream
#print axioms Kasumi.Drive.Wave.harmonic
#print axioms Kasumi.Drive.Wave.harmonic_loss
#print axioms Kasumi.Drive.Wave.midpoint_loss
#print axioms Kasumi.Drive.Wave.center_ratio
#print axioms Kasumi.Drive.Wave.factor_limit
#print axioms Kasumi.Drive.Wave.example_cost
#print axioms Kasumi.Drive.Wave.upstream_region
#print axioms Kasumi.Drive.Wave.fits_field
#print axioms Kasumi.Drive.Wave.protects_iff
#print axioms Kasumi.Drive.Wave.physical_optimum
