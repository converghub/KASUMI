import drive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Incident heating from clipped gas-cell crossings for a finite family of rays. -/
noncomputable section

namespace Kasumi.Grid.Incident
open Set MeasureTheory

/-- One upstream ray paired with one half-open gas cell. The transverse
weight may vanish. All speeds here are in the incident wave model. -/
structure Ray where
  a : ℝ
  dx : ℝ
  w : ℝ
  x0 : ℝ
  s : ℝ
  q : ℝ
  width : 0 < dx
  area : 0 ≤ w
  moving : 0 < s
  incoming : 1 < q

structure Batch (J : Type) where
  ray : J → Ray
  D : ℕ
  scale : 0 < D

/-- The overlap length of a swept segment [x-z,x] with the cell [0,d]. -/
theorem overlap {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z) (x : ℝ) :
    min d (max 0 (d-x+z)) - min d (max 0 (d-x)) = max (min z x - max 0 (x-d)) 0 := by
  by_cases hx : x ≤ 0
  · rw [min_eq_left (le_max_of_le_right (by linarith : d ≤ d-x+z)),
        min_eq_left (le_max_of_le_right (by linarith : d ≤ d-x)),
        min_eq_right (hx.trans hz), max_eq_left (by linarith : x-d ≤ 0),
        sub_zero, max_eq_right hx, sub_self]
  rcases le_total x d with h | h
  · rw [max_eq_right (by linarith : 0 ≤ d-x+z), max_eq_right (sub_nonneg.mpr h),
        min_eq_right (by linarith : d-x ≤ d), max_eq_left (sub_nonpos.mpr h), sub_zero,
        max_eq_left (le_min hz (le_of_not_ge hx)), ← min_sub_sub_right, min_comm]
    congr 1 <;> ring
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right hd,sub_zero,
        max_eq_right (sub_nonneg.mpr h),← min_sub_sub_right]
    rcases le_total x z with u | u
    · rw [min_eq_left (le_max_of_le_right (by linarith : d ≤ d-x+z)),
          min_eq_right (by linarith : x-(x-d) ≤ z-(x-d)),
          max_eq_left (by linarith : 0 ≤ x-(x-d))]
      ring
    · rw [min_eq_right (max_le hd (by linarith : d-x+z ≤ d)),
          min_eq_left (by linarith : z-(x-d) ≤ x-(x-d)),max_comm]
      congr 1
      ring

namespace Ray
variable (r : Ray)

def front (t : ℝ) := r.x0 - r.s * t

def covered (t : ℝ) :=
  min r.dx (max 0 (r.a + r.dx - r.front t))

def swept (t : ℝ) := r.w * (r.covered t - r.covered 0)

def striking (u : ℝ) :=
  (Ico r.a (r.a + r.dx)).indicator (fun _ => Drive.heat r.q) (r.front u)

def trueHeat (t : ℝ) := r.w * ∫ u in (0 : ℝ)..t, r.striking u

/-- Time inside the cell. A wave moving to the left enters at the
open end of the time interval and exits at its closed end. -/
def window :=
  Ioc ((r.x0 - r.a - r.dx) / r.s) ((r.x0 - r.a) / r.s)

theorem inside (u : ℝ) :
    r.front u ∈ Ico r.a (r.a + r.dx) ↔ u ∈ r.window := by
  rw [window,front,mem_Ico,mem_Ioc,div_lt_iff₀ r.moving,le_div_iff₀ r.moving]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> nlinarith

theorem time_density :
    r.striking = r.window.indicator (fun _ => Drive.heat r.q) := by
  funext u
  by_cases h : u ∈ r.window
  · rw [striking,indicator_of_mem ((r.inside u).mpr h),indicator_of_mem h]
  · rw [striking,indicator_of_not_mem (mt (r.inside u).mp h),indicator_of_not_mem h]

theorem sweep_time {t : ℝ} (ht : 0 ≤ t) :
    r.covered t - r.covered 0 = r.s * volume.real (Ioc (0 : ℝ) t ∩ r.window) := by
  rw [window,Ioc_inter_Ioc,Real.volume_real_Ioc,mul_max_of_nonneg _ _ r.moving.le,
      mul_sub,mul_min_of_nonneg _ _ r.moving.le,mul_max_of_nonneg _ _ r.moving.le,
      mul_zero,mul_div_cancel₀ _ r.moving.ne',mul_div_cancel₀ _ r.moving.ne']
  unfold covered front
  rw [show r.a + r.dx - (r.x0 - r.s * t) = r.dx - (r.x0-r.a) + r.s*t by ring,
      show r.a + r.dx - (r.x0 - r.s * 0) = r.dx - (r.x0-r.a) by ring]
  exact overlap r.width.le (mul_nonneg r.moving.le ht) (r.x0-r.a)

theorem swept_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r.swept t := by
  rw [swept,r.sweep_time ht]
  exact mul_nonneg r.area (mul_nonneg r.moving.le measureReal_nonneg)

/-- The incident heat accumulated by crossing the cell can be recovered
from the two clipped front positions even if the crossing spans many steps. -/
theorem sweep_integral {t : ℝ} (ht : 0 ≤ t) :
    r.trueHeat t = r.swept t * (Drive.heat r.q / r.s) := by
  have h : MeasurableSet r.window := measurableSet_Ioc
  rw [trueHeat,r.time_density,intervalIntegral.integral_of_le ht,setIntegral_indicator h,
      setIntegral_const,smul_eq_mul,swept,r.sweep_time ht]
  have hp := r.moving.ne'
  field_simp
  ring


/-- The same floor is used for heat per unit swept length and for each
sampled normal flux. All roundings are toward zero on nonnegative data. -/
def dose (D : ℕ) : ℤ := ⌊D * (Drive.heat r.q / r.s)⌋
def rate (D : ℕ) : ℤ := ⌊D * Drive.heat r.q⌋

def lower (D : ℕ) (t : ℝ) := r.swept t * (r.dose D / (D : ℝ))
def slack (D : ℕ) (t : ℝ) := r.swept t / (D : ℝ)

theorem dose_nonneg (D : ℕ) : 0 ≤ r.dose D :=
  Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (Drive.heat_nonneg r.incoming.le) r.moving.le))

theorem enclose {D : ℕ} (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ r.lower D t ∧ r.lower D t ≤ r.trueHeat t ∧
    r.trueHeat t ≤ r.lower D t + r.slack D t := by
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have w := r.swept_nonneg ht
  have h₁ : (r.dose D : ℝ) / D ≤ Drive.heat r.q / r.s := by
    rw [div_le_iff₀ d,mul_comm (Drive.heat r.q / r.s)]
    exact Int.floor_le _
  have h₂ : Drive.heat r.q / r.s < ((r.dose D : ℝ) + 1)/D := by
    rw [lt_div_iff₀ d,mul_comm (Drive.heat r.q / r.s)]
    exact Int.lt_floor_add_one _
  rw [r.sweep_integral ht,lower,slack]
  refine ⟨mul_nonneg w (div_nonneg (Int.cast_nonneg.mpr (r.dose_nonneg D)) d.le),
    mul_le_mul_of_nonneg_left h₁ w,?_⟩
  exact (mul_le_mul_of_nonneg_left h₂.le w).trans_eq (by ring)

end Ray

namespace Batch
variable {J : Type} [Fintype J] (b : Batch J)

def trueHeat (t : ℝ) := ∑ j, (b.ray j).trueHeat t
def lower (t : ℝ) := ∑ j, (b.ray j).lower b.D t
def slack (t : ℝ) := ∑ j, (b.ray j).slack b.D t

/-- At any nonnegative physical time, these bounds need only the two
endpoints of each clipped sweep and the integer flux numerators. -/
theorem enclose {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ b.lower t ∧ b.lower t ≤ b.trueHeat t ∧ b.trueHeat t ≤ b.lower t + b.slack t := by
  have h (j : J) := (b.ray j).enclose b.scale ht
  refine ⟨Finset.sum_nonneg fun j _ => (h j).1,
    Finset.sum_le_sum fun j _ => (h j).2.1,?_⟩
  rw [lower,slack,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => (h j).2.2

theorem slack_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ b.slack t :=
  Finset.sum_nonneg fun j _ => div_nonneg ((b.ray j).swept_nonneg ht) (Nat.cast_nonneg _)

end Batch
end Kasumi.Grid.Incident

end

#print axioms Kasumi.Grid.Incident.overlap
#print axioms Kasumi.Grid.Incident.Ray.inside
#print axioms Kasumi.Grid.Incident.Ray.time_density
#print axioms Kasumi.Grid.Incident.Ray.sweep_time
#print axioms Kasumi.Grid.Incident.Ray.swept_nonneg
#print axioms Kasumi.Grid.Incident.Ray.sweep_integral
#print axioms Kasumi.Grid.Incident.Ray.dose_nonneg
#print axioms Kasumi.Grid.Incident.Ray.enclose
#print axioms Kasumi.Grid.Incident.Batch.enclose
#print axioms Kasumi.Grid.Incident.Batch.slack_nonneg
