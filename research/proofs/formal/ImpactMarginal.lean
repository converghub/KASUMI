import ImpactMass

/-! The equalities hold for every continuous temporal weight. In
particular the case of time-dependent drift uses the same mass test
as the constant fluid viscosity and interfacial slip coefficients. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable {S : Stack} (w : Window S) {f : ℝ → ℝ}

theorem water_before (f : ℝ → ℝ) :
    water (duration w.start 0 f) (waiting w) = waterMass S * ∫ t in w.start..0, f t := by
  simp only [waiting,support,water,zero_add,add_zero]
  exact duration_cell _ _ _ _ _ _ _ (fun t => by simp [width,still_pos,waterMass])

theorem water_cross (hf : Continuous f) :
    water (duration 0 S.arrive f) (crossing w) = waterMass S * ∫ t in (0:ℝ)..S.arrive, f t := by
  simp only [crossing,travel,support,water,zero_add,add_zero]
  exact duration_pair hf _ _ _ _ _ _ _ _ (front_balance S)

theorem water_after (hn : Nonexpanding S) (hf : Continuous f) :
    water (duration S.arrive w.finish f) (coupled w) =
      waterMass S * ∫ t in S.arrive..w.finish, f t := by
  simp only [coupled,moving,water,zero_add,add_zero]
  rw [returnFlow]
  split
  · rename_i e
    exact duration_cell _ _ _ _ _ _ _ (match_balance S e)
  exact duration_pair hf _ _ _ _ _ _ _ _ (return_balance S hn)

theorem plate_rest (a e : ℝ) (f : ℝ → ℝ) :
    steel (duration a e f) (support w) = steelMass w * ∫ t in a..e, f t :=
  duration_cell _ _ _ _ _ _ _ (fun t => by simp [width,still_pos,steelMass,Solid.stretchRatio])

theorem plate_after (h : S.Oriented) (hf : Continuous f) :
    steel (duration S.arrive w.finish f) (coupled w) =
      steelMass w * ∫ t in S.arrive..w.finish, f t := by
  have n (F : Line → Line → ℝ) : steel F (returnFlow S) = 0 := by
    rw [returnFlow]
    split <;> simp only [steel,add_zero]
  simp only [coupled,moving,steel,n,zero_add]
  exact duration_pair hf _ _ _ _ _ _ _ _ (plate_balance w h)

theorem weighted (m : ℝ) (hf : Continuous f) :
    m * (∫ t in w.start..0, f t) + m * (∫ t in (0:ℝ)..S.arrive, f t) +
      m * (∫ t in S.arrive..w.finish, f t) = m * ∫ t in w.start..w.finish, f t := by
  have h (x y : ℝ) := hf.intervalIntegrable x y (μ := volume)
  rw [←mul_add,←mul_add,intervalIntegral.integral_add_adjacent_intervals (h _ _) (h _ _),
    intervalIntegral.integral_add_adjacent_intervals (h _ _) (h _ _)]

theorem water_duration (hn : Nonexpanding S) (hf : Continuous f) :
    timeline w (fun a e => water (duration a e f)) = waterMass S * ∫ t in w.start..w.finish, f t := by
  rw [timeline,water_before,water_cross w hf,water_after w hn hf,weighted w _ hf]

theorem steel_duration (h : S.Oriented) (hf : Continuous f) :
    timeline w (fun a e => steel (duration a e f)) = steelMass w * ∫ t in w.start..w.finish, f t := by
  rw [timeline,plate_after w h hf]
  simp only [waiting,crossing,travel,steel,zero_add]
  rw [plate_rest,plate_rest,weighted w _ hf]

theorem water_integral (d : Setup) (h : S.Oriented) (hn : Nonexpanding S)
    (hf : Continuous f) :
    timeline w (fun a e T => distributed a e T (fun z => f (z 0))) =
      waterMass S * ∫ t in w.start..w.finish, f t := by
  rw [←water_duration w hn hf,timeline,timeline,
    water_reduction (waiting_valid d w) w.early.le hf,
    water_reduction (crossing_valid d w) S.time_pos.le hf,
    water_reduction (coupled_valid d w h hn) w.late.le hf]

theorem steel_integral (d : Setup) (h : S.Oriented) (hn : Nonexpanding S)
    (hf : Continuous f) :
    timeline w (fun a e T => structural a e T (fun z => f (z 0))) =
      steelMass w * ∫ t in w.start..w.finish, f t := by
  rw [←steel_duration w h hf,timeline,timeline,
    steel_reduction (waiting_valid d w) w.early.le hf,
    steel_reduction (crossing_valid d w) S.time_pos.le hf,
    steel_reduction (coupled_valid d w h hn) w.late.le hf]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.water_before
#print axioms Kasumi.Impact.Film.water_cross
#print axioms Kasumi.Impact.Film.water_after
#print axioms Kasumi.Impact.Film.plate_rest
#print axioms Kasumi.Impact.Film.plate_after
#print axioms Kasumi.Impact.Film.weighted
#print axioms Kasumi.Impact.Film.water_duration
#print axioms Kasumi.Impact.Film.steel_duration
#print axioms Kasumi.Impact.Film.water_integral
#print axioms Kasumi.Impact.Film.steel_integral
