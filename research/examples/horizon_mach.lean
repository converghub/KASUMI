import horizon_criterion
import horizon_contact

/-! Initial Mach number in the two-cube problem. The same translational
speed has distinct ratios in the two fluids. Sound speed here uses the
derivative of the fluid pressure law at the reference density. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon.Boxes
open Coupled Set MeasureTheory
open scoped NNReal

variable {water object : Set Vec} (hw : MeasurableSet water) (ho : MeasurableSet object)

theorem interval {T M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 < C) :
    (∃ m, Admissible m (body water object hw ho) 0 T (v (M*C))) ↔ T*(M*C) < 1 := by
  rw [lifespan (data hw ho _) (nonempty hw ho) hT]
  simp only [dilation,zero_mul,add_zero,zero_lt_one,true_and]
  rcases hM.eq_or_lt with hz | hp
  · rw [← hz,zero_mul,mul_zero]
    exact iff_of_true (Kasumi.FreeBoundary.separated_iff.mpr fun t _ =>
      before hw ho (show t*0 < 1 by simp)) zero_lt_one
  · exact separated_iff hw ho hT (mul_pos hp hC)

/-- The body fixes the two reference mass densities on the fluid labels.
The object mask takes priority even when it overlaps the water mask. -/
theorem fluid_mass :
    let b := body water object hw ho
    b.mass.restrict b.gas = b.vol.restrict b.gas ∧
    b.mass.restrict b.liquid = (2 : ℝ≥0) • b.vol.restrict b.liquid := by
  let b := body water object hw ho
  change b.mass.restrict b.gas = b.vol.restrict b.gas ∧
    b.mass.restrict b.liquid = (2 : ℝ≥0) • b.vol.restrict b.liquid
  have hg : MeasurableSet b.gas := b.compact.measurableSet.diff (b.wet.union b.hard)
  have hl : MeasurableSet b.liquid := (b.compact.measurableSet.inter b.wet).diff b.hard
  obtain ⟨_,hgl,hgs,hls⟩ := b.partition
  constructor
  · simp only [Body.mass,Measure.restrict_add,Measure.restrict_smul,
      Measure.restrict_restrict hg,Set.disjoint_iff_inter_eq_empty.mp hgl,
      Set.disjoint_iff_inter_eq_empty.mp hgs,Measure.restrict_empty,smul_zero,add_zero]
  · simp only [Body.mass,Measure.restrict_add,Measure.restrict_smul,
      Measure.restrict_restrict hl,Set.disjoint_iff_inter_eq_empty.mp hls,inter_self,
      Measure.restrict_empty,smul_zero,add_zero,show b.liquidExtra = 1 by rfl,one_smul,two_smul]

def density (ρ₀ J : ℝ) := ρ₀ / J

def pressure (ρ₀ ρ : ℝ) := (ρ / ρ₀)^2

theorem pressure_eq {ρ₀ J : ℝ} (hr : 0 < ρ₀) (hj : 0 < J) :
    pressure ρ₀ (density ρ₀ J) = 1 / J^2 := by
  unfold pressure density
  field_simp
  ring

/-- The compression coefficient in material coordinates contains one
factor of J from the volume element. -/
theorem compression_eq {ρ₀ : ℝ} (hr : 0 < ρ₀) {m : Motion} {t : ℝ} {x : Vec}
    (hj : 0 < m.J t x) :
    m.compression (body water object hw ho) t x =
      m.J t x * pressure ρ₀ (density ρ₀ (m.J t x)) := by
  rw [pressure_eq hr hj,Motion.compression,show (body water object hw ho).pressure = 1 by rfl]
  field_simp
  ring

theorem pressure_rate (ρ₀ ρ : ℝ) :
    HasDerivAt (pressure ρ₀) (2 * ρ / ρ₀^2) ρ := by
  refine (((hasDerivAt_id' ρ).div_const ρ₀).pow 2).congr_deriv ?_
  norm_num
  ring

theorem reference_rate {ρ₀ : ℝ} (hr : 0 < ρ₀) :
    deriv (pressure ρ₀) ρ₀ = 2 / ρ₀ ∧ 0 < deriv (pressure ρ₀) ρ₀ := by
  rw [(pressure_rate ρ₀ ρ₀).deriv]
  exact ⟨by field_simp; ring, by positivity⟩

def sound (ρ₀ : ℝ) := Real.sqrt (2 / ρ₀)

theorem sound_spec {ρ₀ : ℝ} (hr : 0 < ρ₀) :
    0 < sound ρ₀ ∧ sound ρ₀ ^ 2 = deriv (pressure ρ₀) ρ₀ := by
  unfold sound
  rw [(reference_rate hr).1]
  exact ⟨Real.sqrt_pos.2 (by positivity),Real.sq_sqrt (by positivity)⟩

theorem fluid_sounds : sound 1 = Real.sqrt 2 ∧ sound 2 = 1 := by
  norm_num [sound]

theorem initial_ratio {ρ₀ M : ℝ} (hr : 0 < ρ₀) (hM : 0 ≤ M) {x : Vec}
    (hx : x ∈ (body water object hw ho).region) :
    ‖v (M * sound ρ₀) x‖ / sound ρ₀ = M := by
  have hc := (sound_spec hr).1
  rw [speed hw ho _ hx,abs_of_nonneg (mul_nonneg hM hc.le),mul_div_cancel_right₀ _ hc.ne']

/-- Choose one reference fluid. The ratio is measured against its
initial sound speed, including for zero translational speed. -/
theorem mach_interval {T M ρ₀ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hr : 0 < ρ₀) :
    (∃ m, Admissible m (body water object hw ho) 0 T (v (M * sound ρ₀)) ∧
      ∀ x ∈ (body water object hw ho).region, ‖m.vel 0 x‖ / sound ρ₀ = M) ↔
    T * (M * sound ρ₀) < 1 := by
  rw [← interval hw ho hT hM (sound_spec hr).1]
  constructor
  · rintro ⟨m,hm,_⟩
    exact ⟨m,hm⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,hm,fun x hx => ?_⟩
    rw [hm.1.speed hx]
    exact initial_ratio hw ho hr hM hx

/-- With the same initial speed U, the gas and liquid labels use
their own reference densities. There is no solid-wave assumption. -/
theorem phase_ratios {T U : ℝ} {m : Motion}
    (h : Admissible m (body water object hw ho) 0 T (v U)) (hU : 0 ≤ U) :
    (∀ x ∈ (body water object hw ho).gas, ‖m.vel 0 x‖ / sound 1 = U / Real.sqrt 2) ∧
    (∀ x ∈ (body water object hw ho).liquid, ‖m.vel 0 x‖ / sound 2 = U) := by
  have he (x : Vec) (hx : x ∈ (body water object hw ho).region) : ‖m.vel 0 x‖ = U := by
    rw [h.1.speed hx,speed hw ho _ hx,abs_of_nonneg hU]
  constructor
  · intro x hx
    rw [he x hx.1,fluid_sounds.1]
  · intro x hx
    rw [he x hx.1.1,fluid_sounds.2,div_one]

end Kasumi.FreeBoundary.Horizon.Boxes
end
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.interval
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.fluid_mass
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.pressure_eq
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.compression_eq
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.pressure_rate
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.reference_rate
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.sound_spec
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.fluid_sounds
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.initial_ratio
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.mach_interval
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.phase_ratios
