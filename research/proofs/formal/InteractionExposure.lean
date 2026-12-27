import InteractionMasked

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω)

def initial (a : Range) : Instant a := ⟨0,le_rfl,(window_pos a).le⟩
def latest (a : Range) : Instant a := ⟨window a,(window_pos a).le,le_rfl⟩

theorem finite_aperture : IsFiniteMeasure W.μ := by
  apply (integrable_const_iff_isFiniteMeasure (window_pos a).ne').mp
  apply W.finite.mono' aestronglyMeasurable_const
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (window_pos a).le,lag]
  exact le_add_of_nonneg_right (div_nonneg (W.time x).property.1 (by norm_num))

theorem exposure_bounds :
    W.μ.real univ * window a ≤ exposure W ∧
    exposure W ≤ W.μ.real univ * lag a (latest a) := by
  letI := finite_aperture W
  constructor
  · rw [←smul_eq_mul,←integral_const]
    apply integral_mono (integrable_const _) W.finite
    intro x
    exact le_add_of_nonneg_right (div_nonneg (W.time x).property.1 (by norm_num))
  rw [←smul_eq_mul,←integral_const]
  apply integral_mono W.finite (integrable_const _)
  intro x
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (W.time x).property.2 (by norm_num))

theorem measure_positive : 0 < W.μ.real univ := by
  have h := (exposure_pos W).trans_le (exposure_bounds W).2
  exact pos_of_mul_pos_left h (Buried.lag_pos a (latest a).property.1).le

def instantView (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (s : Instant a) (cross : Ω → Cross) : Aperture a Ω where
  μ := μ
  time _ := s
  cross := cross
  finite := integrable_const _
  positive := by
    rw [integral_const,smul_eq_mul]
    exact mul_pos hμ (Buried.lag_pos a s.property.1)

def retimed (s : Instant a) : Aperture a Ω :=
  @instantView a Ω _ W.μ (finite_aperture W) (measure_positive W) s W.cross

theorem retimed_mass (s : Instant a) :
    exposure (retimed W s) = W.μ.real univ * lag a s := by
  simp only [exposure,retimed,instantView,integral_const,smul_eq_mul]

def meanTime : Instant a :=
  ⟨2*(exposure W/W.μ.real univ-window a),by
    obtain ⟨hl,hu⟩ := exposure_bounds W
    have h₁ := (le_div_iff₀' (measure_positive W)).mpr hl
    have h₂ := (div_le_iff₀' (measure_positive W)).mpr hu
    simp only [lag,latest] at h₂
    constructor <;> linarith⟩

theorem single_instant :
    exposure (retimed W (meanTime W)) = exposure W := by
  rw [retimed_mass,lag,meanTime]
  dsimp only
  have hm := measure_positive W
  field_simp
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.finite_aperture
#print axioms Kasumi.Interaction.exposure_bounds
#print axioms Kasumi.Interaction.measure_positive
#print axioms Kasumi.Interaction.retimed_mass
#print axioms Kasumi.Interaction.single_instant
