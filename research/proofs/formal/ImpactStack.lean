import ImpactReflection
import ImpactResidual

/-! Initially a right-moving gas shock, a fluid contact at zero and a
solid at x = depth. Both incoming fluids may carry arbitrary transverse
profiles. The point at which a wave encounters the next interface is
derived from the preceding solution. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge

structure Stack where
  gas : Incident
  liquid : Fluid
  solid : Solid.Material
  depth : ℝ
  deep : 0 < depth
  fluid_base : gas.a.p = liquid.p
  solid_base : liquid.p = solid.p
  f : ℝ → ℝ
  g : ℝ → ℝ
  smooth_f : ContDiff ℝ 2 f
  smooth_g : ContDiff ℝ 2 g

variable (S : Stack)

namespace Stack

def water := S.gas.transmit S.liquid
def load := Solid.load S.solid
def impact := S.water.star S.load
def speed := S.water.velocity S.load
def arrive := S.depth / S.water.s
def back := S.arrive + (S.depth - S.water.v * S.arrive) /
  (S.water.v - S.water.rear S.load)

def Oriented := S.speed < S.solid.c
def Safe (t : ℝ) := t ≤ S.back ∨ S.water.delta S.load = 0

theorem pressure_pos : 0 < S.impact := S.water.star_pos _
theorem speed_pos : 0 < S.speed := S.water.positive _
theorem time_pos : 0 < S.arrive := div_pos S.deep S.water.speed_pos
theorem timing : S.water.s * S.arrive = S.depth :=
  mul_div_cancel₀ _ S.water.speed_pos.ne'

theorem compressed : 0 < S.depth - S.water.v * S.arrive := by
  have h := mul_lt_mul_of_pos_right S.water.faster S.time_pos
  rw [S.timing] at h
  exact sub_pos.mpr h

theorem delay : S.arrive < S.back :=
  lt_add_of_pos_right _ (div_pos S.compressed (sub_pos.mpr (S.water.return_speed _)))

theorem until_iff (t : ℝ) :
    S.water.v * t ≤ S.depth + S.water.rear S.load * (t - S.arrive) ↔ t ≤ S.back := by
  conv_rhs => rw [back,←sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr (S.water.return_speed _))]
  constructor <;> intro h <;> linarith only [h]

theorem exact_gate : S.Oriented ↔
    0 < S.water.residual S.load (Solid.impedance S.solid * S.solid.c) :=
  S.water.orientation _

theorem force : Solid.impedance S.solid * S.speed = S.impact := S.water.power S.solid

theorem speed_match (h : S.water.delta S.load = 0) : S.speed = S.water.v := by
  rw [speed,S.water.speed_shock S.load h.ge,h,S.water.post.at_zero.1,sub_zero]

def gasSignal := S.gas.amplify S.f
def liquidSignal (y : ℝ) :=
  S.g (S.liquid.r S.water.d * (y + S.depth - S.water.v * S.arrive))

theorem gas_signal : ContDiff ℝ 2 S.gasSignal :=
  scaled_smooth S.smooth_f _

theorem liquid_signal : ContDiff ℝ 2 S.liquidSignal :=
  S.smooth_g.comp (contDiff_const.mul ((contDiff_id.add contDiff_const).sub contDiff_const))

def air := S.gas.incoming S.f 0 0
def rest := S.water.incoming S.g 0 0
def incident := S.gas.before S.gasSignal 0 0
def transmitted := S.water.before S.liquidSignal S.depth S.arrive
def gasStar := S.gas.after S.liquid.load S.gasSignal 0 0
def liquidStar := S.water.after S.load S.liquidSignal S.depth S.arrive
def unloaded := Solid.body S.solid 0
def loaded := Solid.body S.solid S.speed

theorem same_signal :
    S.transmitted = S.water.before (S.water.amplify S.g) 0 0 := by
  unfold transmitted Incident.before
  have h : signal S.liquidSignal S.depth S.arrive 1 S.water.v =
      signal (S.water.amplify S.g) 0 0 1 S.water.v := by
    funext z
    unfold signal liquidSignal Incident.amplify amplify
    change S.g (S.liquid.r S.water.d * _) = S.g (S.liquid.r S.water.d * _)
    congr 2
    ring
  rw [h]

theorem forward {z : X} (hz : z 1 = pos (path 0 0 S.water.s) (z 0)) :
    Transfer S.transmitted S.rest S.water.s (S.liquid.work S.water.d)
      (S.liquid.heat S.water.d) z := by
  rw [S.same_signal]
  exact (S.water.prograde S.g 0 0 hz).1

theorem air_contact (z : X) :
    Transfer S.air S.rest 0 0 0 z ∧ Seam.Joint S.air S.rest z axis 0 0 0 0 := by
  have hl := S.gas.incoming_layer S.f 0 0 S.smooth_f
  rw [S.fluid_base] at hl
  exact contact hl (S.water.incoming_layer S.g 0 0 S.smooth_g) z

theorem solid_contact (z : X) :
    Transfer S.rest S.unloaded 0 0 0 z ∧ Seam.Joint S.rest S.unloaded z axis 0 0 0 0 := by
  have hr := Solid.layer S.solid S.solid.speed
  rw [mul_zero,add_zero,←S.solid_base] at hr
  exact contact (S.water.incoming_layer S.g 0 0 S.smooth_g) hr z

theorem coupled_liquid (z : X) :
    Transfer S.gasStar S.transmitted S.water.v 0 0 z ∧
      Seam.Joint S.gasStar S.transmitted z axis S.water.v 0 0 0 := by
  have hl := S.gas.after_layer S.liquid.load S.gasSignal 0 0 S.gas_signal
  rw [S.fluid_base,←S.gas.transmit_v] at hl
  exact contact hl (S.water.before_layer S.liquidSignal S.depth S.arrive S.liquid_signal) z

theorem coupled_solid (h : S.Oriented) (z : X) :
    Transfer S.liquidStar S.loaded S.speed 0 0 z ∧
      Seam.Joint S.liquidStar S.loaded z axis S.speed 0 0 0 := by
  have hr := Solid.layer S.solid h
  rw [S.force,←S.solid_base] at hr
  exact contact (S.water.after_layer S.load S.liquidSignal S.depth S.arrive S.liquid_signal)
    hr z

theorem solid_wave (h : S.Oriented) (z : X) :
    Transfer S.loaded S.unloaded S.solid.c (S.solid.p*S.speed) 0 z :=
  ⟨Solid.jump S.solid h z, by rw [add_zero]; exact Solid.work S.solid h z, le_rfl⟩

theorem energy_crossing (h : S.Oriented) (z : X) :
    through (total S.gasStar) S.water.v z = (S.liquid.p+S.water.d)*S.water.v ∧
    through (total S.transmitted) S.water.v z = (S.liquid.p+S.water.d)*S.water.v ∧
    through (total S.liquidStar) S.speed z = (S.solid.p+S.impact)*S.speed ∧
    through (total S.loaded) S.speed z = (S.solid.p+S.impact)*S.speed := by
  have a := ((S.water.before_layer S.liquidSignal S.depth S.arrive
    S.liquid_signal).relative z).2.2.1
  have b := ((Solid.layer S.solid h).relative z).2.2.1
  rw [S.force] at b
  exact ⟨(S.coupled_liquid z).1.jump.total_eq.trans a,a,
    (S.coupled_solid h z).1.jump.total_eq.trans b,b⟩

end Stack

end Kasumi.Impact
#print axioms Kasumi.Impact.Stack.pressure_pos
#print axioms Kasumi.Impact.Stack.speed_pos
#print axioms Kasumi.Impact.Stack.time_pos
#print axioms Kasumi.Impact.Stack.timing
#print axioms Kasumi.Impact.Stack.compressed
#print axioms Kasumi.Impact.Stack.delay
#print axioms Kasumi.Impact.Stack.until_iff
#print axioms Kasumi.Impact.Stack.exact_gate
#print axioms Kasumi.Impact.Stack.force
#print axioms Kasumi.Impact.Stack.speed_match
#print axioms Kasumi.Impact.Stack.gas_signal
#print axioms Kasumi.Impact.Stack.liquid_signal
#print axioms Kasumi.Impact.Stack.same_signal
#print axioms Kasumi.Impact.Stack.forward
#print axioms Kasumi.Impact.Stack.air_contact
#print axioms Kasumi.Impact.Stack.solid_contact
#print axioms Kasumi.Impact.Stack.coupled_liquid
#print axioms Kasumi.Impact.Stack.coupled_solid
#print axioms Kasumi.Impact.Stack.solid_wave
#print axioms Kasumi.Impact.Stack.energy_crossing
