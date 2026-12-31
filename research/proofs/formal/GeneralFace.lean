import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Traces at a moving interface in three space dimensions. The normal points
from the minus to the plus side. Both tractions use the same normal.
Conductive heat flux is positive along this normal.
The caloric law excludes the recoverable elastic energy.
-/
noncomputable section
namespace Kasumi.General.Face

abbrev V := Fin 3 → ℝ

def dot (a b : V) : ℝ := ∑ i, a i * b i

def mean (a b : V) : V := fun i => (a i + b i) / 2

structure Trace where
  density : ℝ
  velocity : V
  thermal : ℝ
  stored : ℝ
  entropy : ℝ
  stress : Fin 3 → Fin 3 → ℝ
  conduction : V

def Trace.traction (a : Trace) (n : V) : V := fun i => dot (a.stress i) n

def Trace.massFlux (a : Trace) (n : V) (s : ℝ) : ℝ :=
  a.density * (dot a.velocity n - s)

def Trace.momentumFlux (a : Trace) (n : V) (s : ℝ) : V :=
  fun i => a.massFlux n s * a.velocity i - a.traction n i

def Trace.energyFlux (a : Trace) (n : V) (s : ℝ) : ℝ :=
  a.massFlux n s * (a.thermal + a.stored + dot a.velocity a.velocity / 2) -
    dot (a.traction n) a.velocity + dot a.conduction n

def Trace.thermalFlux (a : Trace) (n : V) (s : ℝ) : ℝ :=
  a.massFlux n s * a.thermal + dot a.conduction n

/-- The wave uses one caloric law at both traces. A material sheet has
friction coefficient, signed normal traction on the minus side, signed
normal traction jump, and surface velocity. -/
inductive Mode
  | through
  | wave (caloric : ℝ → ℝ → ℝ)
  | material (friction normalStress capillary : ℝ) (w : V)

structure Pair where
  minus : Trace
  plus : Trace
  normal : V
  speed : ℝ
  mode : Mode

namespace Pair
variable (p : Pair)

def massJump : ℝ :=
  p.plus.massFlux p.normal p.speed - p.minus.massFlux p.normal p.speed

def momentumJump : V :=
  p.plus.momentumFlux p.normal p.speed - p.minus.momentumFlux p.normal p.speed

def energyJump : ℝ :=
  p.plus.energyFlux p.normal p.speed - p.minus.energyFlux p.normal p.speed

def thermalJump : ℝ :=
  p.plus.thermalFlux p.normal p.speed - p.minus.thermalFlux p.normal p.speed

def surfaceForce : V :=
  match p.mode with
  | .through => 0
  | .wave _ => 0
  | .material _ _ f _ => fun i => f * p.normal i

def surfaceWork : ℝ :=
  match p.mode with
  | .through => 0
  | .wave _ => 0
  | .material _ _ _ w => dot p.surfaceForce w

def compression : ℝ :=
  match p.mode with
  | .through => 0
  | .wave E => p.minus.massFlux p.normal p.speed *
      (E p.plus.density p.minus.entropy - p.minus.thermal)
  | .material .. => 0

def shock : ℝ :=
  match p.mode with
  | .through => 0
  | .wave E => p.minus.massFlux p.normal p.speed *
      (p.plus.thermal - E p.plus.density p.minus.entropy)
  | .material .. => 0

def slip : ℝ :=
  match p.mode with
  | .through => 0
  | .wave _ => 0
  | .material k _ _ _ =>
      k * dot (p.plus.velocity - p.minus.velocity) (p.plus.velocity - p.minus.velocity)

def tractionPower : ℝ :=
  dot (mean (p.plus.traction p.normal) (p.minus.traction p.normal))
    (p.plus.velocity - p.minus.velocity)

def storedFluxJump : ℝ :=
  p.plus.massFlux p.normal p.speed * p.plus.stored -
  p.minus.massFlux p.normal p.speed * p.minus.stored

/-- The identity holds even when the mass, momentum and total energy
transmission conditions have residuals. -/
theorem mechanical :
    p.thermalJump = p.energyJump - p.storedFluxJump + p.tractionPower -
      dot p.momentumJump (mean p.plus.velocity p.minus.velocity) +
      p.massJump * dot p.plus.velocity p.minus.velocity / 2 := by
  let a := p.minus.massFlux p.normal p.speed
  let b := p.plus.massFlux p.normal p.speed
  let x := p.minus.velocity
  let y := p.plus.velocity
  let t := p.minus.traction p.normal
  let u := p.plus.traction p.normal
  have work : (b * dot y y - a * dot x x) / 2 - dot u y + dot t x +
      p.tractionPower - dot p.momentumJump (mean y x) +
      p.massJump * dot y x / 2 = 0 := by
    simp only [dot, tractionPower, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    simp only [a, b, x, y, t, u, mean, momentumJump, Trace.momentumFlux,
      massJump, Pi.sub_apply]
    ring
  unfold thermalJump energyJump storedFluxJump Trace.energyFlux Trace.thermalFlux
  dsimp only [a, b, x, y, t, u] at work
  linear_combination -work

/-- Rankine--Hugoniot transmission, with no mismatch in normal conduction.
Entropy monotonicity of the caloric law is only needed downstream. -/
structure WaveLaw (E : ℝ → ℝ → ℝ) : Prop where
  transport : p.plus.massFlux p.normal p.speed = p.minus.massFlux p.normal p.speed
  forward : 0 ≤ p.minus.massFlux p.normal p.speed
  momentum : ∀ i, p.plus.momentumFlux p.normal p.speed i =
    p.minus.momentumFlux p.normal p.speed i
  total : p.plus.energyFlux p.normal p.speed = p.minus.energyFlux p.normal p.speed
  conduction : dot p.plus.conduction p.normal = dot p.minus.conduction p.normal
  upstream : p.minus.thermal = E p.minus.density p.minus.entropy
  downstream : p.plus.thermal = E p.plus.density p.plus.entropy
  entropy : p.minus.entropy ≤ p.plus.entropy
  caloric : Monotone (E p.plus.density)

/-- No mass passes through the sheet. The traction jump is normal and
its power uses the velocity of the sheet. The normal stress can be signed. -/
structure MaterialLaw (k c f : ℝ) (w : V) : Prop where
  friction : 0 ≤ k
  left : dot p.minus.velocity p.normal = p.speed
  right : dot p.plus.velocity p.normal = p.speed
  motion : dot w p.normal = p.speed
  traction : ∀ i, p.minus.traction p.normal i =
    k * (p.plus.velocity i - p.minus.velocity i) + c * p.normal i
  balance : ∀ i, p.plus.traction p.normal i - p.minus.traction p.normal i =
    f * p.normal i
  total : p.plus.energyFlux p.normal p.speed - p.minus.energyFlux p.normal p.speed =
    -dot (fun i => f * p.normal i) w

structure Laws : Prop where
  positive_minus : 0 < p.minus.density
  positive_plus : 0 < p.plus.density
  unit : dot p.normal p.normal = 1
  transmission : match p.mode with
    | .through => p.plus = p.minus
    | .wave E => p.WaveLaw E
    | .material k c f w => p.MaterialLaw k c f w

variable {p : Pair}

theorem mass (h : p.Laws) : p.massJump = 0 := by
  have t := h.transmission
  unfold massJump
  cases hm : p.mode with
  | through =>
    rw [hm] at t
    have he : p.plus = p.minus := t
    simp only [he, sub_self]
  | wave E =>
    rw [hm] at t
    exact sub_eq_zero.mpr (WaveLaw.transport t)
  | material k c f w =>
    rw [hm] at t
    simp only [Trace.massFlux, MaterialLaw.left t, MaterialLaw.right t, sub_self, mul_zero]

theorem momentum (h : p.Laws) (i : Fin 3) : p.momentumJump i = -p.surfaceForce i := by
  have t := h.transmission
  unfold momentumJump surfaceForce
  cases hm : p.mode with
  | through =>
    rw [hm] at t
    have he : p.plus = p.minus := t
    simp only [he, Pi.sub_apply, sub_self, Pi.zero_apply, neg_zero]
  | wave E =>
    rw [hm] at t
    simp only [Pi.sub_apply, WaveLaw.momentum t, sub_self, Pi.zero_apply, neg_zero]
  | material k c f w =>
    rw [hm] at t
    simp only [Pi.sub_apply, Trace.momentumFlux, Trace.massFlux,
      MaterialLaw.left t, MaterialLaw.right t, sub_self, mul_zero, zero_mul]
    linear_combination -(MaterialLaw.balance t i)

theorem energy (h : p.Laws) : p.energyJump = -p.surfaceWork := by
  have t := h.transmission
  unfold energyJump surfaceWork
  cases hm : p.mode with
  | through =>
    rw [hm] at t
    have he : p.plus = p.minus := t
    simp only [he, sub_self, neg_zero]
  | wave E =>
    rw [hm] at t
    simp only [WaveLaw.total t, sub_self, neg_zero]
  | material k c f w =>
    rw [hm] at t
    simp only [surfaceForce, hm]
    exact MaterialLaw.total t

theorem conserved_power (h : p.Laws) :
    p.thermalJump = p.tractionPower - p.storedFluxJump +
      dot p.surfaceForce (mean p.plus.velocity p.minus.velocity) - p.surfaceWork := by
  have hm : dot p.momentumJump (mean p.plus.velocity p.minus.velocity) =
      -dot p.surfaceForce (mean p.plus.velocity p.minus.velocity) := by
    simp only [dot, momentum h, neg_mul, Finset.sum_neg_distrib]
  rw [mechanical, mass h, energy h, hm]
  ring

theorem shock_nonneg (h : p.Laws) : 0 ≤ p.shock := by
  have t := h.transmission
  unfold shock
  cases hm : p.mode with
  | through => exact le_rfl
  | wave E =>
    rw [hm] at t
    apply mul_nonneg (WaveLaw.forward t)
    rw [WaveLaw.downstream t]
    exact sub_nonneg.mpr (WaveLaw.caloric t (WaveLaw.entropy t))
  | material k c f w => exact le_rfl

theorem slip_nonneg (h : p.Laws) : 0 ≤ p.slip := by
  have t := h.transmission
  unfold slip
  cases hm : p.mode with
  | through => exact le_rfl
  | wave E => exact le_rfl
  | material k c f w =>
    rw [hm] at t
    exact mul_nonneg (MaterialLaw.friction t)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- At a material surface the traction jump does reversible work.
Its power is independent of the tangential velocity of the surface. -/
theorem capillary_reversible {k c f : ℝ} {w : V} (h : p.MaterialLaw k c f w)
    (hm : p.mode = .material k c f w) :
    dot p.surfaceForce (mean p.plus.velocity p.minus.velocity) = p.surfaceWork := by
  have hz : (f / 2) * (dot p.plus.velocity p.normal + dot p.minus.velocity p.normal -
      2 * dot w p.normal) = 0 := by
    rw [h.left, h.right, h.motion]
    ring
  apply sub_eq_zero.mp
  calc
    _ = (f / 2) * (dot p.plus.velocity p.normal + dot p.minus.velocity p.normal -
        2 * dot w p.normal) := by
      simp only [surfaceWork, surfaceForce, hm, dot, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold mean
      ring
    _ = 0 := hz

theorem friction_power {k c f : ℝ} {w : V} (h : p.MaterialLaw k c f w) :
    p.tractionPower =
      k * dot (p.plus.velocity - p.minus.velocity) (p.plus.velocity - p.minus.velocity) := by
  have hz : (c + f / 2) * (dot p.plus.velocity p.normal - dot p.minus.velocity p.normal) = 0 :=
    by rw [h.left, h.right, sub_self, mul_zero]
  apply sub_eq_zero.mp
  calc
    _ = (c + f / 2) * (dot p.plus.velocity p.normal - dot p.minus.velocity p.normal) := by
      simp only [tractionPower, dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi := sub_eq_iff_eq_add.mp (h.balance i)
      simp only [mean, Pi.sub_apply, hi, h.traction]
      ring
    _ = 0 := hz

theorem heat (h : p.Laws) : p.thermalJump = p.compression + p.shock + p.slip := by
  have t := h.transmission
  cases hm : p.mode with
  | through =>
    rw [hm] at t
    have he : p.plus = p.minus := t
    simp only [he, thermalJump, compression, shock, slip, hm, sub_self, add_zero]
  | wave E =>
    rw [hm] at t
    simp only [thermalJump, Trace.thermalFlux, WaveLaw.transport t, WaveLaw.conduction t,
      compression, shock, slip, hm]
    ring
  | material k c f w =>
    rw [hm] at t
    have ht : p.MaterialLaw k c f w := t
    have hw := capillary_reversible ht hm
    have he : p.storedFluxJump = 0 := by
      simp only [storedFluxJump, Trace.massFlux, ht.left, ht.right, sub_self,
        mul_zero, zero_mul]
    rw [conserved_power h, hw, he, friction_power ht]
    simp only [compression, shock, slip, hm]
    ring

/-- The thermal excess over the isentrope is also identified by mean
traction work after subtracting stored and isentropic compression work. -/
theorem shock_power {E : ℝ → ℝ → ℝ} (h : p.Laws) (hm : p.mode = .wave E) :
    p.shock = p.tractionPower - p.storedFluxJump - p.compression := by
  have he := (heat h).symm.trans (conserved_power h)
  have hz : dot (0 : V) (mean p.plus.velocity p.minus.velocity) = 0 := by simp [dot]
  simp only [slip, hm, surfaceForce, surfaceWork, hz] at he
  linear_combination he

end Pair
end Kasumi.General.Face
#print axioms Kasumi.General.Face.Pair.mechanical
#print axioms Kasumi.General.Face.Pair.mass
#print axioms Kasumi.General.Face.Pair.momentum
#print axioms Kasumi.General.Face.Pair.energy
#print axioms Kasumi.General.Face.Pair.conserved_power
#print axioms Kasumi.General.Face.Pair.shock_nonneg
#print axioms Kasumi.General.Face.Pair.slip_nonneg
#print axioms Kasumi.General.Face.Pair.capillary_reversible
#print axioms Kasumi.General.Face.Pair.friction_power
#print axioms Kasumi.General.Face.Pair.heat
#print axioms Kasumi.General.Face.Pair.shock_power
