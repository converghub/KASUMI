import ImpactRailHeat
import ImpactFiberReinforced
import ImpactBathBulk

/-! A travelling shock in two adjacent shear layers. b = true selects the
deformable solid. Each layer has two interpenetrating streams with drag and
heat exchange. The solid's viscous coefficient decreases as its elastic
traction grows, leaving a common tangential traction at y = 1. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign)

structure Drive where
  α : ℝ
  ν : ℝ
  k : ℝ
  V : ℝ
  W : ℝ
  ξ : ℝ
  shear : 0 < α
  viscosity : 0 < ν
  stiffness : 0 < k
  slip : 0 < V
  drift : 0 < W
  exchange : 0 < ξ
  cap : ξ < 1

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

def domain : Set X := {x | 0 < x 0 ∧ d.k * x 0 < d.ν ∧ x 2 < 2}

def modulus := if b then d.k else 0
def offset := if b then d.V else 0
def visc := d.ν - modulus d b * x 0
def drift (t : ℝ) := d.W * Real.exp (-t)
def angle := d.α * x 0 * x 2
def shearSpeed :=
  d.α * ((x 2)^2/2 + d.ν * x 0) + offset d b + sign i * drift d (x 0)

def factor := 4 - x 2 + sign i
def production := (1 - sign i * d.ξ) * drift d (x 0)^2
def exported :=
  visc d b x * d.α^2 * (x 2)^3 / 3 + production d i x * x 2 +
    d.ν * d.α * offset d b + modulus d b * x 0 * d.α^2 / 3

def body : Body where
  ρ := fun _ => a.ρ
  e := fun _ => internal a
  p := fun _ => a.p
  θ := fun z => temperature a * factor i z
  v := fun z => axial u (shearSpeed d b i z)
  F := fun z => tilt J (angle d z)
  q := fun z => ![0,a.ρ * exported d b i z,0]
  W := reinforced (modulus d b)
  P := reinforcedPiola (modulus d b)
  μ := fun z => a.ρ * visc d b z
  ζ := fun _ => 0
  solid := b

def exchange := a.ρ * d.ξ * drift d (x 0)^2 / (2 * temperature a)
def pair : Mixture Bool where
  phase := body d a u J b
  resistance := fun _ j k => if j = k then 0 else a.ρ / 2
  exchange := fun z j k => if j = k then 0 else exchange d a z

theorem open_domain : IsOpen (domain d) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_const.mul (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_apply 2) continuous_const))

theorem visc_pos (hx : x ∈ domain d) : 0 < visc d b x := by
  cases b
  · simpa [visc,modulus] using d.viscosity
  exact sub_pos.mpr hx.2.1

theorem factor_pos (hy : x 2 < 2) : 0 < factor i x := by
  cases i <;> simp [factor,sign] <;> linarith

theorem drift_pos (t : ℝ) : 0 < drift d t := mul_pos d.drift (Real.exp_pos _)

theorem production_pos : 0 < production d i x := by
  apply mul_pos _ (sq_pos_of_pos (drift_pos d _))
  cases i <;> simp [sign] <;> linarith [d.exchange,d.cap]

theorem exchange_pos : 0 < exchange d a x :=
  div_pos (mul_pos (mul_pos a.density d.exchange) (sq_pos_of_pos (drift_pos d _)))
    (mul_pos (by norm_num) (temperature_pos a))

theorem exported_pos (hx : x ∈ domain d) (hy : 0 < x 2) : 0 < exported d b i x := by
  have ho : 0 ≤ offset d b := by cases b; exact le_rfl; exact d.slip.le
  have hm : 0 ≤ modulus d b := by cases b; exact le_rfl; exact d.stiffness.le
  have ha := d.shear
  have hn := d.viscosity
  have ht := hx.1
  have hv := visc_pos d b x hx
  have hp := production_pos d i x
  unfold exported
  positivity

theorem regular_temperature (hy : x 2 < 2) : 0 < (body d a u J b i).θ x :=
  mul_pos (temperature_pos a) (factor_pos i x hy)

theorem stored_energy : (body d a u J b i).W ((body d a u J b i).F x) =
    modulus d b / 2 * (angle d x)^2 :=
  (reinforced_tilt _ _ _).trans (tilt_store _ _ _)

theorem stored_pos (ht : 0 < x 0) (hy : 0 < x 2) :
    0 < (body d a u J true i).W ((body d a u J true i).F x) := by
  rw [stored_energy]
  exact mul_pos (half_pos d.stiffness)
    (sq_pos_of_pos (mul_pos (mul_pos d.shear ht) hy))

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.open_domain
#print axioms Kasumi.Impact.Atlas.Rail.visc_pos
#print axioms Kasumi.Impact.Atlas.Rail.factor_pos
#print axioms Kasumi.Impact.Atlas.Rail.drift_pos
#print axioms Kasumi.Impact.Atlas.Rail.production_pos
#print axioms Kasumi.Impact.Atlas.Rail.exchange_pos
#print axioms Kasumi.Impact.Atlas.Rail.exported_pos
#print axioms Kasumi.Impact.Atlas.Rail.regular_temperature
#print axioms Kasumi.Impact.Atlas.Rail.stored_energy
#print axioms Kasumi.Impact.Atlas.Rail.stored_pos
