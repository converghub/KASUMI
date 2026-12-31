import GeneralShockStrength
import GeneralTrace
import Mathlib.Tactic.FieldSimp

/-! Gamma-two gas. The entropy coordinate is the monotone parameter
p / ρ². The two traces share the same equation of state. -/
noncomputable section
namespace Kasumi.General.Shock
open Coupled

def normal : Vec := fun i => if i = 0 then 1 else 0

def caloric (ρ σ : ℝ) := σ * ρ
def pressure (ρ σ : ℝ) := σ * ρ^2

variable (f : Profile) (s r v h : ℝ) (x : X)

def entropy := h / r * f.a x ^ 4

theorem eos (hr : 0 < r) :
    (field f s r v h).e x = caloric ((field f s r v h).ρ x) (entropy f r h x) ∧
    (field f s r v h).pressure x = pressure ((field f s r v h).ρ x) (entropy f r h x) := by
  have ha := (f.pos x).ne'
  simp only [field, entropy, caloric, pressure]
  constructor <;> field_simp <;> ring

def state := traceAt (field f s r v h) x (entropy f r h x)

theorem transport : (state f s r v h x).massFlux normal s = r * v / f.a x := by
  have ha := (f.pos x).ne'
  simp +decide [Face.Trace.massFlux, Face.dot, Fin.sum_univ_three, state,
    traceAt, field, normal]
  field_simp
  ring

theorem traction (i : Axis) :
    (state f s r v h x).traction normal i = if i = 0 then -(r*h) else 0 := by
  simp +decide [Face.Trace.traction, Face.dot, Fin.sum_univ_three, state,
    traceAt, stress, normal]

theorem momentum (i : Axis) :
    (state f s r v h x).momentumFlux normal s i =
      if i = 0 then r * v / f.a x * (s + v * f.a x) + r * h else 0 := by
  rw [Face.Trace.momentumFlux, transport, traction]
  by_cases hi : i = 0 <;> simp [state, traceAt, field, hi]

theorem energy :
    (state f s r v h x).energyFlux normal s =
      r * v / f.a x * (h * f.a x ^ 2 + (s + v * f.a x)^2 / 2) + r * h * (s + v * f.a x) := by
  simp only [Face.Trace.energyFlux, transport, Face.dot, Fin.sum_univ_three, traction]
  simp +decide [state, traceAt, field, normal, sq, add_comm, add_left_comm, add_assoc]

variable (q : Strength)

def pair : Face.Pair :=
  ⟨state f s 1 q.Q q.up x, state f s q.R (q.Q / q.R) q.down x, normal, s, .wave caloric⟩

theorem mass_flux : (pair f s x q).minus.massFlux normal s = q.Q / f.a x := by
  simp [pair, transport]

theorem entropy_jump : (pair f s x q).plus.entropy - (pair f s x q).minus.entropy =
    (q.down / q.R - q.up) * f.a x ^ 4 := by
  simp only [pair, state, traceAt, entropy]
  ring

theorem entropy_production :
    0 < (pair f s x q).minus.massFlux normal s *
      ((pair f s x q).plus.entropy - (pair f s x q).minus.entropy) := by
  rw [mass_flux, entropy_jump]
  exact mul_pos (div_pos q.Q_pos (f.pos x)) (mul_pos q.entropy_pos (pow_pos (f.pos x) _))

theorem wave : (pair f s x q).WaveLaw caloric := by
  have ha := (f.pos x).ne'
  have hr := q.R_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, rfl, (eos f s 1 q.Q q.up x one_pos).1,
    (eos f s q.R (q.Q / q.R) q.down x q.R_pos).1, ?_, ?_⟩
  · simp [pair, transport, mul_div_cancel₀ _ hr]
  · exact (mass_flux f s x q).symm ▸ (div_pos q.Q_pos (f.pos x)).le
  · intro i
    simp only [pair, momentum, Strength.up, Strength.down]
    split
    · field_simp
      ring
    · rfl
  · simp only [pair, energy, Strength.up, Strength.down]
    field_simp
    ring
  · apply sub_nonneg.mp
    rw [entropy_jump]
    exact (mul_pos q.entropy_pos (pow_pos (f.pos x) _)).le
  · exact fun _ _ hle => mul_le_mul_of_nonneg_right hle
      (div_pos q.R_pos (pow_pos (f.pos x) 2)).le

theorem transmission : (pair f s x q).Laws :=
  ⟨div_pos one_pos (pow_pos (f.pos x) 2), div_pos q.R_pos (pow_pos (f.pos x) 2),
    by simp +decide [pair, Face.dot, normal, Fin.sum_univ_three], wave f s x q⟩

theorem heating : (pair f s x q).shock = q.loss * f.a x := by
  have ha := (f.pos x).ne'
  have hr := q.R_pos.ne'
  simp only [Face.Pair.shock, pair, transport]
  simp only [state, traceAt, field, entropy, caloric, Strength.loss, Strength.up, Strength.down]
  field_simp
  ring

theorem isentropic : (pair f s x q).compression = q.work * f.a x := by
  have ha := (f.pos x).ne'
  simp only [Face.Pair.compression, pair, transport]
  simp only [state, traceAt, field, entropy, caloric, q.up_eq, Strength.work]
  field_simp
  ring

end Kasumi.General.Shock
#print axioms Kasumi.General.Shock.eos
#print axioms Kasumi.General.Shock.transport
#print axioms Kasumi.General.Shock.traction
#print axioms Kasumi.General.Shock.momentum
#print axioms Kasumi.General.Shock.energy
#print axioms Kasumi.General.Shock.mass_flux
#print axioms Kasumi.General.Shock.entropy_jump
#print axioms Kasumi.General.Shock.entropy_production
#print axioms Kasumi.General.Shock.wave
#print axioms Kasumi.General.Shock.transmission
#print axioms Kasumi.General.Shock.heating
#print axioms Kasumi.General.Shock.isentropic
