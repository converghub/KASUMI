import ImpactRelaxStop

/-! An open two-stream comparison cell. A prescribed total energy drain is shared equally. Momentum is relaxed at unit rate. The exchange law, mass, volume and temperature are checked in the finite-volume model. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def state (u B x a : ℝ) : Relax.Cell where
  m _ _ := 1
  u _ i _ := orient i * x
  E _ _ := 1 + (B + u^2 - a)/2
  T _ _ := 1 + (B + u^2 - a - x^2)/2

def port (b : ℝ) : OpenFV.Input Unit Bool Unit :=
  ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ _ => -(b/2)⟩

def operator (R : ℝ → ℝ) : Scheme Unit Empty Bool Unit :=
  ⟨fun _ => 1,fun _ => zero_lt_one,fun _ _ => Relax.flux,fun t _ => port (R t)⟩

theorem physical (ha : a ≤ B) (hx : |x| ≤ u) :
    Physical gas (operator R).V (state u B x a) := by
  have he := sq_le_sq.mpr (hx.trans (le_abs_self _))
  refine ⟨fun _ _ => zero_lt_one,fun _ _ => ?_,fun c i => ?_⟩
  · change 0 < 1 + (B + u^2 - a - x^2)/2
    linarith only [ha,he]
  cases i <;> simp [state,gas,PhaseDrag.sq,orient] <;> ring

theorem internal_eq (u B x a : ℝ) :
    internal (state u B x a) = 2+B+u^2-a-x^2 := by
  simp [internal,total,kinetic,state,orient,Fintype.sum_bool]
  ring

theorem source_eq (u B x a t : ℝ) :
    power (operator R) t (state u B x a) = 2*x^2 - R t := by
  change OpenFV.source (Relax.state u x) Relax.flux (port (R t)) = _
  simp [OpenFV.source,drag,Relax.heating,pressure,dissipation,OpenFV.boundary,OpenFV.push,
    port,Fintype.sum_bool]
  ring

theorem no_mass (b : ℝ) (c : Unit) (i : Bool) :
    massRate Relax.flux c i + (port b).m c i = 0 := Relax.no_mass _ _

theorem momentum (u B x a b : ℝ) (c : Unit) (i : Bool) (j : Unit) :
    momentumRate (state u B x a) Relax.flux c i j + (port b).p c i j = -(orient i*x) :=
  Relax.acceleration u x c i j

theorem exchange (u B x a b : ℝ) (c : Unit) (i : Bool) :
    energyRate (state u B x a) Relax.flux c i + (port b).E c i = -(b/2) := by
  have h := Relax.no_energy u x c i
  change energyRate (Relax.state u x) Relax.flux c i + 0 = 0 at h
  have he : energyRate (state u B x a) Relax.flux c i =
      energyRate (Relax.state u x) Relax.flux c i := by
    simp only [energyRate,PhaseDrag.lap,show Relax.flux.h c = fun _ _ => 0 from rfl,
      zero_mul,Finset.sum_const_zero,sub_zero]
    rfl
  rw [add_zero] at h
  rw [he,h,zero_add]
  rfl

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.physical
#print axioms Kasumi.Impact.Port.internal_eq
#print axioms Kasumi.Impact.Port.source_eq
#print axioms Kasumi.Impact.Port.no_mass
#print axioms Kasumi.Impact.Port.momentum
#print axioms Kasumi.Impact.Port.exchange
