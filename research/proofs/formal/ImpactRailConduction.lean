import ImpactRailInterior

/-! Heat capacity is transported. Heat is conducted down the actual
temperature gradient, and the two mechanical branches use the same law. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

def capacity := a.g.cv / factor i x
def cond := a.ρ * exported d b i x / temperature a

theorem capacity_pos (hy : x 2 < 2) : 0 < capacity a i x :=
  div_pos a.g.capacity (factor_pos i x hy)

theorem cond_pos (hx : x ∈ domain d) (hy : 0 < x 2) : 0 < cond d a b i x :=
  div_pos (mul_pos a.density (exported_pos d b i x hx hy)) (temperature_pos a)

theorem factor_smooth : ContDiff ℝ 1 (factor i) :=
  (contDiff_const.sub (contDiff_apply ℝ ℝ (2 : Slot))).add contDiff_const

theorem temp_smooth : ContDiff ℝ 1 (body d a u J b i).θ :=
  contDiff_const.mul (factor_smooth i)

theorem temp_dx (k : Slot) :
    dx k (body d a u J b i).θ x = -temperature a * basis k 2 := by
  have h := along ((temp_smooth d a u J b i).differentiable le_rfl x) k
  exact h.unique (((((film_coord x k 2).const_sub 4).add_const (sign i)).const_mul
    (temperature a)).congr_deriv (by ring))

theorem fourier (j : Axis) :
    (body d a u J b i).q x j = -cond d a b i x * dx j.succ (body d a u J b i).θ x := by
  rw [temp_dx]
  fin_cases j <;> simp +decide [basis,Pi.single_apply,body,cond,
    div_mul_cancel₀ _ (temperature_pos a).ne']

theorem label_diff (hy : x 2 < 2) (c : ℝ) :
    DifferentiableAt ℝ (fun z => c / factor i z) x :=
  (contDiffAt_const.div (factor_smooth i).contDiffAt
    (factor_pos i x hy).ne').differentiableAt le_rfl

theorem label_fixed (hy : x 2 < 2) (c : ℝ) (k : Slot) (hk : k ≠ 2) :
    dx k (fun z => c / factor i z) x = 0 := by
  apply Crossing.unchanged x (label_diff i x hy c)
  intro t
  simp [factor,ray,basis,Pi.single_apply,hk,Ne.symm hk]

theorem label_transport (hy : x 2 < 2) (c : ℝ) :
    divergence (fun k z => mass (body d a u J b i) k z * (c / factor i z)) x = 0 := by
  rw [convection d a u J b i x _ (label_diff i x hy c)]
  simp only [Pulse.material,label_fixed i x hy c 0 (by decide),
    label_fixed i x hy c 1 (by decide),label_fixed i x hy c 3 (by decide),mul_zero,add_zero]

theorem advected (hy : x 2 < 2) :
    divergence (fun k z => mass (body d a u J b i) k z * capacity a i z) x = 0 ∧
    divergence (fun k z => mass (body d a u J b i) k z * entropy a (factor i z)) x = 0 :=
  ⟨label_transport d a u J b i x hy _,label_transport d a u J b i x hy _⟩

theorem closure (hy : x 2 < 2) :
    let B := body d a u J b i
    B.p x = (a.g.γ - 1) * B.ρ x * (B.e x - a.g.q) - a.g.γ * a.g.pInf ∧
    B.e x = capacity a i x * B.θ x + a.g.pInf / B.ρ x + a.g.q := by
  have hr := a.density
  have hg := sub_pos.mpr a.g.exponent
  have hc := a.g.capacity
  have ht := factor_pos i x hy
  simp only [body,internal,capacity,temperature,Fluid.P]
  constructor <;> field_simp <;> ring

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.capacity_pos
#print axioms Kasumi.Impact.Atlas.Rail.cond_pos
#print axioms Kasumi.Impact.Atlas.Rail.factor_smooth
#print axioms Kasumi.Impact.Atlas.Rail.temp_smooth
#print axioms Kasumi.Impact.Atlas.Rail.temp_dx
#print axioms Kasumi.Impact.Atlas.Rail.fourier
#print axioms Kasumi.Impact.Atlas.Rail.label_diff
#print axioms Kasumi.Impact.Atlas.Rail.label_fixed
#print axioms Kasumi.Impact.Atlas.Rail.label_transport
#print axioms Kasumi.Impact.Atlas.Rail.advected
#print axioms Kasumi.Impact.Atlas.Rail.closure
