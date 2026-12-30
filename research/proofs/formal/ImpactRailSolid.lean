import ImpactRailRankOne

/-! Material Hugoniot, strict entropy jump and separation of the two
caloric contributions across the strained solid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

variable {δ : ℝ}

theorem hugoniot (hδ : 0 ≤ δ) :
    let A := body d a u 1 b i
    let B := body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i
    B.e x - A.e x + (B.W (B.F x) - A.W (A.F x)) =
      (Interface.work A B A x + Interface.work A B B x)/2 := by
  dsimp only
  rw [stored_energy,stored_energy,sub_self,add_zero]
  apply mul_left_cancel₀ (a.Z_pos hδ).ne'
  rw [←mul_div_assoc,mul_add (a.Z δ) (Interface.work _ _ _ _),incremental,incremental]
  change a.Z δ * (internal (a.post δ hδ) - internal a) =
    (a.p * a.v δ + (a.p+δ) * a.v δ)/2
  rw [energy_rise a hδ,add_sub_cancel_left,mul_div_cancel₀ _ (a.Z_pos hδ).ne',Fluid.input]
  ring

theorem strict_entropy (hδ : 0 < δ) (hy : x 2 < 2) :
    0 < Interface.rate (body d a u 1 b i) x axis (u-a.s δ) *
      (entropy (a.post δ hδ.le) (factor i x) - entropy a (factor i x)) := by
  rw [pre_flux,entropy_rise]
  exact mul_pos (a.Z_pos hδ.le) (div_pos (mul_pos (a.σ_pos hδ) a.g.capacity)
    (factor_pos i x hy))

theorem solid_front (hδ : 0 < δ) (hy : x 2 < 2) :
    Interface.SolidFront (body d a u 1 true i)
      (body d (a.post δ hδ.le) (u-a.v δ) (a.r δ)⁻¹ true i) x axis (u-a.s δ)
      (thermalEOS a.g (factor_pos i x hy)) (entropy a (factor i x))
      (entropy (a.post δ hδ.le) (factor i x)) := by
  refine ⟨solid d a u 1 i x one_pos hy,solid d (a.post δ hδ.le) _ _ i x
    (inv_pos.mpr (a.r_pos hδ.le)) hy,reinforced_potential _,rfl,rfl,?_,
    reference_post d a u true i x hδ.le,?_,?_,hadamard d a u true i x hδ.le,
    impulse_jump d a u true i x hδ.le,hugoniot d a u true i x hδ.le,
    (strict_entropy d a u true i x hδ hy).le⟩
  · simp only [body,tilt_jac,Fluid.post,mul_assoc,mul_inv_cancel₀ (a.r_pos hδ.le).ne']
  · rw [pre_flux]
    exact (a.Z_pos hδ.le).ne'
  rw [pre_flux,post_flux]

theorem solid_law (hδ : 0 < δ) (hy : x 2 < 2) :
    Interface.Law (body d a u 1 true i)
      (body d (a.post δ hδ.le) (u-a.v δ) (a.r δ)⁻¹ true i) x axis (u-a.s δ)
        (a.work δ) (a.heat δ) 0 0 0 := by
  have h := Interface.Law.solid (solid_front d a u i x hδ hy)
  rw [Interface.isentropic,Interface.heating,pre_flux] at h
  simp only [if_pos (a.Z_pos hδ.le).le,Interface.volume] at h
  rw [←reversible_jump a (factor_pos i x hy) hδ.le,←thermal_jump a (factor_pos i x hy) hδ.le]
  exact h

theorem longitudinal (hδ : 0 < δ) (hy : x 2 < 2) :
    Interface.Law (body d a u 1 b i)
      (body d (a.post δ hδ.le) (u-a.v δ) (a.r δ)⁻¹ b i) x axis (u-a.s δ)
        (a.work δ) (a.heat δ) 0 0 0 := by
  cases b
  · exact liquid_front d a u i x hδ
  exact solid_law d a u i x hδ hy

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.hugoniot
#print axioms Kasumi.Impact.Atlas.Rail.strict_entropy
#print axioms Kasumi.Impact.Atlas.Rail.solid_front
#print axioms Kasumi.Impact.Atlas.Rail.solid_law
#print axioms Kasumi.Impact.Atlas.Rail.longitudinal
