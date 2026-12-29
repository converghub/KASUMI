import ImpactRailSeam

/-! Full traction, heat flux and power continuity along both material planes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)
open Crossing (Profile Params Side)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

def slip := a.ρ * d.ν * d.α * d.V
def friction := a.ρ * d.ν * d.α / d.V

theorem slip_pos : 0 < slip d a :=
  mul_pos (mul_pos (mul_pos a.density d.viscosity) d.shear) d.slip

theorem friction_pos : 0 < friction d a :=
  div_pos (mul_pos (mul_pos a.density d.viscosity) d.shear) d.slip

theorem transverse_force :
    Interface.force (body d a u J b i) x transverse = traction (stressYZ d a x) a.p := by
  funext j
  rw [Interface.force,stress_tensor]
  fin_cases j <;> simp [dot,transverse,traction,tensor,Fin.sum_univ_three]

theorem slip_velocity :
    (body d a u J true i).v x 2 - (body d a u J false i).v x 2 = d.V := by
  simp [body,axial,shearSpeed,offset]

theorem slip_jump (hy : x 2 = 1) :
    (body d a u J true i).q x 1 - (body d a u J false i).q x 1 = slip d a := by
  simp [body,exported,hy,offset,modulus,visc,slip]
  ring

theorem slide (hy : x 2 = 1) (γ : ℝ) (hγ : 0 ≤ γ) :
    Contact.Law (seam (body d a u J false i) (body d a u J true i) x (friction d a) γ) := by
  refine contact (friction_pos d a).le hγ a.density a.density rfl rfl
    (transverse_force _ _ _ _ _ _ _) (transverse_force _ _ _ _ _ _ _) ?_ ?_ ?_
  · simp [body,axial]
  · rw [slip_velocity,friction,div_mul_cancel₀ _ d.slip.ne',stressYZ,rate,hy,mul_one]
  rw [slip_velocity,slip_jump d a u J i x hy,stressYZ,rate,hy,mul_one]
  rfl

theorem slide_law (hy : x 2 = 1) :
    Interface.Law (body d a u J false i) (body d a u J true i) x transverse 0
      0 0 (slip d a) 0 0 := by
  rw [←slip_jump d a u J i x hy]
  exact seam_law (slide d a u J i x hy 1 zero_le_one)

theorem dry (hy : x 2 = 0) : (body d a u J false i).q x 1 = 0 := by
  simp [body,exported,hy,offset,modulus]

variable (f : Profile) (p : Params) (s : Side) (D : ℝ)

theorem air_force : Interface.force (Crossing.branch f p s D) x transverse =
    traction 0 s.p := by
  funext j
  change Contact.traction transverse (Curved.traceGas f p s D x) j = _
  rw [Curved.force_gas]
  fin_cases j <;> simp [traction,transverse]

theorem free (hy : x 2 = 0) (hp : a.p = s.p) (γ : ℝ) (hγ : 0 ≤ γ) :
    Contact.Law (seam (Crossing.branch f p s D) (body d a u J false i) x 0 γ) := by
  have hr := transverse_force d a u J false i x
  rw [stressYZ,rate,hy,mul_zero,mul_zero,hp] at hr
  refine contact le_rfl hγ (Crossing.rho_pos f s x) a.density ?_ rfl
    (air_force _ _ _ _ _) hr (zero_mul _) (zero_mul _) ?_
  · simp [Crossing.branch,Crossing.ν]
  rw [dry d a u J i x hy,zero_mul]
  exact sub_zero 0

theorem free_law (hy : x 2 = 0) (hp : a.p = s.p) :
    Interface.Law (Crossing.branch f p s D) (body d a u J false i) x transverse 0
      0 0 0 0 0 := by
  have h := seam_law (free d a u J i x f p s D hy hp 1 zero_le_one)
  rw [dry d a u J i x hy,show (Crossing.branch f p s D).q x 1 = 0 from rfl,sub_zero] at h
  exact h

theorem slide_pair (hy : x 2 = 1) (c : Fluid) (hr : c.ρ = a.ρ) (hp : c.p = a.p) :
    Interface.Law (body d a u J false i) (body d c u J true i) x transverse 0
      0 0 (slip d a) 0 0 := by
  have hq : (body d c u J true i).q x 1 - (body d a u J false i).q x 1 = slip d a := by
    have h := slip_jump d a u J i x hy
    change c.ρ * exported d true i x - _ = _
    rw [hr]
    exact h
  have ht := transverse_force d c u J true i x
  rw [stressYZ,hr,hp] at ht
  have hv : (body d c u J true i).v x 2 - (body d a u J false i).v x 2 = d.V :=
    slip_velocity d a u J i x
  rw [←hq]
  apply seam_law (β := friction d a) (γ := 1)
  refine contact (friction_pos d a).le zero_le_one a.density c.density rfl rfl
    (transverse_force d a u J false i x) ht ?_ ?_ ?_
  · simp [body,axial]
  · rw [hv,friction,div_mul_cancel₀ _ d.slip.ne',stressYZ,rate,hy,mul_one]
  rw [hv,hq,stressYZ,rate,hy,mul_one]
  rfl

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.slip_pos
#print axioms Kasumi.Impact.Atlas.Rail.friction_pos
#print axioms Kasumi.Impact.Atlas.Rail.transverse_force
#print axioms Kasumi.Impact.Atlas.Rail.slip_velocity
#print axioms Kasumi.Impact.Atlas.Rail.slip_jump
#print axioms Kasumi.Impact.Atlas.Rail.slide
#print axioms Kasumi.Impact.Atlas.Rail.slide_law
#print axioms Kasumi.Impact.Atlas.Rail.dry
#print axioms Kasumi.Impact.Atlas.Rail.air_force
#print axioms Kasumi.Impact.Atlas.Rail.free
#print axioms Kasumi.Impact.Atlas.Rail.free_law
#print axioms Kasumi.Impact.Atlas.Rail.slide_pair
