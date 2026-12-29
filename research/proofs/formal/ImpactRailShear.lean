import ImpactRailState

/-! Shear stress is carried jointly by the spring and the viscosity.
The cancellation occurs in the total yz traction, not in the heat. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

def rate := d.α * x 2
def shear : Mat := ![![0,0,0],![0,0,0],![0,rate d x,0]]
def stressYZ := a.ρ * d.ν * rate d x
def stressZZ := -a.p + a.ρ * (2 * modulus d b * angle d x ^ 2)
def tensor : Mat := ![![-a.p,0,0],![0,-a.p,stressYZ d a x],
  ![0,stressYZ d a x,stressZZ d a b x]]

theorem speed_smooth : ContDiff ℝ 1 (shearSpeed d b i) := 
  let ht := contDiff_apply ℝ ℝ (0 : Slot) (n := 1)
  let hy := contDiff_apply ℝ ℝ (2 : Slot) (n := 1)
  ((contDiff_const.mul (((hy.pow 2).div_const _).add (contDiff_const.mul ht))).add
    contDiff_const).add (contDiff_const.mul (contDiff_const.mul ht.neg.exp))

theorem angle_smooth : ContDiff ℝ 1 (angle d) := 
  (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot))).mul (contDiff_apply ℝ ℝ (2 : Slot))

theorem exported_smooth : ContDiff ℝ 1 (exported d b i) := 
  let ht := contDiff_apply ℝ ℝ (0 : Slot) (n := 1)
  let hy := contDiff_apply ℝ ℝ (2 : Slot) (n := 1)
  let hv : ContDiff ℝ 1 (visc d b) := contDiff_const.sub (contDiff_const.mul ht)
  let hq : ContDiff ℝ 1 (production d i) :=
    contDiff_const.mul ((contDiff_const.mul ht.neg.exp).pow 2)
  (((((hv.mul contDiff_const).mul (hy.pow 3)).div_const _).add (hq.mul hy)).add
    contDiff_const).add (((contDiff_const.mul ht).mul contDiff_const).div_const _)

theorem velocity_smooth (j : Axis) :
    ContDiff ℝ 1 (fun z => (body d a u J b i).v z j) := by
  fin_cases j
  · exact contDiff_const (c := u)
  · exact contDiff_const (c := (0 : ℝ))
  · exact speed_smooth d b i

theorem speed_dx (k : Slot) :
    dx k (shearSpeed d b i) x =
      (d.α * d.ν - sign i * drift d (x 0)) * basis k 0 + rate d x * basis k 2 := by
  have h := along ((speed_smooth d b i).differentiable le_rfl x) k
  have p := (((((film_coord x k 2).pow 2).div_const 2).add
    ((film_coord x k 0).const_mul d.ν)).const_mul d.α).add_const (offset d b)
  have q := (((film_coord x k 0).neg.exp.const_mul d.W).const_mul (sign i))
  rw [h.unique (p.add q),ray_zero]
  unfold drift rate
  ring

theorem angle_dx (k : Slot) :
    dx k (angle d) x = rate d x * basis k 0 + d.α * x 0 * basis k 2 := by
  have h := along ((angle_smooth d).differentiable le_rfl x) k
  rw [h.unique (((film_coord x k 0).const_mul d.α).mul (film_coord x k 2)),ray_zero]
  unfold rate
  ring

theorem gradient : grad (body d a u J b i) x = shear d x := by
  funext j l
  change grad (Pulse.body a.g a.ρ a.P u (shearSpeed d b i)) x j l = _
  rw [Pulse.gradient,speed_dx]
  fin_cases l <;> fin_cases j <;> simp +decide [shear,basis,Pi.single_apply]

theorem zero_work : reversible (body d a u J b i) x = 0 := by
  rw [reversible,gradient]
  simp [trace,shear,Fin.sum_univ_three]

theorem loss : viscosity (body d a u J b i) x = a.ρ * visc d b x * rate d x ^ 2 := by
  rw [viscosity,gradient]
  simp [body,diss,sym,shear,Fin.sum_univ_three]
  ring

theorem stress_tensor : stress (body d a u J b i) x = tensor d a b x := by
  funext j l
  rw [stress,gradient]
  simp only [body,reinforced_piola_tilt,tilt_stress]
  fin_cases j <;> fin_cases l <;>
    simp +decide [sym,shear,tensor,stressYZ,stressZZ,visc,angle,rate] <;> ring

theorem traction_smooth (j : Axis) (k : Slot) :
    ContDiff ℝ 1 (traction (body d a u J b i) j k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (c := (0 : ℝ))
  | succ l =>
    change ContDiff ℝ 1 (fun z => stress (body d a u J b i) z j l)
    have hy : ContDiff ℝ 1 (stressYZ d a) :=
      contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Slot)))
    have hz : ContDiff ℝ 1 (stressZZ d a b) :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.mul ((angle_smooth d).pow 2)))
    simp only [stress_tensor]
    fin_cases j <;> fin_cases l <;> simp [tensor] <;>
      first | exact hy | exact hz | exact contDiff_const

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.speed_smooth
#print axioms Kasumi.Impact.Atlas.Rail.angle_smooth
#print axioms Kasumi.Impact.Atlas.Rail.exported_smooth
#print axioms Kasumi.Impact.Atlas.Rail.velocity_smooth
#print axioms Kasumi.Impact.Atlas.Rail.speed_dx
#print axioms Kasumi.Impact.Atlas.Rail.angle_dx
#print axioms Kasumi.Impact.Atlas.Rail.gradient
#print axioms Kasumi.Impact.Atlas.Rail.zero_work
#print axioms Kasumi.Impact.Atlas.Rail.loss
#print axioms Kasumi.Impact.Atlas.Rail.stress_tensor
#print axioms Kasumi.Impact.Atlas.Rail.traction_smooth
