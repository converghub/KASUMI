import ImpactPopulationDiffuse

/-!
One fixed two-parameter material, arbitrary incident shock-relative Mach number M > 1, and
independent laboratory velocity. The specific volumes are 1 and 1/r. The mass flux m = c(2r+1)
equals 3cM.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

structure Medium where
  c : ℝ
  B : ℝ
  c_pos : 0 < c
  B_pos : 0 < B

structure Regime extends Medium where
  mach : ℝ
  speed : ℝ
  compressive : 1 < mach

variable (D : Regime)

def Regime.k := D.c^2
def Regime.A := 4*D.k
def Regime.r := (3*D.mach-1)/2
def Regime.m := D.c * (2*D.r+1)
def Regime.gain := 2*D.k*(D.r-1)^3/D.r
def Regime.scale := 8*D.gain/D.B
def Regime.heating := D.m*D.gain
def Regime.work := D.m*(D.A*(D.r-1))
def Regime.input := D.work + D.heating

namespace Regime

theorem mach_pos : 0 < D.mach := one_pos.trans D.compressive

theorem r_gt : 1 < D.r := by unfold Regime.r; linarith only [D.compressive]

theorem r_pos : 0 < D.r := one_pos.trans D.r_gt

theorem k_pos : 0 < D.k := sq_pos_of_pos D.c_pos

theorem A_pos : 0 < D.A := mul_pos (by norm_num) D.k_pos

theorem m_pos : 0 < D.m :=
  mul_pos D.c_pos (add_pos (mul_pos (by norm_num) D.r_pos) one_pos)

theorem gain_pos : 0 < D.gain :=
  div_pos (mul_pos (mul_pos (by norm_num) D.k_pos)
    (pow_pos (sub_pos.mpr D.r_gt) _)) D.r_pos

theorem scale_pos : 0 < D.scale :=
  div_pos (mul_pos (by norm_num) D.gain_pos) D.B_pos

theorem heat_pos : 0 < D.heating := mul_pos D.m_pos D.gain_pos

theorem work_pos : 0 < D.work :=
  mul_pos D.m_pos (mul_pos D.A_pos (sub_pos.mpr D.r_gt))

theorem scaled : D.B*(D.scale*(1/8)) = D.gain := by
  unfold Regime.scale
  have hb := D.B_pos.ne'
  field_simp
  ring

theorem traction :
    D.k * (D.r⁻¹-1) - (D.A/(D.r⁻¹)^2 - D.A) = D.m * (D.m*D.r⁻¹ - D.m) := by
  unfold Regime.A Regime.m Regime.k
  have hr := D.r_pos.ne'
  field_simp
  ring

theorem hugoniot :
    D.A*(D.r-1) + D.gain = (D.A + D.A/(D.r⁻¹)^2)*(1-D.r⁻¹)/2 := by
  unfold Regime.gain Regime.A
  have hr := D.r_pos.ne'
  field_simp
  ring

theorem acoustic : D.k + 2*D.A = (3*D.c)^2 := by
  unfold Regime.A Regime.k
  ring

theorem mass : D.m = 3*D.c*D.mach := by unfold Regime.m Regime.r; ring

theorem supersonic : (3*D.c)^2 < D.m^2 := by
  rw [D.mass]
  have hc := D.c_pos
  exact pow_lt_pow_left₀ (lt_mul_of_one_lt_right (by positivity) D.compressive)
    (by positivity) (by norm_num)

theorem shear : D.k < D.m^2 :=
  lt_trans (lt_add_of_pos_right _ (mul_pos (by norm_num) D.A_pos))
    (D.acoustic.trans_lt D.supersonic)

theorem downstream : D.m^2 < D.k + 2*D.A/(D.r⁻¹)^3 := by
  have hr : 0 < 4*D.k*D.r*(2*D.r+1)*(D.r-1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) D.k_pos) D.r_pos)
      (add_pos (mul_pos (by norm_num) D.r_pos) one_pos)) (sub_pos.mpr D.r_gt)
  apply sub_pos.mp
  rw [show D.k + 2*D.A/(D.r⁻¹)^3 - D.m^2 = 4*D.k*D.r*(2*D.r+1)*(D.r-1) by
    unfold Regime.A Regime.m Regime.k
    rw [inv_pow,div_inv_eq_mul]
    ring]
  exact hr

end Regime

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.mach_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.r_gt
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.r_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.k_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.A_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.m_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.gain_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.scale_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.heat_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.work_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.scaled
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.traction
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.hugoniot
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.acoustic
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.mass
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.supersonic
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Regime.downstream
