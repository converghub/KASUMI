import ImpactDiffuseFrontShearOrdering

/-!
Projected shear characteristics. In the time versus axial-position plane, every incoming ray
reaches the shock at its unique crossing time and continues along a compressed outgoing ray.
Its relative speed is divided by r.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (l b y z t : ℝ) (x : X)

def position := D.speed*b + propagation D j l * (t-b)
def station : X := ![t,position D j l b t,y,z]

theorem travel : position D j l b t - D.speed*t = stretchX D j*l*(t-b) := by
  unfold position propagation
  ring

theorem meets : station D false l b y z b = station D true l b y z b ∧
    OnPlane D (station D j l b y z b) := by
  simp [station,position,OnPlane]

theorem before (hl : 0 < l) (ht : t < b) :
    level (Curved.shock D.speed) (station D false l b y z t) < 0 := by
  change position D false l b t - D.speed*t < 0
  rw [travel]
  exact mul_neg_of_pos_of_neg (mul_pos (stretch_pos D _) hl) (sub_neg.mpr ht)

theorem after (hl : 0 < l) (ht : b < t) :
    0 < level (Curved.shock D.speed) (station D true l b y z t) := by
  change 0 < position D true l b t - D.speed*t
  rw [travel]
  exact mul_pos (mul_pos (stretch_pos D _) hl) (sub_pos.mpr ht)

theorem ray_iff (hl : 0 < l) :
    phase D j l x = b ↔ x 1 = position D j l b (x 0) := by
  have he (a q : ℝ) : a-q = b ↔ q = a-b := by constructor <;> intro h <;> linarith
  rw [phase,he,div_eq_iff (mul_pos (stretch_pos D j) hl).ne']
  have ht := travel D j l b (x 0)
  constructor <;> intro h <;> linarith only [h,ht]

theorem ray_label (hl : 0 < l) :
    phase D j l (station D j l b y z t) = b :=
  (ray_iff D j l b _ hl).mpr rfl

theorem path_in (hl : 0 < l) (ht : t < b) :
    (select (mesh D P) (station D false l b y z t)).phase () = body D P false := by
  rw [selected,halves,select,if_pos (before D l b y z t hl ht).le]
  rfl

theorem path_out (hl : 0 < l) (ht : b < t) :
    (select (mesh D P) (station D true l b y z t)).phase () = body D P true := by
  rw [selected,halves,select,if_neg (not_le.mpr (after D l b y z t hl ht))]
  rfl

theorem speed_ratio :
    propagation D false l - D.speed = D.r*(propagation D true l - D.speed) := by
  simp [propagation,stretchX,←mul_assoc,D.r_pos.ne']

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.travel
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.meets
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.before
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.after
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.ray_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.ray_label
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.path_in
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.path_out
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.speed_ratio
