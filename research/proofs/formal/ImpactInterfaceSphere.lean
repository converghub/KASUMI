import ImpactInterfaceUniform

/-! A translating sphere. The level, its normal, the speed, and curvature
are computed from spacetime derivatives. The field in each phase is
constant. Surface tension appears as a pressure excess 2 γ / R. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def offset (c v : Vec) (x : X) : Vec := fun i => x i.succ - c i - x 0 * v i
def sphereNormal (c v : Vec) (R : ℝ) (x : X) : Vec := fun i => offset c v x i / R
def level (c v : Vec) (R : ℝ) (x : X) :=
  (dot (offset c v x) (offset c v x) - R^2) / (2 * R)

def curvature (n : X → Vec) (x : X) :=
  Contact.surfaceDiv (n x) (fun i j => dx j.succ (fun y => n y i) x)

variable (c v : Vec) (R : ℝ) (x : X)

theorem offset_diff (i : Axis) : DifferentiableAt ℝ (fun y => offset c v y i) x :=
  ((differentiableAt_apply i.succ x).sub_const _).sub ((differentiableAt_apply 0 x).mul_const _)

theorem offset_rate (k : Slot) (i : Axis) :
    HasDerivAt (fun s => offset c v (ray k x s) i)
      (basis k i.succ - basis k 0 * v i) 0 := by
  have h (j : Slot) : HasDerivAt (fun s => ray k x s j) (basis k j) 0 := by
    simpa [ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (basis k j)).const_add (x j)
  exact ((h i.succ).sub_const _).sub ((h 0).mul_const _)

theorem level_rate (k : Slot) :
    dx k (level c v R) x =
      (∑ i, sphereNormal c v R x i * (basis k i.succ - basis k 0 * v i)) := by
  have h (i : Axis) := offset_rate c v x k i
  have hd : DifferentiableAt ℝ (level c v R) x := by
    unfold level dot
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul_const
    apply DifferentiableAt.sub_const
    exact DifferentiableAt.sum (u:=univ) fun i _ => (offset_diff c v x i).mul (offset_diff c v x i)
  have hq := (((HasDerivAt.sum (u:=univ) fun i _ => (h i).mul (h i)).sub_const
    (R^2)).div_const (2*R))
  rw [(along hd k).unique hq,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [ray_zero,sphereNormal]
  ring

theorem level_normal (j : Axis) : dx j.succ (level c v R) x = sphereNormal c v R x j := by
  simp [level_rate,basis,Pi.single_apply,mul_ite]

theorem level_speed : dx 0 (level c v R) x = -dot (sphereNormal c v R x) v := by
  simp [level_rate,basis,Pi.single_apply,dot,sum_neg_distrib]

theorem normal_derivative (i j : Axis) :
    dx j.succ (fun y => sphereNormal c v R y i) x = eye i j / R := by
  have hd : DifferentiableAt ℝ (fun y => sphereNormal c v R y i) x := by
    simp only [sphereNormal,div_eq_mul_inv]
    exact (offset_diff c v x i).mul_const _
  rw [(along hd j.succ).unique ((offset_rate c v x j.succ i).div_const R)]
  simp [basis,Pi.single_apply,eye]

theorem sphere_unit (hR : 0 < R) (hx : level c v R x = 0) :
    dot (sphereNormal c v R x) (sphereNormal c v R x) = 1 := by
  have h : dot (offset c v x) (offset c v x) = R^2 := by
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp hx).resolve_right (by positivity)
  simp only [sphereNormal,dot,div_mul_div_comm,←sum_div,←pow_two R]
  exact (div_eq_iff (by positivity : R^2 ≠ 0)).mpr (h.trans (one_mul _).symm)

theorem sphere_curvature (hR : 0 < R) (hx : level c v R x = 0) :
    curvature (sphereNormal c v R) x = 2 / R := by
  let n := sphereNormal c v R x
  have hd (i : Axis) : dot (fun j => eye i j / R) n = n i / R := by
    simp [dot,eye,ite_div,ite_mul,div_eq_mul_inv,mul_comm (R⁻¹)]
  have hs (i : Axis) : n i * (n i / R) = n i * n i / R := by ring
  have hu : (∑ i, n i * n i) = 1 := sphere_unit c v R x hR hx
  simp only [curvature,normal_derivative,Contact.surfaceDiv]
  change (∑ i, (eye i i / R - n i * dot (fun j => eye i j / R) n)) = 2 / R
  simp only [hd,hs,sum_sub_distrib,←sum_div,hu]
  simp only [eye,if_true,Fin.sum_univ_three]
  ring

theorem sphere_balance (hR : 0 < R) (hx : level c v R x = 0)
    {ρL ρR γ : ℝ} (hL : 0 < ρL) (hρ : 0 < ρR) (hγ : 0 ≤ γ) (θ p : ℝ) :
    let l := resting ρL θ (p + γ * (2 / R)) v
    let r := resting ρR θ p v
    let n := sphereNormal c v R x
    let D := -dx 0 (level c v R) x
    let κ := curvature (sphereNormal c v R) x
    Equations l x 0 0 ∧ Equations r x 0 0 ∧
    dot n n = 1 ∧ (∀ j : Axis, dx j.succ (level c v R) x = n j) ∧
    Seam.Joint l r x n D 0 0 0 ∧
    Law l r x n D 0 0 0 (capillary n γ κ) (surfacePower D γ κ) := by
  have hn := sphere_unit c v R x hR hx
  refine ⟨resting_equations hL x,resting_equations hρ x,hn,level_normal c v R x,?_⟩
  dsimp only
  rw [level_speed,neg_neg,sphere_curvature c v R x hR hx]
  exact membrane_jump hL hρ hγ hn x

/-- A static sphere has nonzero normal momentum jump and zero energy
jump. Thus even an existing material seam cannot be given zero load by
default. -/
theorem static_sphere (hR : 0 < R) (hx : level c 0 R x = 0)
    {ρL ρR γ : ℝ} (hL : 0 < ρL) (hρ : 0 < ρR) (hγ : 0 < γ) (θ p : ℝ) :
    let l := resting ρL θ (p + γ * (2 / R)) 0
    let r := resting ρR θ p 0
    let n := sphereNormal c 0 R x
    Seam.Joint l r x n 0 0 0 0 ∧ normal (total r) x n 0 = normal (total l) x n 0 ∧
    dot (fun i => normal (momentum r i) x n 0 - normal (momentum l i) x n 0) n < 0 := by
  obtain ⟨_,_,hn,_,hj,hl⟩ := sphere_balance c 0 R x hR hx hL hρ hγ.le θ p
  have hd : -dx 0 (level c 0 R) x = 0 := by simp [level_speed,dot]
  rw [hd,sphere_curvature c 0 R x hR hx] at hl
  rw [hd] at hj
  obtain ⟨_,hm,ht,_⟩ := jump hn hl
  refine ⟨hj,sub_eq_zero.mp (by simpa [surfacePower] using ht),?_⟩
  rw [funext hm]
  have ht' : dot (capillary (sphereNormal c 0 R x) γ (2 / R)) (sphereNormal c 0 R x) =
      -(γ * (2 / R)) * dot (sphereNormal c 0 R x) (sphereNormal c 0 R x) := by
    simp only [dot,capillary,mul_assoc,mul_sum]
  rw [ht',hn,mul_one]
  exact neg_neg_of_pos (by positivity)

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.offset_diff
#print axioms Kasumi.Impact.Interface.offset_rate
#print axioms Kasumi.Impact.Interface.level_rate
#print axioms Kasumi.Impact.Interface.level_normal
#print axioms Kasumi.Impact.Interface.level_speed
#print axioms Kasumi.Impact.Interface.normal_derivative
#print axioms Kasumi.Impact.Interface.sphere_unit
#print axioms Kasumi.Impact.Interface.sphere_curvature
#print axioms Kasumi.Impact.Interface.sphere_balance
#print axioms Kasumi.Impact.Interface.static_sphere
