import CaseForceSupport

noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger

variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

def dualSq (q h v k : Vec E) (z : Vec V) : Reading E :=
  ⟨sqN (R g) (v-target g q h),
   sqN (R g) (v-q)+2*dot V z (B g h),(2:ℝ) • k-h⟩

theorem dual_error {q h v k : Vec E} {z b : Vec V}
    (hr : B g h = B g q-b) (hk : B g k = B g v-b-B g (J g z)) :
    consistent g h (dualSq g q h v k z) := by
  have he : B g (v-q) = B g (k + J g z - h) := by
    rw [map_sub,map_sub,map_add,hr,hk]; abel
  have hw := sees g h he
  rw [map_sub (bil (R g) (Q g h)) (k+J g z) h,map_add,normal_test,map_sub] at hw
  have hy := error_read g q h v
  simp only [consistent,dualSq,errorSq,map_sub,map_add,map_smul,smul_eq_mul] at hy ⊢
  linarith only [hw,hy]

theorem compare_force (h q v l m : Vec E) (z : Vec V)
    (hd : B g m = B g (W g l)-B g (J g z))
    (measurement : Vec E → ℝ)
    (hl : ∀ x y, measurement x-measurement y = dot E l (x-y)) :
    consistent g h {linear g q h v l m z with value := measurement v-measurement (target g q h)} := by
  rw [hl]
  exact linear_read g q h v l m z hd

theorem audit {q h v k j : Vec E} {b z t : Vec V}
    (hr : B g h = B g q-b) (hb : B g k = b-B g (J g z))
    (hv : B g j = B g v-b-B g (J g t))
    (l m : Vec E) (p : Vec V) (hd : B g m = B g (W g l)-B g (J g p))
    (α β γ : ℝ) :
    let r := mix (mix (signed g q h v k z) (dualSq g q h v j t) α β)
      (linear g q h v l m p) 1 γ
    (2*(r.value-r.base)-bil (R g) h r.response)^2 ≤ sqN (R g) h * sqN (R g) r.response :=
  enclose g (combine g (combine g (kinetic_read g v hr hb) (dual_error g hr hv) α β)
    (linear_read g q h v l m p hd) 1 γ)

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.dual_error
#print axioms Kasumi.CaseForce.compare_force
#print axioms Kasumi.CaseForce.audit
