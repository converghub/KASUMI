import CaseForceFlow

/-! The same normal projection controls the kinetic discrepancy, the
squared error of the stored field, and every linear observation. -/
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

structure Reading (E : Type*) where
  value : ℝ
  base : ℝ
  response : Vec E

def consistent (h : Vec E) (m : Reading E) : Prop :=
  m.value = m.base + bil (R g) (Q g h) m.response

def signed (q h v k : Vec E) (z : Vec V) : Reading E :=
  ⟨sqN (R g) v - sqN (R g) (target g q h),
   sqN (R g) v - sqN (R g) q + 2*dot V z (B g h), h + (2:ℝ) • k⟩

theorem kinetic_read {q h k : Vec E} (v : Vec E) {b z : Vec V}
    (hr : B g h = B g q-b) (hb : B g k = b-B g (J g z)) :
    consistent g h (signed g q h v k z) := by
  have he : B g q = B g (h+k+J g z) := by
    rw [map_add,map_add,hr,hb]; abel
  have hw := sees g h he
  rw [map_add,map_add,normal_test,←stationary_Q] at hw
  simp only [consistent,signed,target,sq_sub,map_add,map_smul,smul_eq_mul]
  rw [commute _ q, ←stationary_Q]
  linarith only [hw]

def errorSq (q h v : Vec E) : Reading E :=
  ⟨sqN (R g) (v-target g q h),sqN (R g) (v-q),h+(2:ℝ) • (v-q)⟩

theorem error_read (q h v : Vec E) : consistent g h (errorSq g q h v) := by
  simp only [consistent,errorSq,target,sub_sub_eq_add_sub]
  rw [show v+Q g h-q=Q g h+(v-q) by abel,sq_add,map_add,map_smul,smul_eq_mul,stationary_Q]
  ring

def linear (q h v l m : Vec E) (z : Vec V) : Reading E :=
  ⟨dot E l (v-target g q h),dot E l (v-q)+dot V z (B g h),m⟩

theorem linear_read (q h v l m : Vec E) (z : Vec V)
    (hd : B g m = B g (W g l)-B g (J g z)) :
    consistent g h (linear g q h v l m z) := by
  have he : B g (W g l)=B g (m+J g z) := by rw [map_add,hd]; abel
  have hw := sees g h he
  rw [map_add,normal_test,commute _ _ (W g l),constitutive] at hw
  simp only [consistent,linear,target]
  rw [show v-(q-Q g h)=v-q+Q g h by abel,map_add,hw]
  ring

def mix (r s : Reading E) (a b : ℝ) : Reading E :=
  ⟨a*r.value+b*s.value,a*r.base+b*s.base,a • r.response + b • s.response⟩

theorem combine {r s : Reading E} {h : Vec E} (hr : consistent g h r)
    (hs : consistent g h s) (a b : ℝ) : consistent g h (mix r s a b) := by
  unfold consistent at *
  simp only [mix,hr,hs,map_add,map_smul,smul_eq_mul]
  ring

theorem enclose {h : Vec E} {r : Reading E} (hr : consistent g h r) :
    (2*(r.value-r.base) - bil (R g) h r.response)^2 ≤
      sqN (R g) h * sqN (R g) r.response := by
  rw [hr,add_sub_cancel_left]
  exact band g h _

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.kinetic_read
#print axioms Kasumi.CaseForce.error_read
#print axioms Kasumi.CaseForce.linear_read
#print axioms Kasumi.CaseForce.combine
#print axioms Kasumi.CaseForce.enclose
