import WallLedgerSupport

/-! A prescribed outlet or an inlet is represented by a nonzero load.
The exterior is a single extra vertex with the opposite total load. -/
noncomputable section
namespace Kasumi.CaseForce
open Kasumi.PressureWork Kasumi.WallLedger

variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

theorem load_Q (h : Vec E) : B g (Q g h) = B g h := by
  rw [q_value,gauge_solves]

theorem stationary_Q (h : Vec E) : sqN (R g) (Q g h) = bil (R g) (Q g h) h := by
  rw [sqN,q_value,adjoint,adjoint,gauge_solves]

theorem sees {x y : Vec E} (h : Vec E) (hc : B g x = B g y) :
    bil (R g) (Q g h) x = bil (R g) (Q g h) y := by
  rw [q_value,adjoint,adjoint,hc]

theorem normal_test (h : Vec E) (z : Vec V) :
    bil (R g) (Q g h) (J g z) = dot V z (B g h) := by
  rw [commute,adjoint,load_Q]

def target (q h : Vec E) := q - Q g h

theorem target_load {q h : Vec E} {b : Vec V} (hr : B g h = B g q-b) :
    B g (target g q h) = b := by
  rw [target,map_sub,load_Q,hr]
  abel

theorem target_gradient (u h : Vec E) (p : Vec V) :
    u - target g (u-J g p) h = J g (p+gauge g h) := by
  rw [target,map_add,q_value]
  abel

theorem affine_nearest (u h y : Vec E) (p b : Vec V)
    (hr : B g h = B g (u-J g p)-b) (hy : B g y = b) :
    let s := target g (u-J g p) h
    sqN (R g) (u-y) = sqN (R g) (u-s) + sqN (R g) (s-y) := by
  let s := target g (u-J g p) h
  have hs : B g (s-y)=0 := by rw [map_sub,target_load g hr,hy,sub_self]
  have hz : bil (R g) (u-s) (s-y) = 0 := by
    rw [show u-s=J g (p+gauge g h) from target_gradient g u h p,adjoint,hs,map_zero]
  rw [show u-y=u-s+(s-y) by abel,sq_add,hz]
  dsimp [s]
  ring

theorem affine_unique (u h y : Vec E) (p b : Vec V)
    (hr : B g h = B g (u-J g p)-b) (hy : B g y = b) :
    let s := target g (u-J g p) h
    sqN (R g) (u-y) ≤ sqN (R g) (u-s) ↔ s=y := by
  dsimp only
  constructor
  · intro hl
    rw [affine_nearest g u h y p b hr hy] at hl
    by_contra hn
    linarith only [hl,sq_pos _ _ (R_pos g) (sub_ne_zero.mpr hn)]
  intro hsy
  rw [hsy]

theorem band (h a : Vec E) :
    (2*bil (R g) (Q g h) a-bil (R g) h a)^2 ≤ sqN (R g) h * sqN (R g) a := by
  have hc : reaches (R g) h a (bil (R g) (Q g h) h) (bil (R g) (Q g h) a) := by
    refine ⟨beam (R g) (Q g h) (R_pos g),?_,?_⟩ <;>
      rw [realizes _ _ _ (R_pos g) (stationary_Q g h)]
  exact (hits _ _ _ (R_pos g) hc).2.2.1

end Kasumi.CaseForce
#print axioms Kasumi.CaseForce.load_Q
#print axioms Kasumi.CaseForce.stationary_Q
#print axioms Kasumi.CaseForce.sees
#print axioms Kasumi.CaseForce.normal_test
#print axioms Kasumi.CaseForce.target_load
#print axioms Kasumi.CaseForce.target_gradient
#print axioms Kasumi.CaseForce.affine_nearest
#print axioms Kasumi.CaseForce.affine_unique
#print axioms Kasumi.CaseForce.band
