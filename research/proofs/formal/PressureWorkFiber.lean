import PressureWorkModes
import PressureWorkCertificate

/-! All saved fluxes of the same divergence form an affine family with an exact orthogonal defect split. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)
variable (f : Vec E) {z : Vec E} (hz : Cyclic g z)

def core := longitudinal g (defect g u p f)
def anchor := corrected g u p + core g u p f
def increment (z : Vec E) := -bil (R g) (circulation g u) z - sqN (R g) z/2

theorem center_defect (z : Vec E) :
    defect g u p (anchor g u p f+z) = core g u p f+z := by
  rw [anchor,defect,corrected]
  abel

theorem center_balance : B g (anchor g u p f)=B g f := by
  rw [anchor,map_add,core,same_load,corrected,defect,map_sub,map_add,map_sub]
  abel

theorem common_balance (y : Vec E) :
    balance g p y=balance g p f ↔ Cyclic g (y-anchor g u p f) := by
  rw [balance,balance,Cyclic,map_sub,center_balance,sub_eq_zero,sub_left_inj]

include hz

theorem free_balance : balance g p (anchor g u p f+z)=balance g p f := by
  rw [balance,map_add,center_balance,show B g z=0 from hz,add_zero]; rfl

theorem free_cost :
    sqN (R g) (defect g u p (anchor g u p f+z)) =
      sqN (R g) (core g u p f)+sqN (R g) z := by
  rw [center_defect,sq_add,core,no_cross_long g _ hz,mul_zero,add_zero]

theorem free_work :
    stored g u p (anchor g u p f+z) = stored g u p (anchor g u p f)+increment g u z := by
  have hs : bil (R g) (anchor g u p f) z = bil (R g) (circulation g u) z := by
    rw [anchor,map_add,LinearMap.add_apply,core,no_cross_long g _ hz,add_zero,
      transport g u p hz]
  rw [stored,stored,increment,sq_add,hs]
  ring

omit hz in
theorem fiber (y : Vec E) (c : ℝ) :
    (balance g p y=balance g p f ∧ sqN (R g) (defect g u p y) ≤ sqN (R g) (core g u p f)+c) ↔
      ∃ z, Cyclic g z ∧ sqN (R g) z ≤ c ∧ y=anchor g u p f+z := by
  constructor
  · rintro ⟨hb,hh⟩
    have hy := (common_balance g u p f y).mp hb
    refine ⟨_,hy,?_,by abel⟩
    have he := free_cost g u p f hy
    rw [add_sub_cancel] at he
    linarith only [he,hh]
  rintro ⟨z,hz,hl,rfl⟩
  rw [free_balance g u p f hz,free_cost g u p f hz]
  exact ⟨rfl,add_le_add_left hl _⟩

omit hz in
theorem exact_anchor :
    anchor g u p (corrected g u p)=corrected g u p ∧ core g u p (corrected g u p)=0 := by
  have hh := (zero_defect g u p _).mpr rfl
  have hl : longitudinal g (0 : Vec E) = 0 := by
    have he := decompose g (0 : Vec E)
    rw [sq_origin] at he
    by_contra hn
    have hp := sq_pos _ _ (R_pos g) hn
    linarith only [he,hp,sq_nonnegative (circulation g (0 : Vec E)) (R_nn g)]
  rw [anchor,core,hh,hl,add_zero]
  exact ⟨rfl,rfl⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.center_defect
#print axioms Kasumi.PressureWork.center_balance
#print axioms Kasumi.PressureWork.common_balance
#print axioms Kasumi.PressureWork.free_balance
#print axioms Kasumi.PressureWork.free_cost
#print axioms Kasumi.PressureWork.free_work
#print axioms Kasumi.PressureWork.fiber
#print axioms Kasumi.PressureWork.exact_anchor
