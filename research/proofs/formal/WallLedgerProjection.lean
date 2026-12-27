import PressureWorkRange

/-! The zero-storage specialization uses only open faces. We work in
resistance units, with no connectivity condition or gauge choice. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

def free (g : Mesh V E) : Mesh V E := {g with s := 0, nn := fun _ => le_rfl}
def gauge (w : Vec E) := Classical.choose (exists_solution (free g) w)
def face (w : Vec E) := w - J g (gauge g w)

theorem gauge_solves (w : Vec E) : B g (J g (gauge g w)) = B g w := by
  have h : Solves (free g) w (gauge g w) := Classical.choose_spec (exists_solution (free g) w)
  have hz : S (free g) (gauge g w) = 0 := by
    ext i
    rw [mem_S]
    simp [free]
  rw [Solves,applyA,hz,add_zero] at h
  exact h

theorem closed (w : Vec E) : B g (face g w) = 0 := by
  rw [face,map_sub,gauge_solves,sub_self]

theorem face_unique (w : Vec E) (p : Vec V) (h : B g (w-J g p)=0) :
    face g w = w-J g p := by
  have hm : B g (J g (gauge g w-p)) = 0 := by
    rw [map_sub,map_sub,gauge_solves]
    rwa [map_sub] at h
  have ha := adjoint g (gauge g w-p) (J g (gauge g w-p))
  rw [hm,map_zero] at ha
  have hz : J g (gauge g w-p) = 0 := by
    by_contra hn
    exact (sq_pos _ _ (R_pos g) hn).ne' ha
  rw [map_sub,sub_eq_zero] at hz
  rw [face,hz]

def P : Vec E →ₗ[ℝ] Vec E where
  toFun := face g
  map_add' x y := by
    have e : x+y-J g (gauge g x+gauge g y) = face g x + face g y := by
      rw [map_add,face,face]; abel
    rw [face_unique g (x+y) (gauge g x+gauge g y)
      (by rw [e,map_add,closed,closed,add_zero]),e]
  map_smul' c x := by
    have e : c • x-J g (c • gauge g x) = c • face g x := by
      rw [map_smul,face,smul_sub]
    rw [face_unique g (c • x) (c • gauge g x)
      (by rw [e,map_smul,closed,smul_zero]),e]
    rfl

def Q : Vec E →ₗ[ℝ] Vec E := LinearMap.id - P g

theorem p_value (w : Vec E) : P g w = w-J g (gauge g w) := rfl

theorem q_value (w : Vec E) : Q g w = J g (gauge g w) := by
  change w-P g w=_
  rw [p_value]
  abel

theorem recover (w : Vec E) : P g w + Q g w = w := by
  rw [p_value,q_value,sub_add_cancel]

theorem solenoidal (w : Vec E) : B g (P g w) = 0 := closed g w

theorem proj_gradient (p : Vec V) : P g (J g p) = 0 := by
  change face g _ = _
  rw [face_unique g (J g p) p (by simp),sub_self]

theorem fixes {f : Vec E} (hf : B g f = 0) : P g f = f := by
  change face g f = f
  rw [face_unique g f 0 (by simp [hf]),map_zero,sub_zero]

theorem normal {f : Vec E} (hf : B g f = 0) (w : Vec E) :
    bil (R g) (Q g w) f = 0 := by
  rw [q_value,adjoint,hf,map_zero]

theorem splits (w y : Vec E) :
    bil (R g) w y = bil (R g) (P g w) (P g y) + bil (R g) (Q g w) (Q g y) := by
  calc
    _ = bil (R g) (P g w + Q g w) (P g y + Q g y) := by rw [recover,recover]
    _ = _ := by
      simp only [map_add,LinearMap.add_apply,commute _ (P g w) (Q g y),
        normal g (solenoidal g y) w,normal g (solenoidal g w) y,zero_add,add_zero]

theorem orthogonal (w : Vec E) : sqN (R g) w = sqN (R g) (P g w) + sqN (R g) (Q g w) :=
  splits g w w

theorem nearest {f : Vec E} (hf : B g f=0) (w : Vec E) :
    sqN (R g) (w-f) = sqN (R g) (w-P g w) + sqN (R g) (P g w-f) := by
  have he : w-P g w=Q g w := by rw [p_value,q_value];abel
  have h : w-f = Q g w+(P g w-f) := by rw [←he]; abel
  rw [h,he,sq_add,normal g (show B g (P g w-f)=0 by rw [map_sub,solenoidal,hf,sub_self])]
  ring

theorem unique_nearest {f : Vec E} (hf : B g f=0) (w : Vec E) :
    sqN (R g) (w-f) ≤ sqN (R g) (w-P g w) ↔ f=P g w := by
  constructor
  · intro h
    rw [nearest g hf w] at h
    by_contra hn
    linarith only [h,sq_pos _ _ (R_pos g) (sub_ne_zero.mpr (Ne.symm hn))]
  intro h
  rw [h]

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.gauge_solves
#print axioms Kasumi.WallLedger.closed
#print axioms Kasumi.WallLedger.face_unique
#print axioms Kasumi.WallLedger.p_value
#print axioms Kasumi.WallLedger.q_value
#print axioms Kasumi.WallLedger.recover
#print axioms Kasumi.WallLedger.solenoidal
#print axioms Kasumi.WallLedger.proj_gradient
#print axioms Kasumi.WallLedger.fixes
#print axioms Kasumi.WallLedger.normal
#print axioms Kasumi.WallLedger.splits
#print axioms Kasumi.WallLedger.orthogonal
#print axioms Kasumi.WallLedger.nearest
#print axioms Kasumi.WallLedger.unique_nearest
