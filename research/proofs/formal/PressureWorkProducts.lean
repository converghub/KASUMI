import PressureWorkEnergy

/-! The face and cell components carry reciprocal conductance and storage. The resulting form may be degenerate. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

abbrev Joint (V E : Type*) := Vec E × Vec V

def pair : Joint V E →ₗ[ℝ] Joint V E →ₗ[ℝ] ℝ where
  toFun x := {
    toFun y := bil (R g) x.1 y.1+bil g.s x.2 y.2
    map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
    map_smul' c u := by simp [mul_add] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,
      smul_eq_mul,RingHom.id_apply,mul_add]

def square (x : Joint V E) := pair g x x

def load : Joint V E →ₗ[ℝ] Vec V where
  toFun x := B g x.1 + S g x.2
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel
  map_smul' c u := by simp [smul_add]

def lift : Vec V →ₗ[ℝ] Joint V E where
  toFun p := (J g p,p)
  map_add' p q := by simp [Prod.mk_add_mk]
  map_smul' c p := by simp

variable (x y : Joint V E) (p : Vec V)

theorem pair_apply : pair g x y = bil (R g) x.1 y.1+bil g.s x.2 y.2 := rfl
theorem pair_comm : pair g x y = pair g y x := by
  rw [pair_apply,pair_apply,commute _ x.1,commute _ x.2]
theorem squares : square g x = sqN (R g) x.1+sqN g.s x.2 := rfl
theorem positive : 0 ≤ square g x := add_nonneg (sq_nonnegative _ (R_nn g)) (sq_nonnegative _ g.nn)
theorem face_part : sqN (R g) x.1 ≤ square g x := le_add_of_nonneg_right (sq_nonnegative _ g.nn)
theorem cell_part : sqN g.s x.2 ≤ square g x := le_add_of_nonneg_left (sq_nonnegative _ (R_nn g))

omit [Fintype V] in
theorem load_apply : load g x = B g x.1 + S g x.2 := rfl

omit [Fintype V] [Fintype E] in
theorem lift_apply : lift g p = (J g p,p) := rfl

omit [Fintype V] in
theorem compose : load g (lift g p) = A g p := rfl

theorem dual : pair g (lift g p) x = dot V p (load g x) := by
  rw [pair_apply,lift_apply,load_apply,map_add]
  simp only [adjoint,S,diag_dot]
theorem projection_sq : square g (lift g p) = energy g p := dual g _ p

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.pair_apply
#print axioms Kasumi.PressureWork.pair_comm
#print axioms Kasumi.PressureWork.squares
#print axioms Kasumi.PressureWork.positive
#print axioms Kasumi.PressureWork.face_part
#print axioms Kasumi.PressureWork.cell_part
#print axioms Kasumi.PressureWork.load_apply
#print axioms Kasumi.PressureWork.lift_apply
#print axioms Kasumi.PressureWork.compose
#print axioms Kasumi.PressureWork.dual
#print axioms Kasumi.PressureWork.projection_sq
