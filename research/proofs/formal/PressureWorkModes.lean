import PressureWorkSolver
import PressureWorkPotential

/-! Only the cycle part of predicted flux can do linear work against a divergence-free change. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

def dry : Mesh V E := { g with s := fun _ => 0, nn := fun _ => le_rfl }
def longitudinal := J g (solution (dry g) u 0)
def circulation := u-longitudinal g u
def Cyclic (z : Vec E) := B g z=0

theorem same_load : B g (longitudinal g u) = B g u := by
  have he := solved (dry g) u 0
  rw [Solves,applyA] at he
  have hz : S (dry g) (solution (dry g) u 0)=0 := by
    funext i
    rw [mem_S,dry,zero_mul]
    rfl
  rw [hz,add_zero] at he
  exact he

theorem free : Cyclic g (circulation g u) := by
  rw [Cyclic,circulation,map_sub,same_load,sub_self]

variable {z : Vec E} (hz : Cyclic g z)

include hz in
theorem no_cross : bil (R g) (J g p) z = 0 := by
  rw [adjoint,show B g z=0 from hz,map_zero]

include hz in
theorem no_cross_long : bil (R g) (longitudinal g u) z = 0 :=
  no_cross g _ hz

include hz in
theorem transport :
    bil (R g) (corrected g u p) z = bil (R g) (circulation g u) z := by
  rw [corrected,circulation,map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,
    no_cross g _ hz,no_cross_long g _ hz]

theorem decompose :
    sqN (R g) u = sqN (R g) (longitudinal g u)+sqN (R g) (circulation g u) := by
  conv_lhs => rw [show u = longitudinal g u + circulation g u by rw [circulation]; abel]
  rw [sq_add,no_cross_long g u (free g u),mul_zero,add_zero]

theorem irrotational : circulation g u=0 ↔ ∃ p, u=J g p := by
  constructor
  · intro he
    exact ⟨solution (dry g) u 0,sub_eq_zero.mp he⟩
  rintro ⟨q,hq⟩
  by_contra hn
  have hp := sq_pos _ _ (R_pos g) hn
  have he : bil (R g) u (circulation g u)=0 := by
    conv_lhs => lhs; rw [hq]
    exact no_cross g q (free g u)
  have ht : sqN (R g) (circulation g u)=0 := by
    unfold sqN
    conv_lhs => lhs; rw [circulation]
    rw [map_sub,LinearMap.sub_apply,he,no_cross_long g u (free g u),sub_zero]
  exact hp.ne' ht

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.same_load
#print axioms Kasumi.PressureWork.free
#print axioms Kasumi.PressureWork.no_cross
#print axioms Kasumi.PressureWork.no_cross_long
#print axioms Kasumi.PressureWork.transport
#print axioms Kasumi.PressureWork.decompose
#print axioms Kasumi.PressureWork.irrotational
