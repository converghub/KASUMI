import DeepFloorChannel
import DeepFloorCycle

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band


def turn : Fin 80 := ((512-80:ℕ):Fin 80)
def weights (a c : ℝ) (i : Place) := a + c*((i.2-turn).val+1:ℝ)
def offset (a c : ℝ) := -(∑ i, weights a c i)/2

def intercept (D : Plan) :=
  14 * (∑ j, ∑ t ∈ range 28, D.X j t*(512-80-startAt t:ℕ))

def rise (D : Plan) := 14*(∑ j, ∑ t ∈ range 28, D.X j t)

theorem over_x (D : Plan) (A : Finset Place) (i : Fin 128) :
    (∑ x : Fin 512, D.amp x.val * signs A (i,x.val)) =
      ∑ j : Fin 80, weights (intercept D) (rise D) (i,j)/14 * signs A (i,j) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => D.amp x * signs A (i,x))]
  let g (j : Fin 80) := signs A (i,j)
  have he (b : Bool) :
      (∑ x ∈ range 512, (D.X b).edge (x+1)*g x) =
      ∑ j : Fin 80, ((∑ t ∈ range 28, D.X b t*(512-80-startAt t:ℕ))+
        (∑ t ∈ range 28, D.X b t)*(j.val+1:ℝ))*g (turn+j) := by
    simp only [Train.edge,sum_mul]
    rw [sum_comm]
    have hs (t : ℕ) (ht : t ∈ range 28) :
        (∑ x ∈ range 512, (D.X b t*reach t (x+1))*g x) =
        ∑ j : Fin 80, (D.X b t*((512-80-startAt t:ℕ)+j.val+1:ℝ))*g (turn+j) := by
      have h := mem_range.mp ht
      have hb := plateau (s:=startAt t) (m:=512) g (by unfold startAt; omega)
      simp only [reach,mul_assoc,← mul_sum]
      exact congrArg (fun x => D.X b t*x) hb
    rw [sum_congr rfl hs,sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [← sum_mul,add_mul,mul_add,sum_add_distrib,mul_one]
    ring_nf
  change (∑ x ∈ range 512, (∑ b, (D.X b).edge (x+1))*g x) =
    ∑ j, weights (intercept D) (rise D) (i,j)/14*g j
  simp only [sum_mul]
  rw [sum_comm,← Equiv.sum_comp (Equiv.addLeft turn)
    (fun j => weights (intercept D) (rise D) (i,j)/14*g j)]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [weights,Equiv.coe_addLeft,add_sub_cancel_left,intercept,rise,Fintype.sum_bool]
  ring

theorem over_y (g : Fin 128 → ℝ) :
    (∑ y : Fin (2*512), liftY y.val*g y.val) = ∑ i, 7*g i := by
  rw [Fin.sum_univ_eq_sum_range (fun y => liftY y*g y)]
  change (∑ y ∈ range (128*8), Window.point Rim.Y 128 y*g y) = _
  rw [cyclic 8 _ rfl g]
  refine sum_congr rfl fun i _ => ?_
  norm_num [coefficient,Rim.Y,sum_range_succ]

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.over_x
#print axioms Kasumi.Grid.Deep.Tide.over_y
