import DeepFloorStream

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}
variable (K : Fleet D d) (A : Finset Place) (J : Adjusted K A Q)


def carryH (D : Plan) (A : Finset Place) (y x : ℕ) :=
  ratio D A*((1-liftY y)*D.wall x + liftY y*D.F x)

def carryV (D : Plan) (A : Finset Place) (y x : ℕ) :=
  ratio D A*8*D.weight x*gap y

def smoothH (y x : ℕ) := carryH D A y x + ∑ j, currentH K A J j y x
def smoothV (y x : ℕ) := carryV D A y x + ∑ j, currentV K A J j y x

variable (v : D.Valid Q)
include v

theorem ratio_mul : ratio D A * D.z = drift 128 80 A.card := div_mul_cancel₀ _ v.pos.ne'

theorem ratio_le (hz : |drift 128 80 A.card| ≤ D.z) : |ratio D A| ≤ 1 := by
  rw [ratio,abs_div,abs_of_pos v.pos]
  exact (div_le_one v.pos).mpr hz

theorem supply_step (y x : ℕ) :
    carryH D A y (x+1)-carryH D A y x + (carryV D A (y+1) x-carryV D A y x) =
      liftY y * D.amp x * drift 128 80 A.card := by
  unfold carryH carryV Plan.wall Plan.weight
  rw [sub_eq_iff_eq_add.mp (D.path_step x),sub_eq_iff_eq_add.mp (gap_step y),← ratio_mul A v]
  ring

theorem flow_step (y x : ℕ) :
    smoothH K A J y (x+1)-smoothH K A J y x +
      (smoothV K A J (y+1) x-smoothV K A J y x) = D.obs A y x := by
  have he := sum_congr (show (univ : Finset Bool) = univ from rfl) (fun j _ => curl_step K A J j y x)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← mul_sum] at he
  unfold smoothH smoothV Plan.obs Plan.amp
  have ht := supply_step A v y x
  unfold Plan.amp at ht
  linarith only [ht,he]

theorem west (y : ℕ) : smoothH K A J y 0 = 0 := by
  simp [smoothH,currentH_zero,carryH,v.F0,Plan.wall,D.path_zero]

omit v in
theorem ends (x : ℕ) :
    smoothV K A J 0 x = 0 ∧ smoothV K A J 1024 x = 0 := by
  simp [smoothV,carryV,gap_zero,gap_last,(currentV_ends K A J _ _).1,
    (currentV_ends K A J _ _).2]

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.flow_step
#print axioms Kasumi.Grid.Deep.Tide.ends
