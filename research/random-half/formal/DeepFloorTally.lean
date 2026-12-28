import DeepFloorSlate

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Cert
namespace Slate
variable (E : Slate)


theorem edge_eq {x : ℕ} (hx : E.live x = true) (j : Bool) :
    (E.plan.X j).edge x = (E.tilt j x:ℝ)/E.D := by
  simp only [live,Bool.and_eq_true,decide_eq_true_eq] at hx
  have he : base (E.Y j) x ≤ base (E.X j) x := by
    cases j
    · exact hx.2
    exact hx.1
  rw [tilt,Nat.cast_sub he]
  simp only [Train.edge,plan,base,acc_nat,Nat.cast_sum,sub_mul,
    Nat.cast_mul,div_mul_eq_mul_div,← sum_div,sum_sub_distrib]

theorem slope_eq (j : Bool) (x : ℕ) :
    |(E.plan.X j).change x| = (E.slope j x:ℝ)/E.D := by
  rw [slope,delta_cast,← Nat.abs_cast E.D,← abs_div]
  congr 1
  rw [dif,dif,acc_nat,acc_nat,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [plan,Nat.abs_cast]
  split <;> simp

theorem expense_eq (j : Bool) (x : ℕ) :
    (E.plan.X j).expense (E.plan.guide j) (E.plan.rawH j) E.plan.n x =
      (E.reserve j x:ℝ)/E.Z := by
  simp only [Train.expense,plan,reach_eq,reserve,Z,acc_nat,Nat.cast_sum,Nat.cast_mul,sum_div]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [Nat.cast_mul,delta_cast,abs_div,Nat.abs_cast,div_mul_div_comm]
  simp

theorem path_eq {x : ℕ} (hx : E.down x ≤ E.up x) :
    E.plan.path x = (E.area x:ℝ)/(2*E.D) := by
  have he (j : Bool) : (E.plan.X j).path x =
      ((sum2 (E.X j) x:ℝ)-sum2 (E.Y j) x)/(2*E.D) := by
    simp only [Train.path,plan,sum2,acc_nat,Nat.cast_sum,Nat.cast_mul,
      ← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [Plan.path,Fintype.sum_bool,he,he,area,Nat.cast_sub hx,up,down,Nat.cast_add,Nat.cast_add]
  ring

theorem amp_eq {x : ℕ} (hx : E.live (x+1) = true) : E.plan.amp x = (E.net (x+1):ℝ)/E.D := by
  simp only [Plan.amp,E.edge_eq hx,Fintype.sum_bool,net,Nat.cast_add,add_div]

theorem H_eq {x : ℕ} (hx : E.live x = true) : E.plan.H x = (E.H x:ℝ)/E.Z := by
  simp only [Plan.H,E.edge_eq hx,E.expense_eq,Fintype.sum_bool]
  simp only [plan,H,hor,Z,Nat.cast_add,Nat.cast_mul,div_mul_div_comm,add_div]

theorem U_eq {x : ℕ} (hx : E.live x = true) : E.plan.U x = (E.U x:ℝ)/E.Z := by
  simp only [Plan.U,E.edge_eq hx,Fintype.sum_bool]
  simp only [plan,U,Z,Nat.cast_add,Nat.cast_mul,div_mul_div_comm,add_div]

theorem L_eq {x : ℕ} (hx : E.live x = true) : E.plan.lean E.pressure x = (E.L x:ℝ)/E.Z := by
  simp only [Plan.lean,E.edge_eq hx,Fintype.sum_bool]
  simp only [pressure,L,Z,Nat.cast_add,Nat.cast_mul,div_mul_div_comm,add_div]

theorem V_eq {x : ℕ} (hx : E.live (x+1) = true) : E.plan.V x = (E.V x:ℝ)/E.Z := by
  simp only [Plan.V,E.edge_eq hx,E.slope_eq,Fintype.sum_bool]
  simp only [plan,V,ver,Z,Nat.cast_add,Nat.cast_mul,div_mul_div_comm,add_div]

end Slate

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Slate.H_eq
#print axioms Kasumi.Grid.Deep.Tide.Slate.V_eq
