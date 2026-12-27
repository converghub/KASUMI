import WallLedgerCertificate

/-! Both optimizations have a maximizer/minimizer. No exact pressure
appears in a check. A balanced witness bounds the duality gap for any
proposed potential correction. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)


def gain (u : Vec E) (a t : Vec V) :=
  2 * dot V t (B g (corrected g u a)) - sqN (R g) (J g t)

theorem residual_norm (u : Vec E) (a : Vec V) :
    pressureSq g u a = sqN (R g) (Q g (corrected g u a)) := by
  rw [pressureSq]
  change _ = sqN _ (corrected g u a - P g (corrected g u a))
  rw [corrected_proj]

theorem exact_residual (u : Vec E) (a : Vec V) :
    Cert g u a (Q g (corrected g u a)) := by
  rw [Cert,q_value,gauge_solves]

theorem excess_flow {u h : Vec E} {a : Vec V} (hc : Cert g u a h) :
    sqN (R g) h = pressureSq g u a + sqN (R g) (P g h) := by
  rw [residual_norm,corrected_normal g hc,orthogonal g h,add_comm]

theorem least_flow (u : Vec E) (a : Vec V) :
    IsLeast {x | ∃ h : Vec E, Cert g u a h ∧ sqN (R g) h = x} (pressureSq g u a) := by
  refine ⟨⟨_,exact_residual g u a,(residual_norm g u a).symm⟩,?_⟩
  rintro _ ⟨h,hc,rfl⟩
  rw [excess_flow g hc]
  exact le_add_of_nonneg_right (sq_nonnegative _ (R_nn g))

theorem unique_flow {u h : Vec E} {a : Vec V} (hc : Cert g u a h) :
    sqN (R g) h = pressureSq g u a ↔ h = Q g (corrected g u a) := by
  constructor
  · intro hh
    have hn : P g h = 0 := by
      by_contra he
      linarith only [hh,excess_flow g hc,sq_pos _ _ (R_pos g) he]
    rw [corrected_normal g hc]
    have hm := recover g h
    rwa [hn,zero_add,eq_comm] at hm
  intro hh
  rw [hh,residual_norm]

theorem remainder (u : Vec E) (a t : Vec V) :
    pressureSq g u a = gain g u a t + pressureSq g u (a+t) := by
  have hh : corrected g u (a+t) - P g u =
      (corrected g u a - P g u) - J g t := by rw [corrected,corrected,map_add]; abel
  rw [gain,pressureSq,pressureSq,hh,sq_sub _ _ (J g t),commute _ _ (J g t),adjoint,map_sub,
    solenoidal,sub_zero]
  ring

theorem greatest_gain (u : Vec E) (a : Vec V) :
    IsGreatest {x | ∃ t : Vec V, gain g u a t = x} (pressureSq g u a) := by
  constructor
  · refine ⟨gauge g u-a,?_⟩
    have hi := remainder g u a (gauge g u-a)
    rw [add_sub_cancel,show pressureSq g u (gauge g u) = 0 from
      by rw [pressureSq,corrected,←p_value,sub_self,sq_origin],add_zero] at hi
    exact hi.symm
  rintro _ ⟨t,rfl⟩
  rw [remainder g u a t]
  exact le_add_of_nonneg_right (sq_nonnegative _ (R_nn g))

theorem bracket {u h : Vec E} {a t : Vec V} (hc : Cert g u (a+t) h) :
    max 0 (gain g u a t) ≤ pressureSq g u a ∧
    pressureSq g u a ≤ gain g u a t + sqN (R g) h := by
  refine ⟨max_le (sq_nonnegative _ (R_nn g)) ((greatest_gain g u a).2 ⟨t,rfl⟩),?_⟩
  rw [remainder g u a t]
  exact add_le_add_left ((least_flow g u (a+t)).2 ⟨h,hc,rfl⟩) _

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.residual_norm
#print axioms Kasumi.WallLedger.exact_residual
#print axioms Kasumi.WallLedger.excess_flow
#print axioms Kasumi.WallLedger.least_flow
#print axioms Kasumi.WallLedger.unique_flow
#print axioms Kasumi.WallLedger.remainder
#print axioms Kasumi.WallLedger.greatest_gain
#print axioms Kasumi.WallLedger.bracket
