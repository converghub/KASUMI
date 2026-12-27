import BuriedWeakJointMinimax

/-! One-sided approach in all four laboratory coordinates. Each approach filter is nontrivial, as witnessed by an explicit normal path. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def offset (e : Event) := e.1.2-(c+P.D*e.1.1)
def radialAt (e : Event) := r*offset P c e
def onSheet : Event := ((t,lab P.D c r t (d.pos t)),u)
def approach (σ : ℝ) :=
  𝓝[{e | 0 < σ*(radialAt P c r e-d.pos e.1.1)}] (onSheet P c r d t u)

theorem offset_cont : Continuous (offset P c) :=
  continuous_fst.snd.sub (continuous_const.add (continuous_const.mul continuous_fst.fst))

theorem radius_cont : Continuous (radialAt P c r) := continuous_const.mul (offset_cont P c)

theorem offset_sheet : offset P c (onSheet P c r d t u) = r*d.pos t := by
  simp [offset,onSheet,lab]

variable (hr : r^2=1)
include hr
theorem radius_sheet : radialAt P c r (onSheet P c r d t u) = d.pos t := by
  rw [radialAt,offset_sheet,←mul_assoc,←sq,hr,one_mul]

theorem genuine_side (σ : ℝ) (hσ : σ^2=1) : (approach P c r d t u σ).NeBot := by
  let path : ℝ → Event := fun z => ((t,lab P.D c r t (d.pos t+σ*z)),u)
  have he : path 0 = onSheet P c r d t u := by simp [path,onSheet]
  have hc : Continuous path := by unfold path lab; fun_prop
  suffices h : Tendsto path (𝓝[>] (0:ℝ)) (approach P c r d t u σ) from h.neBot
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [←he]
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  change 0 < z at hz
  change 0 < σ*(radialAt P c r (path z)-d.pos t)
  simp only [path,radialAt,offset,lab,add_sub_cancel_left,←mul_assoc,←sq,hr,one_mul,
    add_sub_cancel_left,hσ,hz]

variable {c r d t u}
theorem below_wall {b : Wall} (h : d.pos t < b.pos t) (σ : ℝ) :
    ∀ᶠ e in approach P c r d t u σ, radialAt P c r e < b.pos e.1.1 := by
  have ht : Continuous fun e : Event => b.pos e.1.1 :=
    (wall_cont b).comp continuous_fst.fst
  refine ((radius_cont P c r).continuousAt.eventually_lt (x₀:=onSheet P c r d t u)
    ht.continuousAt ?_).filter_mono nhdsWithin_le_nhds
  rw [radius_sheet P c r d t u hr]
  exact h

theorem above_wall {b : Wall} (h : b.pos t < d.pos t) (σ : ℝ) :
    ∀ᶠ e in approach P c r d t u σ, b.pos e.1.1 < radialAt P c r e := by
  have ht : Continuous fun e : Event => b.pos e.1.1 :=
    (wall_cont b).comp continuous_fst.fst
  refine (ht.continuousAt.eventually_lt (x₀:=onSheet P c r d t u)
    (radius_cont P c r).continuousAt ?_).filter_mono nhdsWithin_le_nhds
  rw [radius_sheet P c r d t u hr]
  exact h

omit hr
theorem smaller_side :
    ∀ᶠ e in approach P c r d t u (-1), radialAt P c r e < d.pos e.1.1 := by
  unfold approach
  filter_upwards [eventually_mem_nhdsWithin] with e he
  exact sub_neg.mp (neg_pos.mp (by simpa only [neg_one_mul] using
    (show 0 < (-1:ℝ)*(radialAt P c r e-d.pos e.1.1) from he)))

theorem larger_side :
    ∀ᶠ e in approach P c r d t u 1, d.pos e.1.1 < radialAt P c r e := by
  unfold approach
  filter_upwards [eventually_mem_nhdsWithin] with e he
  exact sub_pos.mp (by simpa only [one_mul] using
    (show 0 < (1:ℝ)*(radialAt P c r e-d.pos e.1.1) from he))

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.offset_cont
#print axioms Kasumi.BuriedWeak.radius_cont
#print axioms Kasumi.BuriedWeak.offset_sheet
#print axioms Kasumi.BuriedWeak.radius_sheet
#print axioms Kasumi.BuriedWeak.genuine_side
#print axioms Kasumi.BuriedWeak.below_wall
#print axioms Kasumi.BuriedWeak.above_wall
#print axioms Kasumi.BuriedWeak.smaller_side
#print axioms Kasumi.BuriedWeak.larger_side
