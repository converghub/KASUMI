import ImpactDiffuseFrontShearPotentialVorticity

/-!
A transverse coefficient varying between the two branches can multiply the signed vorticity
current. The distributional defect is a surface density given by its coefficient jump times
the physical vorticity flux. Only continuity of the transverse coefficients is needed.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (f : Bool → ℝ → ℝ) (j : Bool)

def weighted (j : Bool) (k : Slot) (x : X) :=
  f j (x 2)*vortex (body D P j) k x

def passingWeight (y : Vec) := f j (y 1)*deriv (frontVelocity D P) (y 0)
def sourceWeight (y : Vec) := (f true (y 1) - f false (y 1))*deriv (frontVelocity D P) (y 0)

theorem weighted_carrier (hj : Continuous (f j)) {l : ℝ} (hl : 0 < l)
    {g : ℝ → ℝ} (hc : Continuous g) :
    Weak (fun k x => f j (x 2)*carrier D l g j k x) 0 := by
  have ha : Continuous (fun x : X => f j (x 2)*amount D j l g x) :=
    (hj.comp (continuous_apply (2:Slot))).mul (amount_continuous D j l g hc)
  have he : (fun k x => f j (x 2)*carrier D l g j k x) =
      transportCurrent (propagation D j l) (fun x => f j (x 2)*amount D j l g x) := by
    funext k x
    simp only [carrier,transportCurrent,mul_assoc]
  rw [he]
  apply free_transport _ _ ha
  intro x t
  rw [amount,amount,phase_constant D j l x hl]
  simp +decide [direction,basis,Pi.single_apply]

theorem weighted_weak (hj : Continuous (f j)) :
    Weak (weighted D P f j) 0 := by
  have hp : Continuous (fastCurl D P) :=
    continuous_const.mul ((P.plus.regular.continuous_deriv le_rfl).div_const _)
  have hm : Continuous (slowCurl D P) :=
    continuous_const.mul ((P.minus.regular.continuous_deriv le_rfl).div_const _)
  have hr := add_weak (weighted_carrier D f j hj (fast_pos D) hp)
    (weighted_carrier D f j hj (slow_pos D) hm)
  have he : weighted D P f j =
      fun k x => f j (x 2)*carrier D (fast D) (fastCurl D P) j k x +
        f j (x 2)*carrier D (slow D) (slowCurl D P) j k x := by
    funext k x
    rw [weighted,decomposition,mul_add]
  rw [he]
  exact hr

theorem weighted_normal (x : X) :
    Wedge.work (level (Curved.shock D.speed)) (weighted D P f j) x =
      f j (x 2)*(fast D*fastCurl D P (phase D j (fast D) x) +
        slow D*slowCurl D P (phase D j (slow D) x)) := by
  rw [←through D j _ (fastCurl D P),←through D j _ (slowCurl D P)]
  simp only [Wedge.work,weighted,decomposition,add_mul,mul_add,mul_assoc,
    Finset.mul_sum,Finset.sum_add_distrib]

theorem passingWeight_cont (hj : Continuous (f j)) : Continuous (passingWeight D P f j) :=
  (hj.comp (continuous_apply (1:Axis))).mul
    (((frontVelocity_smooth D P).continuous_deriv le_rfl).comp (continuous_apply (0:Axis)))

theorem weighted_trace (hj : Continuous (f j)) (a : ℝ) :
    Trace (Curved.shock D.speed) a
      (Wedge.work (level (Curved.shock D.speed)) (weighted D P f j)) (passingWeight D P f j) := by
  have hp : Continuous (fastCurl D P) :=
    continuous_const.mul ((P.plus.regular.continuous_deriv le_rfl).div_const _)
  have hm : Continuous (slowCurl D P) :=
    continuous_const.mul ((P.minus.regular.continuous_deriv le_rfl).div_const _)
  have ht : Continuous (Wedge.work (level (Curved.shock D.speed)) (weighted D P f j)) := by
    simp_rw [show Wedge.work (level (Curved.shock D.speed)) (weighted D P f j) =
        fun x => f j (x 2)*(fast D*fastCurl D P (phase D j (fast D) x) +
          slow D*slowCurl D P (phase D j (slow D) x)) from funext (weighted_normal D P f j)]
    exact (hj.comp (continuous_apply (2:Slot))).mul
      ((continuous_const.mul (hp.comp (phase_regular D j _).continuous)).add
        (continuous_const.mul (hm.comp (phase_regular D j _).continuous)))
  refine Eventually.of_forall fun y => ?_
  have hu := (ht.tendsto _).comp (step (Curved.shock D.speed) a y)
  have hx := on_face D y
  rw [weighted_normal,phase_trace D j _ _ hx,phase_trace D j _ _ hx,
    ←flux_pair D P j _ hx,passage_law D P j _ hx] at hu
  exact hu

theorem weighted_balance (hf : ∀ i, Continuous (f i)) :
    Weak (readout (halves D) (weighted D P f))
      (area (Curved.shock D.speed) (sourceWeight D P f)) := by
  have he := glue (Curved.shock D.speed)
    (weighted_weak D P f false (hf false)) (weighted_weak D P f true (hf true))
    (nice (passingWeight_cont D P f false (hf false)))
    (nice (passingWeight_cont D P f true (hf true)))
    (weighted_trace D P f false (hf false) (-1)) (weighted_trace D P f true (hf true) 1)
  have hz : splice (Curved.shock D.speed) 0 0
      (fun y => passingWeight D P f true y - passingWeight D P f false y) =
      area (Curved.shock D.speed) (sourceWeight D P f) := by
    funext φ
    simp only [splice,Pi.zero_apply,zero_add,area,passingWeight,sourceWeight,sub_mul]
  rw [hz] at he
  rw [halves,readout_split]
  exact he

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weighted_carrier
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weighted_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weighted_normal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.passingWeight_cont
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weighted_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.weighted_balance
