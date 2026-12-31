import ImpactDiffuseFrontShearDirectional

/-!
Every continuous profile indexed by arrival time generates an exact transmitted current. The
density includes the physical factor 1/τ. The current has no volume or surface source, even
when the profile is a derivative of a C¹ wave and is only continuous.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (j : Bool) (l : ℝ) (f : ℝ → ℝ) (x : X)

def amount := (stretchX D j)⁻¹ * f (phase D j l x)
def carrier (j : Bool) := transportCurrent (propagation D j l) (amount D j l f)
def passage (y : Vec) := l*f (y 0)

theorem phase_constant (hl : 0 < l) (a : ℝ) :
    phase D j l (x + a • direction (propagation D j l)) = phase D j l x := by
  have ht := (stretch_pos D j).ne'
  simp +decide [direction,phase,propagation,basis,Pi.single_apply]
  field_simp
  ring

theorem amount_continuous (hc : Continuous f) : Continuous (amount D j l f) :=
  continuous_const.mul (hc.comp (phase_regular D j l).continuous)

theorem current_weak (hl : 0 < l) (hc : Continuous f) : Weak (carrier D l f j) 0 :=
  free_transport _ _ (amount_continuous D j l f hc)
    (fun z t => by rw [amount,phase_constant D j l z hl]; rfl)

theorem through :
    Wedge.work (level (Curved.shock D.speed)) (carrier D l f j) x =
      l*f (phase D j l x) := by
  have hv := (stretch_pos D j).ne'
  simp +decide [Wedge.work,carrier,transportCurrent,direction,propagation,
    Curved.shock_dx,basis,Pi.single_apply,Fin.sum_univ_four,amount]
  field_simp
  ring

theorem passage_cont (hc : Continuous f) : Continuous (passage l f) :=
  continuous_const.mul (hc.comp (continuous_apply (0:Axis)))

theorem passage_trace (hc : Continuous f) (a : ℝ) :
    Trace (Curved.shock D.speed) a
      (Wedge.work (level (Curved.shock D.speed)) (carrier D l f j)) (passage l f) := by
  have he : Wedge.work (level (Curved.shock D.speed)) (carrier D l f j) =
      fun z => l*f (phase D j l z) := funext fun z => through D j l f z
  rw [he]
  refine Eventually.of_forall fun y => ?_
  have ht : Continuous (fun z => l*f (phase D j l z)) :=
    continuous_const.mul (hc.comp (phase_regular D j l).continuous)
  have hu := (ht.tendsto _).comp (step (Curved.shock D.speed) a y)
  rw [phase_trace D j l _ (on_face D y)] at hu
  simpa only [Function.comp_def,passage,Curved.shock_face] using hu

theorem transmission (hl : 0 < l) (hc : Continuous f) :
    Weak (readout (halves D) (carrier D l f)) 0 := by
  have hs := nice (passage_cont l f hc)
  have he := glue (Curved.shock D.speed) (current_weak D false l f hl hc)
    (current_weak D true l f hl hc) hs hs
    (passage_trace D false l f hc (-1)) (passage_trace D true l f hc 1)
  have hz : splice (Curved.shock D.speed) 0 0 (fun y => passage l f y - passage l f y) = 0 := by
    funext φ
    simp [splice,area]
  rw [hz] at he
  rw [halves,readout_split]
  exact he

theorem add_weak {C H : Current} (hc : Weak C 0) (hh : Weak H 0) :
    Weak (fun i z => C i z + H i z) 0 := by
  refine ⟨fun k => (hc.coeff k).add (hh.coeff k),stable_zero,?_⟩
  intro φ ht
  have he : Wedge.work φ (fun i z => C i z + H i z) =
      fun z => Wedge.work φ C z + Wedge.work φ H z := by
    funext z
    simp only [Wedge.work,add_mul,Finset.sum_add_distrib]
  rw [he,integral_add (work_integrable hc.coeff ht) (work_integrable hh.coeff ht)]
  have hc' := hc.equation φ ht
  have hh' := hh.equation φ ht
  simp only [Pi.zero_apply,add_zero] at hc' hh' ⊢
  rw [hc',hh',add_zero]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.phase_constant
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.amount_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.current_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.through
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.passage_cont
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.passage_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.transmission
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.add_weak
