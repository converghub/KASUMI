import ImpactAtlasEstimate
import CoupledFront

/-! The four open regions of the crossing will be instances of one
single-component gas state. The velocity gradient can be nonzero even
though the bulk pressure work and the bulk loss vanish. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (f : Profile) (p : Params) (s : Side) (D : ℝ)

def region : Flow.State Unit :=
  ⟨fun _ => Crossing.branch f p s D,0,0⟩

theorem interior (x : X) : Flow.Interior (region f p s D) x := by
  have h : PhaseDrag.Law (0 : Unit → Unit → ℝ) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
  refine ⟨⟨h,h,fun i => ?_⟩,fun i he => False.elim (Bool.false_ne_true he)⟩
  have hr : resistance (region f p s D) x i = 0 := by
    funext j
    simp [region,resistance,PhaseDrag.force,PhaseDrag.lap]
  have he : energySource (region f p s D) x i = 0 := by
    simp [region,energySource,PhaseDrag.lap]
  rw [hr,he]
  exact Crossing.equations f p s D x

theorem sound_smooth : ContDiff ℝ 1 (fun x : X => f.u (x 2)) :=
  (f.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (contDiff_apply ℝ ℝ (2 : Slot))

theorem velocity_smooth (i : Axis) :
    ContDiff ℝ 1 (fun x => (Crossing.branch f p s D).v x i) :=
  ((contDiff_const.mul (sound_smooth f)).add contDiff_const).mul contDiff_const

theorem region_smooth : Flow.smooth_all (region f p s D) := by
  let b := Crossing.branch f p s D
  have hr : ContDiff ℝ 1 b.ρ :=
    contDiff_const.div ((sound_smooth f).pow 2) (fun x => (pow_pos (f.pos _) 2).ne')
  have he : ContDiff ℝ 1 b.e :=
    contDiff_const.div (contDiff_const.mul hr)
      (fun x => (mul_pos (sub_pos.mpr p.exponent) (Crossing.rho_pos f s x)).ne')
  have hv := velocity_smooth f p s D
  have hm (k : Slot) : ContDiff ℝ 1 (mass b k) := by
    cases k using Fin.cases with
    | zero => exact hr.mul (contDiff_const (c := (1 : ℝ)))
    | succ j => exact hr.mul (hv j)
  have htr (i : Axis) (k : Slot) : ContDiff ℝ 1 (traction b i k) := by
    cases k using Fin.cases with
    | zero => exact contDiff_const (c := (0 : ℝ))
    | succ j =>
      change ContDiff ℝ 1 (fun x => stress (Crossing.branch f p s D) x i j)
      simp only [Crossing.fluid_stress]
      exact contDiff_const
  have hq (i : Axis) (k : Slot) : ContDiff ℝ 1 (momentum b i k) :=
    ((hm k).mul (hv i)).sub (htr i k)
  have hu (k : Slot) : ContDiff ℝ 1 (thermal b k) := by
    refine ((hm k).mul he).add ?_
    cases k using Fin.cases <;> exact contDiff_const (c := (0 : ℝ))
  have hk : ContDiff ℝ 1 (kinetic b) :=
    (ContDiff.sum (s := Finset.univ) fun i _ => (hv i).pow 2).div_const _
  intro _ q k
  cases q with
  | mass => exact hm k
  | impulse j => exact hq j k
  | caloric => exact hu k
  | column | strain => exact contDiff_const (c := (0 : ℝ))
  | energy =>
    exact ((hu k).add ((hm k).mul ((contDiff_const (c := (0 : ℝ))).sub hk))).add
      (ContDiff.sum (s := Finset.univ) fun i _ => (hq i k).mul (hv i))

theorem compression_zero : compression (region f p s D) = 0 := by
  funext x
  simp [compression,region,Crossing.zero_work]

theorem drag_zero : drag (region f p s D) = 0 := by
  funext x
  simp [drag,region,PhaseDrag.heat]

theorem loss_zero (t : Bool) : loss (region f p s D) t = 0 := by
  funext x
  simp [loss,region,Crossing.zero_loss]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.interior
#print axioms Kasumi.Impact.Atlas.Curved.sound_smooth
#print axioms Kasumi.Impact.Atlas.Curved.velocity_smooth
#print axioms Kasumi.Impact.Atlas.Curved.region_smooth
#print axioms Kasumi.Impact.Atlas.Curved.compression_zero
#print axioms Kasumi.Impact.Atlas.Curved.drag_zero
#print axioms Kasumi.Impact.Atlas.Curved.loss_zero
