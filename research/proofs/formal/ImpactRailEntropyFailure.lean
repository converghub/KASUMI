import ImpactRailEntropyMach
import ImpactRailEntropyLimit

/-! Two exact calibrations of the same shot. The solid is hotter after
compression. The mechanical contact law and strong ellipticity coexist
with a strict entropy deficit in each stream on the downstream seam. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled

def mismatchShot : Shot :=
  ⟨1,1/2,2,4,5/2,1,one_pos,by norm_num,by norm_num,by norm_num,one_pos⟩

def mismatchDrive : Drive :=
  ⟨1,1,1,1/10,1,1/2,one_pos,one_pos,one_pos,by norm_num,one_pos,by norm_num,by norm_num⟩

def mismatchLiquid : Fluid :=
  ⟨⟨3/2,1/2,0,2,by norm_num,by norm_num,by norm_num⟩,1,1/2,one_pos,by norm_num⟩

def mismatchSolid : Fluid :=
  ⟨⟨2,0,2,1/2,by norm_num,le_rfl,by norm_num⟩,1,1/2,one_pos,by norm_num⟩

def mismatchRig : Rig where
  d := mismatchDrive
  p := ⟨2,2,by norm_num,by norm_num⟩
  D := 0
  o := mismatchShot
  pressure := rfl
  jump := by norm_num [mismatchShot,Crossing.down]
  material := fun b => if b then mismatchSolid else mismatchLiquid
  fits := by
    intro b
    cases b <;> constructor <;>
      norm_num [mismatchLiquid,mismatchSolid,mismatchShot,internal,temperature,
        Fluid.P,Fluid.K,Fluid.A,Fluid.B]

theorem mismatch_state (b : Bool) :
    (phase mismatchRig b true).ρ = 2 ∧ internal (phase mismatchRig b true) = 13/4 ∧
    temperature (phase mismatchRig b true) = if b then 5/2 else 3/2 := by
  cases b <;> norm_num [phase,mismatchRig,mismatchShot,mismatchSolid,mismatchLiquid,
    internal,temperature,Fluid.post,Fluid.r,Fluid.K,Fluid.A,Fluid.B,Fluid.P]

theorem mismatch_horizon : horizon mismatchRig = 1/90 := by
  norm_num [horizon,solidTime,minStretch,mismatchRig,mismatchDrive,mismatchSolid,Fluid.P,min_def]

theorem mismatch_critical : criticalSlip mismatchRig = 11/9 := by
  rw [criticalSlip,through_initial,(mismatch_state false).2.2,(mismatch_state true).2.2]
  norm_num [mismatchRig,mismatchDrive]

/-- At the critical speed the hotter solid is admissible for every positive time. -/
def thresholdRig : Rig :=
  { mismatchRig with d := { mismatchDrive with V := 11/9, slip := by norm_num } }

theorem threshold_example :
    criticalSlip thresholdRig = thresholdRig.d.V ∧
    temperature (phase thresholdRig false true) < temperature (phase thresholdRig true true) ∧
    ∀ (i j : Bool) (x : X), 0 < x 0 → x 2 = 1 → 0 < slipEntropy thresholdRig i j x := by
  have he : criticalSlip thresholdRig = thresholdRig.d.V := mismatch_critical
  refine ⟨he,?_,slip_entropy_above thresholdRig he.le⟩
  change temperature (phase mismatchRig false true) < temperature (phase mismatchRig true true)
  rw [(mismatch_state false).2.2,(mismatch_state true).2.2]
  norm_num

theorem mismatch_flux (i : Bool) (x : X) (hy : x 2 = 1) :
    let L := (layers mismatchRig false true).phase i
    let R := (layers mismatchRig true true).phase i
    2/3 < L.q x 1 ∧ R.q x 1 - L.q x 1 = 1/5 ∧ R.θ x = 5/3 * L.θ x := by
  refine ⟨?_,?_,?_⟩
  · rw [slip_left_flux mismatchRig i true x hy,←phase_density mismatchRig false,
      (mismatch_state false).1]
    change 2/3 < 2 * (1 * 1^2 / 3 + production mismatchRig.d i x)
    linarith only [production_pos mismatchRig.d i x]
  · rw [slip_heat_jump mismatchRig i true x hy,frictionHeat,←phase_density mismatchRig false,
      (mismatch_state false).1]
    norm_num [mismatchRig,mismatchDrive]
  change temperature (phase mismatchRig true true) * factor i x =
    5 / 3 * (temperature (phase mismatchRig false true) * factor i x)
  rw [(mismatch_state false).2.2,(mismatch_state true).2.2]
  norm_num
  ring

theorem mismatch_negative (i : Bool) (x : X) (hy : x 2 = 1) :
    slipEntropy mismatchRig i true x < 0 := by
  obtain ⟨hq,hj,ht⟩ := mismatch_flux i x hy
  have he := slip_entropy_iff mismatchRig i true x hy
  dsimp only at he
  rw [←not_le,he,ht,
    ←slip_heat_jump mismatchRig i true x hy,hj]
  have hw := slip_warm mismatchRig i true x false hy
  linarith only [hw,mul_lt_mul_of_pos_right hq hw]

def mismatchPoint : X := ![1/1000,1/2,1,0]

theorem mismatch_example (f : Crossing.Profile) :
    let r := mismatchRig
    let x := mismatchPoint
    Flow.CoupledLaw (mesh r f) (loads r f) (domain r.d) ∧
    Flow.Distribution (mesh r f) (loads r f) (domain r.d) ∧
    x ∈ domain r.d ∧ x 0 < horizon r ∧ r.D * x 0 < x 1 ∧ x 2 = 1 ∧
    (∀ j, SolidStrong r.d (phase r true j) (speed r j) (stretchJ r j) r.o.ρ x
      (show x 2 < 2 from one_lt_two)) ∧
    (∀ i, Contact.Law (seam ((layers r false true).phase i) ((layers r true true).phase i)
      x (friction r.d (phase r false true)) 1) ∧ slipEntropy r i true x < 0) := by
  have ht : mismatchPoint 0 < horizon mismatchRig := by rw [mismatch_horizon]; norm_num [mismatchPoint]
  obtain ⟨hx,hs⟩ := ellipticity (r := mismatchRig) mismatchPoint (by norm_num [mismatchPoint]) ht
    le_rfl one_lt_two
  exact ⟨law _ _,distribution _ _,hx,ht,by norm_num [mismatchRig,mismatchPoint],rfl,hs,
    fun i => ⟨slip_contact mismatchRig i true mismatchPoint rfl 1 zero_le_one,
      mismatch_negative i mismatchPoint rfl⟩⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_state
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_horizon
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_critical
#print axioms Kasumi.Impact.Atlas.Rail.threshold_example
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_flux
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_negative
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_example
