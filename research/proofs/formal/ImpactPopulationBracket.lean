import ImpactPopulationVertical
import ImpactPopulationSampler

/-! A common observable lower shock load. The correction from the true law to the vertical envelope is dominated by the physical dissipation itself. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {F G : Plane → ℝ} {S : Set Plane} {t : ℝ}
variable {x : X} {l r : Body} {g : Graph} {ν : Vec} {a b c h D : ℝ}

open Interface.Germ

theorem outgoing (hf : Envelope.Stable F) (hh : 0 < h)
    (ha : encode h (Interface.volume l x,a) ∈ S)
    (hb : encode h (Interface.volume r x,b) ∈ S)
    (hs : Interface.SolidFront l r x ν D (tagged hf hh) a b) :
    above S (encode h (mixed l r x ν D a b))
      (encode h ((mixed l r x ν D a b).1,outletEntropy l x ν D a b)) := by
  have hp := mixed_positive hs
  refine ⟨hp,?_,rfl,?_⟩
  · unfold mixed outletEntropy
    split
    · exact subset_closure hb
    exact subset_closure ha
  change (mixed l r x ν D a b).2 * h ≤ outletEntropy l x ν D a b * h
  apply mul_le_mul_of_nonneg_right _ hh.le
  unfold mixed outletEntropy
  split
  · next hm => exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs.entropy
      (hm.lt_of_ne (Ne.symm hs.crossing)))
  next hm => exact sub_nonpos.mp (nonpos_of_mul_nonneg_right hs.entropy (lt_of_not_ge hm))

theorem dominant {hf : Envelope.Stable F} {q : Rates} {m : Site}
    (hm : Reading S hf g x l r q m) :
    0 ≤ debit m (ceiling S F - F) ∧ debit m (ceiling S F - F) ≤ q.shock := by
  have hk := (read_physical hm).2
  rw [debit,abs_of_nonneg hk.1,indicator_of_mem hk.2,Pi.sub_apply]
  cases hm with
  | fixed ok => simpa [inactive] using (joint_transfer ok).2.1
  | @solid ν D c h a b fr hh ha hb hs =>
    obtain ⟨hl,hu⟩ := interval hf (outgoing hf hh ha hb hs)
    refine ⟨mul_nonneg hk.1 (sub_nonneg.mpr hl),?_⟩
    have he := outlet_value hs
    unfold split
    rw [mixed_heat hs,←he]
    change c * |Interface.rate l x ν D| * _ ≤ c * (|Interface.rate l x ν D| * _)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) hk.1

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.outgoing
#print axioms Kasumi.Impact.Atlas.Calorimetry.dominant
