import ImpactFieldJoint
import ImpactReleaseFieldRates
import ImpactReleaseLedger

/-! The same joined test detects all five heat measures. Positivity of
slip uses the initial wet interval. Drag includes the fan contribution. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

def fieldHeats (φ : Bool → Scalar) : Fin 5 → ℝ :=
  ![2 * both (fun b => w.heat (φ b)),
    ∫ z in w.box, testedSource d w φ drag z,
    ∫ z in w.box, testedSource d w φ (fun m => loss m false) z,
    ∫ z in w.box, testedSource d w φ (fun m => loss m true) z,
    throughout w (fun a e => slipLoss d a e φ)]

theorem field_entries (φ : Bool → Scalar) (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, Continuous (φ b)) :
    fieldHeats d w φ = ![throughout w (fun a e => shock d a e φ),
      throughout w (fun a e => dragLoss d a e φ) + middleDrag d w φ,
      throughout w (fun a e => liquidLoss d a e φ),
      throughout w (fun a e => solidLoss d a e φ),throughout w (fun a e => slipLoss d a e φ)] := by
  rw [fieldHeats,shock_integral d w φ hn,(measure_drag d w φ h hn hp).2,
    (measure_liquid d w φ h hn hp).2,(measure_solid d w φ h hn hp).2]

theorem field_totals (h : S.Oriented) (hn : Expanding S) :
    fieldHeats d w ones = Balance.heats (ledger d w) :=
  field_entries d w ones h hn (fun _ => continuous_const)

theorem field_generated (φ : Bool → Scalar) (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, Continuous (φ b)) :
    (∑ i, fieldHeats d w φ i) = releases d w φ := by
  rw [field_entries d w φ h hn hp,Fin.sum_univ_five]
  change throughout w (fun a e => shock d a e φ) +
    (throughout w (fun a e => dragLoss d a e φ) + middleDrag d w φ) +
    throughout w (fun a e => liquidLoss d a e φ) + throughout w (fun a e => solidLoss d a e φ) +
    throughout w (fun a e => slipLoss d a e φ) = _
  unfold releases throughout early generated
  ring

theorem probe_bulk (F : Mixture Bool → Scalar)
    (hf : ∀ b z, z ∈ w.box → 0 ≤ F (fieldPair d w b z) z)
    (hi : IntegrableOn (testedSource d w (probe w) F) w.box MeasureTheory.volume)
    (hp : 0 < ∫ z in w.box, testedSource d w ones F z) :
    0 < ∫ z in w.box, testedSource d w (probe w) F z := by
  have hm : MeasurableSet w.box := by rw [w.box_eq]; exact measurableSet_Icc
  have hk : 0 ≤ᵐ[MeasureTheory.volume.restrict w.box] testedSource d w (probe w) F := by
    filter_upwards [ae_restrict_mem hm] with z hz
    exact add_nonneg (mul_nonneg (probe_nonneg w false z) (hf false z hz))
      (mul_nonneg (probe_nonneg w true z) (hf true z hz))
  apply (integral_nonneg_of_ae hk).lt_of_ne
  intro he
  have k := (integral_eq_zero_iff_of_nonneg_ae hk hi).mp he.symm
  apply hp.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hm,box_interior w,k] with z hz hz' eqn
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (probe_nonneg w false z) (hf false z hz))
    (mul_nonneg (probe_nonneg w true z) (hf true z hz))).mp eqn
  have ha := (mul_eq_zero.mp a).resolve_left (probe_pos w false hz').ne'
  have hb := (mul_eq_zero.mp b).resolve_left (probe_pos w true hz').ne'
  simp only [testedSource,both,ha,hb,mul_zero,add_zero,Pi.zero_apply]

theorem probe_slip (h : S.Oriented) (hn : Expanding S) :
    0 < throughout w (fun a e => slipLoss d a e (probe w)) := by
  have hp := probe_nonneg w false
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_
    (slip_nonneg (crossing_valid d w) hp)) (add_nonneg
      (slip_nonneg (before_valid d w hn) hp) (slip_nonneg (ahead_valid d w h) hp))
  simp only [slipLoss,waiting,support,water,zero_add,add_zero]
  exact mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (joint_pos d))
    (mul_pos S.liquid.density (probe_joint w))

theorem probe_detects (h : S.Oriented) (hn : Expanding S) :
    ∀ i, 0 < fieldHeats d w (probe w) i := by
  have hq : ∀ i, 0 < fieldHeats d w ones i := by
    rw [field_totals d w h hn]
    exact strictly_positive d w h hn
  have hm := fun b z hz => (mixture_rate (field_system d w b z h hn hz)).2
  have hc := fun b => (probe_smooth w b).continuous
  intro i
  fin_cases i
  · exact mul_pos (by norm_num : (0:ℝ) < 2)
      (add_pos (probe_shock w h false) (probe_shock w h true))
  · exact probe_bulk d w drag (fun b z hz => (hm b z hz).1)
      (measure_drag d w _ h hn hc).1 (hq 1)
  · exact probe_bulk d w (fun m => loss m false) (fun b z hz => (hm b z hz).2.1)
      (measure_liquid d w _ h hn hc).1 (hq 2)
  · exact probe_bulk d w (fun m => loss m true) (fun b z hz => (hm b z hz).2.2)
      (measure_solid d w _ h hn hc).1 (hq 3)
  exact probe_slip d w h hn

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.field_entries
#print axioms Kasumi.Impact.Film.Release.field_totals
#print axioms Kasumi.Impact.Film.Release.field_generated
#print axioms Kasumi.Impact.Film.Release.probe_bulk
#print axioms Kasumi.Impact.Film.Release.probe_slip
#print axioms Kasumi.Impact.Film.Release.probe_detects
