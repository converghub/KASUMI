import ImpactReleaseFieldFan

/-! A single-volume weak balance for the four constituent currents
including the reflected liquid release. In the caloric channel the
integrand contains the reversible work and all three bulk heat rates.
Front work, shock heating and slip heating remain surface terms. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

def bulkRate (m : Mixture Bool) (z : X) :=
  Coupled.compression m z + drag m z + loss m false z + loss m true z

variable (d : Setup) {S : Stack} (w : Window S) (j : Channel) (φ : Bool → Scalar)

theorem field_rate (b : Bool) (z : X) (h : S.Oriented) (hn : Expanding S) (hz : z ∈ w.box) :
    let m := fieldPair d w b z
    divergence (current m) z = bulkRate m z ∧
    0 ≤ drag m z ∧ 0 ≤ loss m false z ∧ 0 ≤ loss m true z :=
  mixture_rate (field_system d w b z h hn hz)

theorem rates_sum :
    testedSource d w φ bulkRate =
      bulkWork d w φ + testedSource d w φ drag +
      testedSource d w φ (fun m => loss m false) + testedSource d w φ (fun m => loss m true) := by
  funext z
  simp only [Pi.add_apply,testedSource,bulkRate,bulkWork,four,both,Coupled.compression,
    Fintype.sum_bool,field_phase]
  ring

theorem rate_measure (h : S.Oriented) (hn : Expanding S) (hp : ∀ b, ContDiff ℝ 1 (φ b)) :
    IntegrableOn (testedSource d w φ bulkRate) w.box MeasureTheory.volume ∧
    (∫ z in w.box, testedSource d w φ bulkRate z) +
      (frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
      throughout w (fun a e => slipLoss d a e φ)) = reversibleWork d w φ + releases d w φ := by
  have hc := fun b => (hp b).continuous
  obtain ⟨ic,pc⟩ := work_decomposition d w φ h hn hp
  obtain ⟨id,pd⟩ := measure_drag d w φ h hn hc
  obtain ⟨iw,pw⟩ := measure_liquid d w φ h hn hc
  obtain ⟨is,ps⟩ := measure_solid d w φ h hn hc
  rw [rates_sum]
  refine ⟨((ic.add id).add iw).add is,?_⟩
  rw [integral_add' ((ic.add id).add iw) is,integral_add' (ic.add id) iw,integral_add' ic id,
    pd,pw,ps,←pc,←shock_integral d w φ hn]
  simp only [releases,throughout,early,generated]
  ring

theorem volume_balance (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    IntegrableOn (fun z => pairing d w j φ z + j.weight * testedSource d w φ bulkRate z)
      w.box MeasureTheory.volume ∧
    (∫ z in w.box, pairing d w j φ z + j.weight * testedSource d w φ bulkRate z) +
      j.weight * (frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
        throughout w (fun a e => slipLoss d a e φ)) =
    terminal d w j φ w.finish - sectionAt d j φ (waiting w) w.start +
      boundary d w j φ := by
  obtain ⟨it,pt⟩ := pairing_integral d w j φ h hn hp
  obtain ⟨ir,pr⟩ := rate_measure d w φ h hn hp
  refine ⟨it.add (ir.const_mul _),?_⟩
  rw [integral_add it (ir.const_mul _),integral_const_mul,pt,add_assoc,←mul_add,pr]
  exact interaction d w j φ h hn hp hc

theorem field_interaction (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, (four fun b i => Wedge.work (φ b) (flux d w b i j) z) +
      j.weight * testedSource d w φ bulkRate z) +
    j.weight * (frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
      throughout w (fun a e => slipLoss d a e φ)) = 0 := by
  obtain ⟨h₀,h₁,hb⟩ := field_boundary d w j φ hs
  have t := (volume_balance d w j φ h hn hp hc).2
  rw [h₀,h₁,hb,sub_zero,add_zero] at t
  exact t

theorem measured_balance (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, pairing d w j φ z) +
      j.weight * ((∫ z in w.box, bulkWork d w φ z) + frontWork d w φ +
        ∑ i, fieldHeats d w φ i) = 0 := by
  rw [field_generated d w φ h hn (fun b => (hp b).continuous),
    (work_decomposition d w φ h hn hp).2]
  exact physical d w j φ h hn hp hc hs

theorem physical_five (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, pairing d w .caloric φ z) + (∫ z in w.box, bulkWork d w φ z) +
      frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
      (∫ z in w.box, testedSource d w φ drag z) +
      (∫ z in w.box, testedSource d w φ (fun m => loss m false) z) +
      (∫ z in w.box, testedSource d w φ (fun m => loss m true) z) +
      throughout w (fun a e => slipLoss d a e φ) = 0 := by
  have k := measured_balance d w .caloric φ h hn hp hc hs
  rw [Channel.weight,one_mul,Fin.sum_univ_five] at k
  simp only [add_assoc] at k ⊢
  exact k

theorem field_probe (h : S.Oriented) (hn : Expanding S) :
    (∀ i, 0 < fieldHeats d w (probe w) i) ∧
    (∫ z in w.box, pairing d w .caloric (probe w) z) +
      (∫ z in w.box, bulkWork d w (probe w) z) + frontWork d w (probe w) +
      ∑ i, fieldHeats d w (probe w) i = 0 := by
  refine ⟨probe_detects d w h hn,?_⟩
  simpa only [Channel.weight,one_mul,add_assoc] using
    measured_balance d w .caloric (probe w) h hn (probe_smooth w) (probe_joined w) (probe_zero w)

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.field_rate
#print axioms Kasumi.Impact.Film.Release.rates_sum
#print axioms Kasumi.Impact.Film.Release.rate_measure
#print axioms Kasumi.Impact.Film.Release.volume_balance
#print axioms Kasumi.Impact.Film.Release.field_interaction
#print axioms Kasumi.Impact.Film.Release.measured_balance
#print axioms Kasumi.Impact.Film.Release.physical_five
#print axioms Kasumi.Impact.Film.Release.field_probe
