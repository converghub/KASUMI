import ImpactFieldWeak
import ImpactFieldHeats

/-! One fixed-box weak integral for the coupled five-source film.
The branch heat rate uses the actual mixture, including both resistive
streams. Only front work, shock heating and slip heating live on faces.
The zero-boundary version retains the common lip. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory Topology

def bulkRate (m : Mixture Bool) (z : X) :=
  Coupled.compression m z + drag m z + loss m false z + loss m true z

variable (d : Setup) {S : Stack} (w : Window S) (j : Channel) (φ : Bool → Scalar)

theorem field_rate (b : Bool) (z : X) (h : S.Oriented) (hn : Nonexpanding S) (hz : z ∈ w.box) :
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

theorem rate_measure (h : S.Oriented) (hn : Nonexpanding S) (hp : ∀ b, ContDiff ℝ 1 (φ b)) :
    IntegrableOn (testedSource d w φ bulkRate) w.box volume ∧
    (∫ z in w.box, testedSource d w φ bulkRate z) +
      (frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
      timeline w (fun a e => slipLoss d a e φ)) = reversibleWork d w φ + releases d w φ := by
  have hc := fun b => (hp b).continuous
  obtain ⟨ic,pc⟩ := work_decomposition d w φ h hn hp
  obtain ⟨id,pd⟩ := measure_drag d w φ h hn hc
  obtain ⟨iw,pw⟩ := measure_liquid d w φ h hn hc
  obtain ⟨is,ps⟩ := measure_solid d w φ h hn hc
  rw [rates_sum]
  refine ⟨((ic.add id).add iw).add is,?_⟩
  rw [integral_add' ((ic.add id).add iw) is,integral_add' (ic.add id) iw,integral_add' ic id,
    pd,pw,ps,←pc,←shock_integral d w φ hn]
  simp only [releases,timeline,generated]
  ring

theorem volume_balance (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    IntegrableOn (fun z => pairing d w j φ z + j.weight * testedSource d w φ bulkRate z)
      w.box volume ∧
    (∫ z in w.box, pairing d w j φ z + j.weight * testedSource d w φ bulkRate z) +
      j.weight * (frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
        timeline w (fun a e => slipLoss d a e φ)) =
    sectionAt d j φ (coupled w) w.finish - sectionAt d j φ (waiting w) w.start +
      boundary d w j φ := by
  obtain ⟨it,pt⟩ := pairing_integral d w j φ h hn hp
  obtain ⟨ir,pr⟩ := rate_measure d w φ h hn hp
  refine ⟨it.add (ir.const_mul _),?_⟩
  rw [integral_add it (ir.const_mul _),integral_const_mul,pt,add_assoc,←mul_add,pr]
  exact interaction d w j φ h hn hp hc

theorem field_interaction (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, (four fun b i => Wedge.work (φ b) (flux d w b i j) z) +
      j.weight * testedSource d w φ bulkRate z) +
    j.weight * (frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
      timeline w (fun a e => slipLoss d a e φ)) = 0 := by
  obtain ⟨h₀,h₁,hb⟩ := field_boundary w d j hs
  have t := (volume_balance d w j φ h hn hp hc).2
  rw [h₀,h₁,hb,sub_zero,add_zero] at t
  exact t

theorem measured_balance (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, pairing d w j φ z) +
      j.weight * ((∫ z in w.box, bulkWork d w φ z) + frontWork d w φ +
        ∑ i, fieldHeats d w φ i) = 0 := by
  rw [field_generated d w φ h hn (fun b => (hp b).continuous),
    (work_decomposition d w φ h hn hp).2]
  exact physical d w j φ h hn hp hc hs

theorem field_probe (h : S.Oriented) (hn : Nonexpanding S) :
    (∀ i, 0 < fieldHeats d w (probe w) i) ∧
    (∫ z in w.box, pairing d w .caloric (probe w) z) +
      (∫ z in w.box, bulkWork d w (probe w) z) + frontWork d w (probe w) +
      ∑ i, fieldHeats d w (probe w) i = 0 := by
  refine ⟨probe_detects d w h hn,?_⟩
  simpa only [Channel.weight,one_mul,add_assoc] using
    measured_balance d w .caloric (probe w) h hn (probe_smooth w) (probe_joined w) (probe_zero w)

theorem initial_gap (b : Bool) (z : X) (ht : z 0 ≤ 0) (hx : 0 < z 1) (hr : z 1 ≤ S.depth) :
    (field d w b true z).v z 2 - (field d w b false z).v z 2 = 2 * drift d (z 0) := by
  have he (i : Bool) : field d w b i z = wet d S.liquid 0 b i := by
    rw [field,if_pos (ht.trans S.time_pos.le),if_pos ht]
    simp only [waiting,sheet,initialGas,Row.atPoint,Row.east,still_pos,
      if_neg (not_le.mpr hx),if_pos hr]
  rw [he,he]
  change lateral d b true z - lateral d b false z = _
  simp only [lateral,sign,if_true,Bool.false_eq_true,if_false]
  ring

theorem streams_distinct :
    0 < volume (w.box ∩ {z | ∀ b, (field d w b false z).v z 2 < (field d w b true z).v z 2}) := by
  obtain ⟨t,ha,hb⟩ := exists_between w.early
  obtain ⟨x,hx,hr⟩ := exists_between S.deep
  let z : X := ![t,x,1/2,1/2]
  have hi (i : Slot) {a e : ℝ} (h : a < z i ∧ z i < e) :
      ∀ᶠ p : X in 𝓝 z, p i ∈ Set.Ioo a e :=
    (continuous_apply i).continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.1 h.2)
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  apply Measure.measure_pos_of_mem_nhds volume (x := z)
  filter_upwards [hi 0 ⟨ha,hb⟩,hi 1 ⟨hx,hr⟩,hi 2 hh,hi 3 hh] with p ht hp hu hv
  refine ⟨⟨⟨ht.1.le,(ht.2.trans (S.time_pos.trans w.late)).le⟩,?_,
    ⟨hu.1.le,hu.2.le⟩,hv.1.le,hv.2.le⟩,fun b => ?_⟩
  · rw [still_pos,still_pos]
    exact ⟨(w.left_neg.trans hp.1).le,(hp.2.trans w.right_gt).le⟩
  apply sub_pos.mp
  rw [initial_gap d w b p ht.2.le hp.1 hp.2.le]
  exact mul_pos (by norm_num) (drift_pos d _)

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.field_rate
#print axioms Kasumi.Impact.Film.rates_sum
#print axioms Kasumi.Impact.Film.rate_measure
#print axioms Kasumi.Impact.Film.volume_balance
#print axioms Kasumi.Impact.Film.field_interaction
#print axioms Kasumi.Impact.Film.measured_balance
#print axioms Kasumi.Impact.Film.field_probe
#print axioms Kasumi.Impact.Film.initial_gap
#print axioms Kasumi.Impact.Film.streams_distinct
