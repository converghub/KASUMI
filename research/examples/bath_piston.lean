import bath_cycle
import bath_positive

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release

abbrev Piston (d : Branch) (β : ℝ) (q : ℝ → ℝ) (u : Flow) :=
  Cycle (mix d) β (shockInput d) packet q u
abbrev remaining (d : Branch) (q : ℝ → ℝ) (u : Flow) :=
  heatIn (net (shockInput d) q) packet u
abbrev relaxation (d : Branch) (β : ℝ) (q : ℝ → ℝ) (u : Flow) :=
  rateK β (net (shockInput d) q) packet u
def shift (q : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, q s
def pressureInc (d : Branch) (q : ℝ → ℝ) (u : Flow) (t : ℝ) :=
  remaining d q u t / 16

variable {d : Branch} {β t : ℝ} {q : ℝ → ℝ} {u v : Flow}

theorem heat_split (d : Branch) (q : ℝ → ℝ) (u : Flow) (t : ℝ) :
    remaining d q u t = temp d u t - kinetic q t := by
  unfold remaining temp heatIn net
  ring

theorem piston_meter (h : Piston d β q u) (ht : t ∈ slab) :
    let k := relaxation d β q u
    mass u t = 8/15 ∧
    remaining d q u t + kinetic q t = shockInput d t + dragH u t +
      fluidH k u t + solidH k u t + slipH (mix d) u t := by
  obtain ⟨he,hm⟩ := zero_store h.rays
  have hc := conservation h.rays.solves ht
  refine ⟨hc.1.trans hm,?_⟩
  rw [heat_split,sub_add_cancel]
  unfold temp heatIn
  linarith only [he,hc.2]

theorem gross_zero (h : Piston d β q u) : temp d u 0 = 0 := by
  rw [temp,heatIn,shockInput_zero,(zero_store h.rays).1,zero_add,sub_self]

theorem stroke_eq (h : Piston d β q u) : Stroke (temp d u) q := by
  intro s hs
  rw [h.advance s hs,push]
  simp only [show heatIn (net (shockInput d) q) packet u =
    (fun z => temp d u z - kinetic q z) from funext (heat_split d q u),kinetic]

theorem piston_bounds (hβ : β ∈ slab) (h : Piston d β q u) :
    (∀ t ∈ slab, q t ∈ Icc (0:ℝ) (t * temp d u t / 8)) ∧
    (∀ t ∈ slab, remaining d q u t ∈ Ico (127 * temp d u t / 128) 1) ∧
    StrictMonoOn q slab ∧ StrictMonoOn (shift q) slab := by
  have he := stroke_bounds (heat_cont (shockInput_cont d) packet h.rays.solves.cont)
    h.cont (gross_zero h) (temp_grows hβ h.rays)
    (fun _ ht => (temp_range hβ h.rays ht).2) (stroke_eq h)
  refine ⟨he.1,?_,he.2.2⟩
  intro s hs
  rw [heat_split]
  exact he.2.1 s hs

theorem piston_floor (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    let m := Transmission.heatRate (solidWaves d)
    127*m*t^2/2048 ≤ q t ∧ 127*m*t^3/6144 ≤ shift q t := by
  apply stroke_lower (heat_cont (shockInput_cont d) packet h.rays.solves.cont)
    h.cont (gross_zero h) (temp_grows hβ h.rays)
    (fun _ hs => (temp_range hβ h.rays hs).2) (stroke_eq h) _ ht
  intro s hs
  refine le_trans ?_ (temp_range hβ h.rays hs).1
  rw [shockInput_components]
  have hp : 0 ≤ hit d := by linarith only [(arrival d).1.1]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (back_ok d).2.le (le_min hs.1 hp)))
    (le_add_of_nonneg_right (mul_nonneg (gas_valid d edge).2.1.le (le_max_left _ _)))

theorem piston_uncapped (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    remaining d q u t ∈ slab ∧
    relaxation d β q u t = (1 + β * remaining d q u t)/32 := by
  have he := (piston_bounds hβ h).2.1 t ht
  have hg := (gross_zero h).symm.le.trans
    ((temp_grows hβ h.rays).monotoneOn ⟨le_rfl,zero_le_one⟩ ht ht.1)
  have hh : remaining d q u t ∈ slab := ⟨by linarith only [he.1,hg],he.2.le⟩
  exact ⟨hh,by rw [relaxation,rateK,unclip hh]⟩

theorem piston_push (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    q t = (∫ z in (0:ℝ)..t, remaining d q u z)/8 := by
  rw [h.advance t ht,push]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun z hz => unclip (piston_uncapped hβ h ⟨hz.1,hz.2.trans ht.2⟩).1

theorem pressure_motion (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (shift q) (q t) t ∧ HasDerivAt q (2*pressureInc d q u t) t ∧
    0 < pressureInc d q u t ∧ 0 < q t ∧ 0 < shift q t := by
  have hs : t ∈ slab := ⟨ht.1.le,ht.2.le⟩
  have he := heat_cont (net_cont (shockInput_cont d) h.cont) packet h.rays.solves.cont
  have hh := Icc_mem_nhds ht.1 ht.2
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((he.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le)
    ((he.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) (he.continuousAt hh)
  have hl := piston_floor hβ h hs
  have hp := solid_output_pos d
  have ht' := ht.1
  refine ⟨integral_rate h.cont t,?_,?_,lt_of_lt_of_le (by positivity) hl.1,
    lt_of_lt_of_le (by positivity) hl.2⟩
  · apply ((hd.div_const 8).congr_deriv (show remaining d q u t/8 = 2*pressureInc d q u t by
      unfold pressureInc; ring)).congr_of_eventuallyEq
    filter_upwards [hh] with s hs'
    exact piston_push hβ h hs'
  · have hg := (shockInput_pos d ht.1).trans_le (temp_range hβ h.rays hs).1
    unfold pressureInc
    linarith only [hg,((piston_bounds hβ h).2.1 t hs).1]

theorem pressure_work (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    (∫ s in (0:ℝ)..t, 2 * pressureInc d q u s * q s) = kinetic q t := by
  have he : ContinuousOn (pressureInc d q u) slab :=
    (heat_cont (net_cont (shockInput_cont d) h.cont) packet h.rays.solves.cont).div_const 16
  have hz : q 0 = 0 := by rw [piston_push hβ h ⟨le_rfl,zero_le_one⟩]; simp
  have hi : ContinuousOn (fun s => 2 * pressureInc d q u s * q s) slab :=
    (continuousOn_const.mul he).mul h.cont.continuousOn
  have hh : (∫ s in (0:ℝ)..t, 2 * pressureInc d q u s * q s) = kinetic q t - kinetic q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((h.cont.pow 2).div_const 2).continuousOn _
      ((hi.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    intro s hs
    have hd := (pressure_motion hβ h ⟨hs.1,hs.2.trans_le ht.2⟩).2.1
    apply ((hd.pow 2).div_const 2).congr_deriv
    norm_num
    ring
  simpa only [kinetic,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_div,sub_zero] using hh

theorem piston_energy (hβ : β ∈ slab) (h : Piston d β q u)
    {z : Transmission.Probe} (hz : Covers d z) :
    let k := relaxation d β q u
    axialChange d z + storeE u 1 - 32/315 + kinetic q 1 +
      (shockInput d 1 + dragH u 1 + fluidH k u 1 + solidH k u 1 + slipH (mix d) u 1 -
        (∫ s in (0:ℝ)..1, 2 * pressureInc d q u s * q s)) = axialSupply := by
  have h₁ : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  dsimp only
  rw [← (piston_meter h h₁).2,pressure_work hβ h h₁,heat_split,temp,heatIn,
    packet_energy,shockInput_one]
  linarith only [axial_work hz]

theorem work_input (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab)
    (s : ℝ) (hs : s ∈ Icc 0 t) :
    |net (shockInput d) q s - shockInput d s| ≤ kinetic q t := by
  have ha : s ∈ slab := ⟨hs.1,hs.2.trans ht.2⟩
  have hm := (piston_bounds hβ h).2.2.1.monotoneOn ha ht hs.2
  rw [net,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
    (show 0 ≤ kinetic q s by unfold kinetic; positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (cycle_range h ha).1 hm 2) (by norm_num)

theorem work_feedback (hβ : β ∈ slab) (h : Piston d β q u) (k : Experiment d β v) :
    0 < kinetic q 1 ∧ Near u v (kinetic q 1 / 8) := by
  have h₁ : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  have hp : 0 < q 1 := by
    have := solid_output_pos d
    exact lt_of_lt_of_le (by positivity) (piston_floor hβ h h₁).1
  exact ⟨by unfold kinetic; positivity, (response_input (mix_range d) hβ (packet_fits _)
    h.rays k (work_input hβ h h₁)).1⟩

end Kasumi.Bath
end
#print axioms Kasumi.Bath.heat_split
#print axioms Kasumi.Bath.piston_meter
#print axioms Kasumi.Bath.gross_zero
#print axioms Kasumi.Bath.stroke_eq
#print axioms Kasumi.Bath.piston_bounds
#print axioms Kasumi.Bath.piston_floor
#print axioms Kasumi.Bath.piston_uncapped
#print axioms Kasumi.Bath.piston_push
#print axioms Kasumi.Bath.pressure_motion
#print axioms Kasumi.Bath.pressure_work
#print axioms Kasumi.Bath.piston_energy
#print axioms Kasumi.Bath.work_input
#print axioms Kasumi.Bath.work_feedback
