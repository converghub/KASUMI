import bath_response
import bath_release
import bath_balance
import shear_axial

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release

def mix (d : Branch) := contactP d / (1+contactP d)
/-- Packet estimates use the uniform rate window even when the effective
heat input deducts work from the gross shock contribution. -/
abbrev PacketRun (d : Branch) (β : ℝ) (A : ℝ → ℝ) (u : Flow) :=
  Response (mix d) β A packet u
abbrev Experiment (d : Branch) (β : ℝ) (u : Flow) :=
  PacketRun d β (shockInput d) u
abbrev temp (d : Branch) (u : Flow) := heatIn (shockInput d) packet u
abbrev coeff (d : Branch) (β : ℝ) (u : Flow) := rateK β (shockInput d) packet u
def losses (d : Branch) (β : ℝ) (u : Flow) (t : ℝ) :=
  shockInput d t + dragH u t + fluidH (coeff d β u) u t +
    solidH (coeff d β u) u t + slipH (mix d) u t

variable {d : Branch} {A : ℝ → ℝ} {u : Flow} {β t : ℝ}

theorem mix_interval (d : Branch) : mix d ∈ Ioo (1/2:ℝ) 1 := by
  have hp : 1 < contactP d := (post (bracket d)).2.1
  have hr : 0 < 1+contactP d := by linarith
  exact ⟨(lt_div_iff₀ hr).mpr (by linarith),(div_lt_iff₀ hr).mpr (by linarith)⟩

theorem mix_range (d : Branch) : mix d ∈ slab :=
  ⟨(by linarith only [(mix_interval d).1]),(mix_interval d).2.le⟩

theorem zero_store (h : PacketRun d β A u) :
    storeE u 0 = startE packet ∧ mass u 0 = 8/15 := by
  unfold storeE startE mass
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [h.initial i x hx]
  · rw [← packet_momentum]
    apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact h.initial i

theorem meter (h : Experiment d β u) (ht : t ∈ slab) :
    mass u t = 8/15 ∧ temp d u t = losses d β u t := by
  obtain ⟨he,hm⟩ := zero_store h
  have hc := conservation h.solves ht
  refine ⟨hc.1.trans hm,?_⟩
  unfold temp heatIn losses coeff
  linarith only [he,hc.2]

theorem rate_pos (hβ : β ∈ slab) (d : Branch) (u : Flow) (t : ℝ) :
    0 < coeff d β u t := lt_of_lt_of_le (by norm_num) (rate_window hβ _ _ _ _).1

/-- Gross heat uses the shock contribution even when the kinetic rate
depends on another input. These bounds concern gross heat only. -/
theorem temp_range (hβ : β ∈ slab) (h : PacketRun d β A u) (ht : t ∈ slab) :
    temp d u t ∈ Ico (shockInput d t) 1 := by
  have h₁ := energy_falls h.solves (mix_range d)
    (fun r _ => le_trans (by norm_num) (rate_window hβ A packet u r).1)
    (show 0 ∈ slab from ⟨le_rfl,zero_le_one⟩) ht ht.1
  have h₂ : 0 ≤ storeE u t := Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  unfold temp heatIn
  exact ⟨by linarith only [h₁,(zero_store h).1],by linarith only [h₂,unsaturated d ht]⟩

theorem actual_rate (hβ : β ∈ slab) (h : Experiment d β u) (ht : t ∈ slab) :
    coeff d β u t = (1 + β * temp d u t)/32 := by
  have ha : 0 ≤ temp d u t :=
    (shockInput_zero d).symm.le.trans ((shockInput_mono d ht.1).trans (temp_range hβ h ht).1)
  unfold coeff rateK clip
  rw [min_eq_right (temp_range hβ h ht).2.le,max_eq_right ha]

theorem temp_grows (hβ : β ∈ slab) (h : PacketRun d β A u) :
    StrictMonoOn (temp d u) slab := by
  intro s hs t ht hst
  have hc := energy_falls h.solves (mix_range d)
    (fun r _ => le_trans (by norm_num) (rate_window hβ A packet u r).1)
  unfold temp heatIn
  linarith only [shockInput_strict d hst,hc hs ht hst.le]

theorem total_work (h : Experiment d β u) {z : Transmission.Probe} (hz : Covers d z) :
    axialChange d z + storeE u 1 - 32/315 + losses d β u 1 = axialSupply := by
  have he := (meter h (t := 1) ⟨zero_le_one,le_rfl⟩).2
  rw [← he,temp,heatIn,packet_energy,shockInput_one]
  linarith only [axial_work hz]

theorem bounded_drive (hβ : β ∈ slab) (h : PacketRun d β A u) :
    Controlled (drive β A packet u) (1/8) :=
  drive_size hβ _ _ (solution_bound (mix_range d) hβ (packet_fits _) h)

theorem foot (hβ : β ∈ slab) (h : PacketRun d β A u)
    (i : Idx) (ht : t ∈ slab) {x : ℝ} (hx : x ∈ Icc t 1) :
    |u i t x-packet i (x-t)| ≤ t/8 := by
  have ha := tube_forward (run_system h) (bounded_drive hβ h) le_rfl ht.1
    (by simpa only [zero_add] using ht.2) hx.1 hx.2 i
  rw [zero_add,h.initial i _ ⟨sub_nonneg.mpr hx.1,(sub_le_self x ht.1).trans hx.2⟩] at ha
  linarith only [ha]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.mix_interval
#print axioms Kasumi.Bath.mix_range
#print axioms Kasumi.Bath.zero_store
#print axioms Kasumi.Bath.meter
#print axioms Kasumi.Bath.rate_pos
#print axioms Kasumi.Bath.temp_range
#print axioms Kasumi.Bath.actual_rate
#print axioms Kasumi.Bath.temp_grows
#print axioms Kasumi.Bath.total_work
#print axioms Kasumi.Bath.bounded_drive
#print axioms Kasumi.Bath.foot
