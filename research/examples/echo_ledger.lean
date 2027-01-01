import echo_reservoir
import echo_energy
import echo_tail

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


variable {d : Program} {w : History} {u : Flow} {β t : ℝ} {c : Release.Branch}

def axial (d : Program) (w : History) (t : ℝ) :=
  leftE d w t + normalE (signal d w) lag t
def supply (d : Program) (w : History) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, leftFlux d w (-1/2) s

theorem axial_work (d : Program) (w : History) (ht : t ∈ slab) :
    axial d w t - axial d w 0 + shock (signal d w) t = supply d w t + spent d w t := by
  have hj := normal_balance (signal d w) lag t
  have ha : (∫ s in (0:ℝ)..t, flux (signal d w) lag s) =
      ∫ s in (0:ℝ)..t, leftFlux d w (-lag) s + power d w s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hx => source_balance d w ⟨hx.1,hx.2.trans ht.2⟩
  have hl := (leftFlux_cont d w (-lag)).intervalIntegrable 0 t (μ := volume)
  have hb := tail_balance d w t
  rw [ha,intervalIntegral.integral_add hl ((power_cont d w).intervalIntegrable _ _)] at hj
  rw [intervalIntegral.integral_sub ((leftFlux_cont d w _).intervalIntegrable _ _) hl] at hb
  unfold axial supply spent
  linarith only [hj,hb]

theorem five (h : Experiment d c β w u) (ht : t ∈ slab) :
    let k := rateK β (input d w) packet u
    mass u t = 8/15 ∧
    w ⟨t,ht⟩ + spent d w t = shock (signal d w) t + dragH u t +
      fluidH k u t + solidH k u t + slipH (mix c) u t ∧
    axial d w t - axial d w 0 + storeE u t - 32/315 + w ⟨t,ht⟩ = supply d w t := by
  obtain ⟨he,hm⟩ := zero_store h.rays
  obtain ⟨hm',he'⟩ := conservation h.rays.solves ht
  rw [he,packet_energy] at he'
  have hθ := heat_identity h ht
  rw [generated,packet_energy] at hθ
  refine ⟨hm'.trans hm,?_,?_⟩
  · linarith only [he',hθ]
  · linarith only [hθ,axial_work d w ht]

theorem hot (hβ : β ∈ slab) (h : Experiment d c β w u) :
    let k := rateK β (input d w) packet u
    0 < shock (signal d w) 1 ∧ 0 < dragH u 1 ∧ 0 < fluidH k u 1 ∧
    0 < solidH k u 1 ∧ 0 < slipH (mix c) u 1 := by
  exact ⟨(by linarith only [(shock_window (signal d w) (t := 1) ⟨zero_le_one,le_rfl⟩).1]),
    (all_positive hβ h.rays).2⟩

end Kasumi.Echo
end
#print axioms Kasumi.Echo.axial_work
#print axioms Kasumi.Echo.five
#print axioms Kasumi.Echo.hot
