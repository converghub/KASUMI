import ImpactReleaseLawTimeline
import ImpactReleaseStages
import ImpactSecondPositive

/-! Only the liquid plateaux contribute slip production. The two
temperature-weighted traces recover the actual contact integral
with no separate contribution from the fan interior. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge
open Kasumi.Impact.Film.Second (halfOn interfaceOn half_nonneg full_contact across beside
  middle reflected_slip pool backing transit driven liquid solid Detects area_pos share_pos)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (φ : Bool → Scalar)

def interfaceProduction := throughout w (interfaceOn d i φ)

theorem run_slip (ψ : Scalar) :
    (run d w b i).slip ψ = throughout w (halfOn d ψ) := by
  simp only [run,across,Film.Second.early,middle,late,beforeFan,beyondFan,expansion,
    fanTile,beside,Pi.add_apply,throughout,early,waiting,crossing,upstream,downstream,
    halfOn,support,travel,moving,reflected_slip,Film.Second.incoming,pool,backing,transit,driven,
    Film.Second.gas,liquid,solid,Film.Second.cell,Pi.zero_apply,add_zero,zero_add]

theorem trace_sum (hc : Joined φ) :
    (run d w false i).slip (φ false ∘ lip false) +
      (run d w true i).slip (φ true ∘ lip true) = interfaceProduction d w i φ := by
  rw [run_slip,run_slip,interfaceProduction]
  unfold throughout early
  linear_combination full_contact d i φ w.start 0 (waiting w) hc +
    full_contact d i φ 0 S.arrive (crossing w) hc +
    full_contact d i φ S.arrive w.finish (upstream w) hc +
    full_contact d i φ S.arrive w.finish (downstream w) hc

variable (ho : S.Oriented) (hn : Expanding S)
include ho hn

theorem later_nonneg {ψ : Scalar} (h : ∀ z, 0 ≤ ψ z) :
    0 ≤ halfOn d ψ S.arrive w.finish (upstream w) +
      halfOn d ψ S.arrive w.finish (downstream w) :=
  add_nonneg (half_nonneg d (before_valid d w hn) h) (half_nonneg d (ahead_valid d w ho) h)

theorem interface_nonneg (hc : Joined φ) (hφ : ∀ j z, 0 ≤ φ j z) :
    0 ≤ interfaceProduction d w i φ := by
  have h (j : Bool) : 0 ≤ (run d w j i).slip (φ j ∘ lip j) := by
    rw [run_slip,throughout,early]
    have hp (z : X) : 0 ≤ (φ j ∘ lip j) z := hφ j _
    exact add_nonneg (add_nonneg (half_nonneg d (waiting_valid d w) hp)
      (half_nonneg d (crossing_valid d w) hp)) (later_nonneg d w ho hn hp)
  rw [←trace_sum d w i φ hc]
  exact add_nonneg (h false) (h true)

theorem interface_pos (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hφ : ∀ j z, 0 ≤ φ j z) (hd : Detects w φ) : 0 < interfaceProduction d w i φ := by
  rw [←trace_sum d w i φ hc,run_slip,run_slip,throughout,throughout,early,early]
  have h (j : Bool) (z : X) : 0 ≤ (φ j ∘ lip j) z := hφ j _
  have ha : 0 < halfOn d (φ false ∘ lip false) w.start 0 (waiting w) := by
    simp only [waiting,support,halfOn,zero_add,add_zero]
    exact mul_pos (share_pos d S.liquid) (area_pos w φ (hp false) (hφ false) hd)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha
      (half_nonneg d (crossing_valid d w) (h false))) (later_nonneg d w ho hn (h false)))
    (add_nonneg (add_nonneg (half_nonneg d (waiting_valid d w) (h true))
      (half_nonneg d (crossing_valid d w) (h true))) (later_nonneg d w ho hn (h true)))

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.run_slip
#print axioms Kasumi.Impact.Film.Release.Second.trace_sum
#print axioms Kasumi.Impact.Film.Release.Second.later_nonneg
#print axioms Kasumi.Impact.Film.Release.Second.interface_nonneg
#print axioms Kasumi.Impact.Film.Release.Second.interface_pos
