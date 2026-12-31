import ImpactReinforcedIdentification

/-! One common additive volume correction on the physical fronts
of all compression experiments fixes the normal responses. Neither
access to off-history energies nor an independent pressure table is
needed. This rigidity uses a common correction, not independent fits
for different incoming Mach numbers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Interface (Caloric)

variable {r : Rig} {S : Material} {f : ℝ → ℝ} {w m : ℝ} {Q : Bool → ℝ}

theorem pressure_cancellation {u : Caloric} {τ s p : ℝ}
    (h₀ : HasDerivAt (fun y => u.U y s) p τ)
    (h₁ : HasDerivAt (fun y => (correctedChart u f).U y s) p τ) :
    HasDerivAt f 0 τ := by
  simpa only [correctedChart,add_sub_cancel_left,sub_self] using h₁.sub h₀

theorem front_pressure (hp : FrontReadings r S f) (j : Bool) :
    HasDerivAt f 0 (site r j) := by
  let x := station r
  have hx : x 2 < 2 := by change (3:ℝ)/2 < 2; norm_num
  have h₀ := physical_front r false x hx
  have h₁ := (hp false x hx).1
  cases j
  · exact pressure_cancellation (f := f) h₀.left.pressure h₁.left.pressure
  exact pressure_cancellation (f := f) h₀.right.pressure h₁.right.pressure

theorem common_front_rigidity (h : Twin r w S) (ha : AxialData r S f Q m)
    (M : ℝ) (hF : ContDiff ℝ 2 f)
    (hp : ∀ q, SameSweep r M q → FrontReadings q S f) : Q = uncorrected r := by
  refine sweeps_recover h ha M hF ?_
  rintro τ (⟨q,hq,rfl⟩|⟨j,rfl⟩)
  · exact front_pressure (hp q hq) true
  exact front_pressure ha.front j

theorem zero_shift (τ : ℝ) : AtVolume (fun _ => 0) τ ((fun _ => 0) τ) :=
  Eventually.of_forall fun _ => (zero_mul _).symm

theorem every_front (h : Twin r w S) (q : Rig) (hq : Family r q) :
    FrontReadings q S (fun _ => 0) :=
  all_fronts (same_family h hq) (W := fun _ => 0) (fun τ _ => zero_shift τ)

theorem base_response (h : Twin r w S) :
    AxialData r S (fun _ => 0) (uncorrected r) (mixedMargin r) := by
  refine ⟨every_front h r (family_self r),mixed_margin_pos r,?_,?_⟩
  · intro j i x hx hy
    have he : correctedChart (referenceAt r j i x hx) (fun _ => 0) =
        referenceAt r j i x hx := by
      simp [correctedChart]
    rw [TestBound,he]
    exact twin_elliptic h hx hy j i EventuallyEq.rfl
  intro j i x hx hy
  exact (axial_rates j i h (centered_second (zero_shift _)) hx hy).1

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.pressure_cancellation
#print axioms Kasumi.Impact.Atlas.Reinforced.front_pressure
#print axioms Kasumi.Impact.Atlas.Reinforced.common_front_rigidity
#print axioms Kasumi.Impact.Atlas.Reinforced.zero_shift
#print axioms Kasumi.Impact.Atlas.Reinforced.every_front
#print axioms Kasumi.Impact.Atlas.Reinforced.base_response
