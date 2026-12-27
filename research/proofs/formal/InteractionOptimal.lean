import InteractionExposure

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω)
variable (s : Instant a) (P : FlowData) (T : Buried.Train a) (ξ : ℝ)
    {H : List ℝ} {ε η : ℝ} (hs : Schedule a 0 H) (he : 0 ≤ ε) (hh : 0 ≤ η)

theorem latest_only :
    exposure W = exposure (retimed W (latest a)) ↔
      ∀ᵐ x ∂W.μ, W.time x = latest a := by
  letI := finite_aperture W
  have h₁ (x : Ω) : lag a (W.time x) ≤ lag a (latest a) :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (W.time x).property.2 (by norm_num))
  have hn : 0 ≤ (fun x => lag a (latest a) - lag a (W.time x)) :=
    fun x => sub_nonneg.mpr (h₁ x)
  have hz := integral_eq_zero_iff_of_nonneg hn
    ((integrable_const _).sub W.finite)
  rw [integral_sub (integrable_const _) W.finite,integral_const,smul_eq_mul,sub_eq_zero] at hz
  rw [retimed_mass,eq_comm,exposure,hz]
  constructor
  · intro heq
    filter_upwards [heq] with x hx
    apply Subtype.ext
    change lag a (latest a) - lag a (W.time x) = 0 at hx
    unfold lag at hx
    linarith
  intro heq
  filter_upwards [heq] with x hx
  simp only [hx,sub_self,Pi.zero_apply]

include he hh in
theorem no_time_resolution (ha : P.α≠0) (v : Channels) :
    canRead W s P T ξ ε η v ↔ canRead (retimed W (meanTime W)) s P T ξ ε η v := by
  rw [observed_ball W s P ξ ha he hh,observed_ball _ s P ξ ha he hh,single_instant]

theorem same_radius (N : ℕ) (H : List ℝ) (ε η : ℝ) :
    threshold (retimed W (meanTime W)) H N ε η = threshold W H N ε η := by
  rw [threshold,threshold,single_instant]

include hs he hh in
theorem best_time (N : ℕ) :
    threshold (retimed W (latest a)) H N ε η ≤ threshold W H N ε η ∧
    threshold W H N ε η ≤ threshold (retimed W (initial a)) H N ε η := by
  have hn := mul_nonneg (end_time hs).1 (add_nonneg he hh)
  have hl : exposure (retimed W (initial a)) ≤ exposure W := by
    rw [retimed_mass,initial,lag]
    simpa only [zero_div,add_zero] using (exposure_bounds W).1
  have hu : exposure W ≤ exposure (retimed W (latest a)) := by
    rw [retimed_mass]; exact (exposure_bounds W).2
  exact ⟨min_le_min (div_le_div_of_nonneg_left hn (exposure_pos W) hu) le_rfl,
    min_le_min (div_le_div_of_nonneg_left hn (exposure_pos _) hl) le_rfl⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.latest_only
#print axioms Kasumi.Interaction.no_time_resolution
#print axioms Kasumi.Interaction.same_radius
#print axioms Kasumi.Interaction.best_time
