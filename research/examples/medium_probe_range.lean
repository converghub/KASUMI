import medium_feedback
import medium_collapse

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] (S : System H) (B : Feedback S.L S.b)

include B

theorem feedback_global (q v : H) :
    ∃ x, ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (weighted S) q v t x :=
  barrier_global S (unrestricted _ _ B) (feedback_valid S B q) v

theorem pulse_global (q v d : H) (M : ℝ) :
    ∃ x, ∀ t : ℝ, 0 ≤ t →
      OrdinaryMotion (launched (weighted S) M v (gram S.L S.b d)) q v t x :=
  protected_pulse S (unrestricted _ _ B) (feedback_valid S B q) v d M

/-- Membership in the actual mass range, without taking its closure,
is forced already by the acceleration at the launch time. -/
theorem pulse_range (q v u : H) {M : ℝ} (hM : 1 < M) :
    (∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x) ↔
      u ∈ Set.range (gram S.L S.b) :=
  protected_range S (unrestricted _ _ B) (feedback_valid S B q) v u hM

/-- The same launch has a unique forward motion or fails at time zero. -/
theorem pulse_dichotomy (q v u : H) {M : ℝ} (hM : 1 < M) :
    (∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x) ↔
      ∃ x, ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion (launched (weighted S) M v u) q v t x ∧
        ∀ y, OrdinaryMotion (launched (weighted S) M v u) q v t y → EqOn x y (Icc 0 t) :=
  protected_dichotomy S (unrestricted _ _ B) (feedback_valid S B q) v u hM

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.feedback_global
#print axioms Kasumi.FreeBoundary.Medium.pulse_global
#print axioms Kasumi.FreeBoundary.Medium.pulse_range
#print axioms Kasumi.FreeBoundary.Medium.pulse_dichotomy
