import medium_barrier

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H]

/-- The stress is an ordinary mass image. Its preimage is a locally
Lipschitz function of the mass observation of displacement. -/
structure Feedback (L : Kernel H) (b : Body) where
  visible : Visible L b
  triangular : Triangular L
  recover : H → H
  lip : ∀ u, NearLip recover u
  force : ∀ q, gram L b (recover (gram L b q)) = stress L b q

variable (S : System H) (B : Feedback S.L S.b)

def unrestricted (L : Kernel H) (b : Body) (R : Feedback L b) : Barrier L b where
  visible := R.visible
  domain := univ
  domain_iff q := iff_of_true (mem_univ _) (fun p _ => by
    rw [triangular_volume L R.triangular]
    exact one_pos)
  trap _ := ⟨univ,isClosed_univ,Subset.rfl,fun _ _ _ => mem_univ _⟩
  recover := R.recover
  lip u _ := R.lip u
  force q _ := R.force q

def feedbackLift : Lift (weighted S) := barrierLift S (unrestricted _ _ B)

include B

theorem feedback_valid (q : H) : q ∈ Good S.L S.b.region :=
  ((unrestricted _ _ B).domain_iff q).mp (mem_univ _)

theorem feedback_horizon (q v : H) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x, OrdinaryMotion (weighted S) q v T x :=
  barrier_horizon S (unrestricted _ _ B) (feedback_valid S B q) v hT

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.feedback_valid
#print axioms Kasumi.FreeBoundary.Medium.feedback_horizon
