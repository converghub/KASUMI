import medium_rv_parcels_path

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter
open scoped Topology NNReal


def part (s t : ℝ) := t^2 * (s - 2*t/3) / (1+(t-s)^2)
def blend (l : List ℝ) (t : ℝ) := (l.map (fun s => part s t)).sum

theorem blend_cons (s : ℝ) (l : List ℝ) (t : ℝ) :
    blend (s :: l) t = part s t + blend l t := by simp [blend]

theorem part_continuous (s : ℝ) : Continuous (part s) := by
  unfold part
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => ne_of_gt (by positivity)

theorem blend_continuous (l : List ℝ) : Continuous (blend l) := by
  induction l with
  | nil => exact continuous_const (y := (0:ℝ))
  | cons s l ih =>
    rw [show blend (s :: l) = fun t => part s t + blend l t from funext (blend_cons s l)]
    exact (part_continuous s).add ih

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_cons
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.part_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.blend_continuous
