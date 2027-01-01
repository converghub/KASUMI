import medium_port
import medium_integral

/-! Apply the positive part before the smooth compression formulas.
The local estimate includes points where the receiver switches on or off. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding reversible
open MeasureTheory Material.Sweep Reaction
open scoped RealInnerProductSpace
namespace Port

variable {E : Type} [NormedAddCommGroup E] {f : E → ℝ} {z : E}

theorem mach_smooth : ContDiff ℝ 1 mach := by
  unfold mach
  have hi : ContDiff ℝ 1 (fun r : ℝ => r) := contDiff_id
  have hs : ContDiff ℝ 1 (fun r : ℝ => 9*r^2+16) :=
    (contDiff_const.mul (hi.pow 2)).add contDiff_const
  exact ((contDiff_const.mul hi).add (hs.sqrt (by intro x; dsimp; positivity))).div_const 4

theorem push_local (h : NearLip f z) : NearLip (fun y => push (f y)) z :=
  ((smooth_lip mach_smooth.contDiffAt).comp h.posPart).mul h.posPart

theorem shock_local (h : NearLip f z) : NearLip (fun y => heat (f y)) z := by
  have ha := mach_smooth
  let g := fun r : ℝ => mach r * r * r * ((mach r)^2-1) / (2*((mach r)^2+2))
  have hg : ContDiff ℝ 1 g := by
    unfold g
    have hi : ContDiff ℝ 1 (fun r : ℝ => r) := contDiff_id
    refine (((ha.mul hi).mul hi).mul ((ha.pow 2).sub contDiff_const)).div
      (contDiff_const.mul ((ha.pow 2).add contDiff_const)) ?_
    intro x
    dsimp
    positivity
  exact (smooth_lip hg.contDiffAt).comp h.posPart

theorem rev_local (h : NearLip f z) : NearLip (fun y => reversible (f y)) z := by
  have ha := mach_smooth
  let g := fun r : ℝ => mach r * (3*(mach r)^2/((mach r)^2+2)-1)/2
  have hg : ContDiff ℝ 1 g := by
    unfold g
    refine (ha.mul (((contDiff_const.mul (ha.pow 2)).div
      ((ha.pow 2).add contDiff_const) ?_).sub contDiff_const)).div_const 2
    intro x
    dsimp
    positivity
  exact (smooth_lip hg.contDiffAt).comp h.posPart

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : Port H)

theorem velocity_smooth : ContDiff ℝ 1 (fun p : H × Vec => ⟪b.probe p.2,p.1⟫) :=
  (b.smooth.comp contDiff_snd).inner ℝ contDiff_fst

theorem relative_lip (p : H × Vec) :
    NearLip (fun z : H × Vec => b.wind z.2 - ⟪b.probe z.2,z.1⟫) p :=
  smooth_lip (((b.regular.comp contDiff_snd).sub b.velocity_smooth).contDiffAt)

variable (v : H)

theorem rev_lip : NearLip b.rev v := by
  letI := b.finite
  apply integral_lip (f := fun w x => reversible (b.wind x-⟪b.probe x,w⟫))
    b.compact b.inside
  intro x _
  exact rev_local (b.relative_lip (v,x))

theorem shock_lip : NearLip b.shock v := by
  letI := b.finite
  apply integral_lip (f := fun w x => heat (b.wind x-⟪b.probe x,w⟫))
    b.compact b.inside
  intro x _
  exact shock_local (b.relative_lip (v,x))

theorem input_lip : NearLip b.input v := by
  letI := b.finite
  apply integral_lip (f := fun w x => supply (b.wind x) ⟪b.probe x,w⟫)
    b.compact b.inside
  intro x _
  have hr := b.relative_lip (v,x)
  have hs := (push_local hr).mul (smooth_lip b.velocity_smooth.contDiffAt)
  simpa only [power_split] using (hs.add (rev_local hr)).add (shock_local hr)

theorem loss_lip : NearLip b.loss v := by
  letI := b.finite
  apply integral_lip (f := fun w x => ⟪b.probe x,w⟫^2)
    b.compact b.inside
  intro x _
  exact smooth_lip ((b.velocity_smooth.pow 2).contDiffAt)

variable [CompleteSpace H]

theorem load_lip : NearLip b.load v := by
  letI := b.finite
  apply integral_lip (f := fun w x => push (b.wind x-⟪b.probe x,w⟫) • b.probe x)
    b.compact b.inside
  intro x _
  exact (push_local (b.relative_lip (v,x))).smul
    (smooth_lip ((b.smooth.comp contDiff_snd).contDiffAt))

theorem drag_lip : NearLip b.drag v := by
  letI := b.finite
  apply integral_lip (f := fun w x => ⟪b.probe x,w⟫ • b.probe x)
    b.compact b.inside
  intro x _
  exact smooth_lip ((b.velocity_smooth.smul (b.smooth.comp contDiff_snd)).contDiffAt)

end Port
end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.Port.mach_smooth
#print axioms Kasumi.FreeBoundary.Medium.Port.push_local
#print axioms Kasumi.FreeBoundary.Medium.Port.shock_local
#print axioms Kasumi.FreeBoundary.Medium.Port.rev_local
#print axioms Kasumi.FreeBoundary.Medium.Port.velocity_smooth
#print axioms Kasumi.FreeBoundary.Medium.Port.relative_lip
#print axioms Kasumi.FreeBoundary.Medium.Port.rev_lip
#print axioms Kasumi.FreeBoundary.Medium.Port.shock_lip
#print axioms Kasumi.FreeBoundary.Medium.Port.input_lip
#print axioms Kasumi.FreeBoundary.Medium.Port.loss_lip
#print axioms Kasumi.FreeBoundary.Medium.Port.load_lip
#print axioms Kasumi.FreeBoundary.Medium.Port.drag_lip
