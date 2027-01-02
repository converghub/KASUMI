import medium_natural
import medium_weighted
import medium_triangular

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

def feedbackLift : Lift (weighted S) where
  visible := B.visible
  accel y := applied S (gram S.L S.b y.2.1) y.2.2 - B.recover (gram S.L S.b y.1)
  source y _ := by
    unfold net
    rw [map_sub,weighted_applied]
    exact congrArg (gram S.L S.b (applied S (gram S.L S.b y.2.1) y.2.2) - ·) (B.force y.1)
  regular y _ := by
    let f := fun z : State H => (z.1,gram S.L S.b z.2.1,z.2.2)
    have hf : NearLip f y := smooth_lip (contDiff_fst.prodMk
      (((gram S.L S.b).contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffAt
    have hg : NearLip (fun z : State H => gram S.L S.b z.1) y :=
      smooth_lip ((gram S.L S.b).contDiff.comp contDiff_fst).contDiffAt
    exact ((applied_lip S (f y)).comp hf).sub ((B.lip _).comp hg)

include B

theorem feedback_valid (q : H) : q ∈ Good S.L S.b.region := by
  intro p _
  rw [triangular_volume S.L B.triangular]
  exact one_pos

/-- Finite-time continuation using the observed rather than the full
velocity as the first quantity bounded by the energy. -/
theorem feedback_horizon (q v : H) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x, OrdinaryMotion (weighted S) q v T x := by
  let A := feedbackLift S B
  let G := gram S.L S.b
  let D := allowance (weighted S) q v T
  let V := D + ‖G‖ / 2
  simp_rw [ordinary_path_iff A]
  refine continue_path (x₀:=start q v) hT (open_valid (weighted S)) (drift_lip A)
    (feedback_valid S B q) ?_
  intro b hb x hi hd
  have hx : ∀ s ∈ Ico 0 b, OrdinaryMotion (weighted S) q v s x := fun _ hs =>
    (ordinary_path_iff A).mpr ⟨hi,fun _ hu => hd _ ⟨hu.1,hu.2.trans_lt hs.2⟩⟩
  have hbound (s) (hs : s ∈ Ico 0 b) : ‖G (x s).2.1‖ ≤ V ∧ heat (x s).2.2 ≤ D :=
    ordinary_control (S:=weighted S) (hx _ hs) (right_mem_Icc.mpr hs.1) (hs.2.le.trans hb.2)
  obtain ⟨a,ha⟩ := deriv_limit (y:=fun s => G (x s).1) (d:=fun s => G (x s).2.1)
    hb.1 (fun s hs => ⟨G.hasFDerivAt.comp_hasDerivAt s (first_rate (hd s hs).2),
      (hbound s hs).1⟩)
  have hl : Tendsto (fun s => B.recover (G (x s).1)) (𝓝[<] b) (𝓝 (B.recover a)) :=
    (B.lip a).at_continuous.tendsto.comp ha
  have ht : ContinuousOn (fun s => B.recover (G (x s).1)) (Ico 0 b) := by
    intro s hs
    exact ((B.lip _).at_continuous.comp (f:=fun t => G (x t).1)
      (G.continuous.continuousAt.comp (f:=fun t => (x t).1)
        (first_rate (hd s hs).2).continuousAt)).continuousWithinAt
  obtain ⟨M,hM⟩ := bounded_left hb.1 ht hl
  obtain ⟨C,hC⟩ := ports_bounded S (max V D)
  have hf (s) (hs : s ∈ Ico 0 b) :
      ‖A.accel (x s)‖ ≤ C+M ∧ ‖changes (weighted S) (x s).2.1 (x s).2.2‖ ≤ C := by
    obtain ⟨hv,hh⟩ := hbound s hs
    obtain ⟨hw,hz⟩ := hC _ _ (hv.trans (le_max_left ..)) (hh.trans (le_max_right ..))
    rw [weighted_changes]
    exact ⟨(norm_sub_le _ _).trans (add_le_add hw (hM s hs)),hz⟩
  obtain ⟨w,hw⟩ := deriv_limit (y:=fun s => (x s).2.1) (d:=fun s => A.accel (x s))
    hb.1 (fun s hs => ⟨first_rate (second_rate (hd s hs).2),(hf s hs).1⟩)
  obtain ⟨P,hP⟩ := bounded_left hb.1
    (fun s hs => (first_rate (second_rate (hd s hs).2)).continuousAt.continuousWithinAt) hw
  have hu (s) (hs : s ∈ Ico 0 b) : ‖drift A (x s)‖ ≤ max P (max (C+M) C) := by
    rw [drift,Prod.norm_def,Prod.norm_def]
    exact max_le_max (hP s hs) (max_le_max (hf s hs).1 (hf s hs).2)
  obtain ⟨z,hz⟩ := deriv_limit (y:=x) (d:=fun s => drift A (x s))
    hb.1 (fun s hs => ⟨(hd s hs).2,hu s hs⟩)
  exact ⟨z,feedback_valid S B z.1,hz⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.feedback_valid
#print axioms Kasumi.FreeBoundary.Medium.feedback_horizon
