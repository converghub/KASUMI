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
    ∃ x, ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (weighted S) q v t x := by
  simp_rw [ordinary_path_iff (feedbackLift S B)]
  refine assemble_path (drift_lip (feedbackLift S B)) (fun _ ht => ?_)
  obtain ⟨x,hx⟩ := feedback_horizon S B q v ht
  exact ⟨x,(ordinary_path_iff (feedbackLift S B)).mp hx⟩

theorem pulse_global (q v d : H) (M : ℝ) :
    ∃ x, ∀ t : ℝ, 0 ≤ t →
      OrdinaryMotion (launched (weighted S) M v (gram S.L S.b d)) q v t x := by
  rw [← weighted_launch]
  exact feedback_global (launched S M (gram S.L S.b v) d) B q v

/-- Membership in the actual mass range, without taking its closure,
is forced already by the acceleration at the launch time. -/
theorem pulse_range (q v u : H) {M : ℝ} (hM : 1 < M) :
    (∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x) ↔
      u ∈ Set.range (gram S.L S.b) := by
  constructor
  · intro h
    have init (d : H) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → State H}
        (hx : OrdinaryMotion (launched (weighted S) M v d) q v T x) :
        ∃ a : H, gram S.L S.b a = applied (launched (weighted S) M v d) v 0 -
          stress S.L S.b q := by
      obtain ⟨a,_,ha⟩ := (hx.2 0 (left_mem_Icc.mpr hT)).2.2.1
      rw [hx.1] at ha
      refine ⟨a,ext_inner_right ℝ fun w => ?_⟩
      rw [gram_inner,inner_sub_left,stress_work S.L S.b (feedback_valid S B q)]
      exact eq_sub_of_add_eq (ha w)
    obtain ⟨T,hT,x,hx⟩ := h
    obtain ⟨y,hy⟩ := pulse_global S B q v 0 M
    rw [map_zero] at hy
    obtain ⟨a,ha⟩ := init u hT.le hx
    obtain ⟨c,hc⟩ := init 0 le_rfl (hy 0 le_rfl)
    have hd := launch_difference (weighted S) M v 0 u 1
    rw [one_smul,zero_add,mul_one] at hd
    refine ⟨(Reaction.push (incident M))⁻¹ • (a-c),?_⟩
    rw [map_smul,map_sub,ha,hc,sub_sub_sub_cancel_right,hd,
      inv_smul_smul₀ (prescribed hM).2.2.ne']
  · rintro ⟨d,rfl⟩
    obtain ⟨x,hx⟩ := pulse_global S B q v d M
    exact ⟨1,one_pos,x,hx 1 one_pos.le⟩

/-- The same launch has a unique forward motion or fails at time zero. -/
theorem pulse_dichotomy (q v u : H) {M : ℝ} (hM : 1 < M) :
    (∃ T > (0:ℝ), ∃ x, OrdinaryMotion (launched (weighted S) M v u) q v T x) ↔
      ∃ x, ∀ t : ℝ, 0 ≤ t →
        OrdinaryMotion (launched (weighted S) M v u) q v t x ∧
        ∀ y, OrdinaryMotion (launched (weighted S) M v u) q v t y → EqOn x y (Icc 0 t) := by
  constructor
  · intro h
    obtain ⟨d,rfl⟩ := (pulse_range S B q v u hM).mp h
    rw [← weighted_launch]
    let Z := launched S M (gram S.L S.b v) d
    obtain ⟨x,hx⟩ := feedback_global Z B q v
    exact ⟨x,fun t ht => ⟨hx t ht,fun _ hy => ordinary_unique (feedbackLift Z B) (hx t ht) hy⟩⟩
  · rintro ⟨x,hx⟩
    exact ⟨1,one_pos,x,(hx 1 one_pos.le).1⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.feedback_global
#print axioms Kasumi.FreeBoundary.Medium.pulse_global
#print axioms Kasumi.FreeBoundary.Medium.pulse_range
#print axioms Kasumi.FreeBoundary.Medium.pulse_dichotomy
