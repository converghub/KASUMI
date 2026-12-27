import CaseForceCubeChecks

/-! Dimensionless force intervals for the two uniform rules and the
single-face pair. The latter changes the sign of its x component while leaving the transverse component strictly negative. -/
noncomputable section
namespace Kasumi.CaseForce.Cube

theorem origin : vec cube.u = 0 := by
  funext e
  exact Int.cast_zero

theorem drag_bound (s : Code) : |(ticks:ℝ) * drag (field s) - mark cube s| < 4 :=
  force_enclosure cube admissible graph_ok origin (fun _ => rfl) scales_checked.1 s

theorem side_bound (s : Code) : |(ticks:ℝ) * side (field s) - mark lateral s| < 4 :=
  force_enclosure lateral admissible transverse_ok origin (fun _ => rfl) scales_checked.2 s

theorem policy_bands :
    (-236668514694:ℝ) < ticks * drag (field 0) ∧ (ticks:ℝ) * drag (field 0) < -236668514685 ∧
    (260636730:ℝ) < ticks * drag (field awayCode) ∧
      (ticks:ℝ) * drag (field awayCode) < 260636739 := by
  have a := bracket cube (drag_bound 0) policy_limits.1
  have b := bracket cube (drag_bound awayCode) policy_limits.2
  norm_num only [Int.cast_neg,Int.cast_ofNat] at a b
  exact ⟨a.1,a.2,b⟩

theorem pair_bands :
    ((-5782745544:ℝ) < ticks * drag (field 20) ∧ (ticks:ℝ) * drag (field 20) < -5782745535) ∧
    ((59726319269:ℝ) < ticks * drag (field 28) ∧ (ticks:ℝ) * drag (field 28) < 59726319278) ∧
    ((-3263709900893:ℝ) < ticks * side (field 20) ∧
      (ticks:ℝ) * side (field 20) < -3263709900884) ∧
    ((-3276551028785:ℝ) < ticks * side (field 28) ∧
      (ticks:ℝ) * side (field 28) < -3276551028776) := by
  have a := bracket cube (drag_bound 20) pair_limits.1
  have b := bracket cube (drag_bound 28) pair_limits.2.1
  have c := bracket lateral (side_bound 20) pair_limits.2.2.1
  have d := bracket lateral (side_bound 28) pair_limits.2.2.2
  norm_num only [Int.cast_neg,Int.cast_ofNat] at a b c d
  exact ⟨a,b,c,d⟩

theorem neg_if {x : ℝ} (h : (ticks:ℝ) * x < 0) : x < 0 :=
  lt_of_mul_lt_mul_left (h.trans_eq (mul_zero (ticks:ℝ)).symm) ticks_pos.le

theorem pos_if {x : ℝ} (h : 0 < (ticks:ℝ) * x) : 0 < x :=
  (mul_pos_iff_of_pos_left ticks_pos).mp h

theorem policy_signs : drag (field 0) < 0 ∧ 0 < drag (field awayCode) :=
  ⟨neg_if (policy_bands.2.1.trans (by norm_num)),pos_if ((by norm_num : (0:ℝ) < 260636730).trans
    policy_bands.2.2.1)⟩

theorem pair_drag : drag (field 20) < 0 ∧ 0 < drag (field 28) ∧
    10 * |drag (field 20)| < |drag (field 28)| := by
  obtain ⟨⟨hl,hh⟩,⟨hk,_⟩,_⟩ := pair_bands
  have a := neg_if (hh.trans (by norm_num))
  have b := pos_if ((by norm_num : (0:ℝ) < 59726319269).trans hk)
  refine ⟨a,b,?_⟩
  rw [abs_of_neg a,abs_of_pos b]
  apply lt_of_mul_lt_mul_left _ ticks_pos.le
  linarith only [hl,hk]

theorem pair_side : side (field 20) < 0 ∧ side (field 28) < 0 :=
  ⟨neg_if (pair_bands.2.2.1.2.trans (by norm_num)),neg_if (pair_bands.2.2.2.2.trans (by norm_num))⟩

theorem pair_independent :
    drag (field 20) * side (field 28) ≠ drag (field 28) * side (field 20) :=
  ne_of_gt ((mul_neg_of_pos_of_neg pair_drag.2.1 pair_side.1).trans
    (mul_pos_of_neg_of_neg pair_drag.1 pair_side.2))

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.origin
#print axioms Kasumi.CaseForce.Cube.drag_bound
#print axioms Kasumi.CaseForce.Cube.side_bound
#print axioms Kasumi.CaseForce.Cube.policy_bands
#print axioms Kasumi.CaseForce.Cube.pair_bands
#print axioms Kasumi.CaseForce.Cube.neg_if
#print axioms Kasumi.CaseForce.Cube.pos_if
#print axioms Kasumi.CaseForce.Cube.policy_signs
#print axioms Kasumi.CaseForce.Cube.pair_drag
#print axioms Kasumi.CaseForce.Cube.pair_side
#print axioms Kasumi.CaseForce.Cube.pair_independent
