import GeneralFace

/-!
A scalar defect for one moving face. The signs of the mass flux and
entropy jump are tested separately, even at zero mass flux. The shock
and slip terms additionally expose both dissipations in the defect.
-/
noncomputable section
namespace Kasumi.General.Face.Pair

/-- Strict positivity and the constitutive monotonicity of a wave
are the only domain conditions. -/
def traceDomain (p : Pair) : Prop :=
  0 < p.minus.density ∧ 0 < p.plus.density ∧
    match p.mode with
    | .wave E => Monotone (E p.plus.density)
    | _ => True

/-- Absolute residuals for equalities and one-sided violations for
inequalities. Both tractions use the normal from minus to plus. -/
def traceDefect (p : Pair) : ℝ :=
  |dot p.normal p.normal - 1| + max 0 (-p.shock) + max 0 (-p.slip) +
    match p.mode with
    | .through =>
      |p.plus.density - p.minus.density| +
      (∑ i, |p.plus.velocity i - p.minus.velocity i|) +
      |p.plus.thermal - p.minus.thermal| + |p.plus.stored - p.minus.stored| +
      |p.plus.entropy - p.minus.entropy| +
      (∑ i, ∑ j, |p.plus.stress i j - p.minus.stress i j|) +
      (∑ i, |p.plus.conduction i - p.minus.conduction i|)
    | .wave E =>
      |p.massJump| + max 0 (-p.minus.massFlux p.normal p.speed) +
      (∑ i, |p.momentumJump i|) + |p.energyJump| +
      |dot p.plus.conduction p.normal - dot p.minus.conduction p.normal| +
      |p.minus.thermal - E p.minus.density p.minus.entropy| +
      |p.plus.thermal - E p.plus.density p.plus.entropy| +
      max 0 (p.minus.entropy - p.plus.entropy)
    | .material k c f w =>
      max 0 (-k) + |dot p.minus.velocity p.normal - p.speed| +
      |dot p.plus.velocity p.normal - p.speed| + |dot w p.normal - p.speed| +
      (∑ i, |p.minus.traction p.normal i -
        (k * (p.plus.velocity i - p.minus.velocity i) + c * p.normal i)|) +
      (∑ i, |p.plus.traction p.normal i - p.minus.traction p.normal i - f * p.normal i|) +
      |p.energyJump + dot (fun i => f * p.normal i) w|

theorem traceDefect_nonneg (p : Pair) : 0 ≤ p.traceDefect := by
  unfold traceDefect
  cases p.mode <;>
    repeat' first
      | exact abs_nonneg _
      | exact le_max_left _ _
      | apply Finset.sum_nonneg
      | apply add_nonneg
      | intro

theorem trace_iff {p : Pair} (h : p.traceDomain) : p.traceDefect = 0 ↔ p.Laws := by
  obtain ⟨hminus, hplus, hcal⟩ := h
  have laws : p.Laws ↔ dot p.normal p.normal = 1 ∧ 0 ≤ p.shock ∧ 0 ≤ p.slip ∧
      match p.mode with
      | .through => p.plus = p.minus
      | .wave E => p.WaveLaw E
      | .material k c f w => p.MaterialLaw k c f w :=
    ⟨fun H => ⟨H.unit, shock_nonneg H, slip_nonneg H, H.transmission⟩,
     fun ⟨hu, _, _, ht⟩ => ⟨hminus, hplus, hu, ht⟩⟩
  rw [laws, traceDefect]
  cases hm : p.mode <;>
    simp (disch := with_reducible_and_instances
      repeat' first
        | exact abs_nonneg _
        | exact le_max_left _ _
        | apply Finset.sum_nonneg
        | apply add_nonneg
        | intro)
      only [add_eq_zero_iff_of_nonneg, Finset.sum_eq_zero_iff_of_nonneg, Finset.mem_univ,
        true_implies, abs_eq_zero, max_eq_left_iff, neg_nonpos, sub_nonpos,
        massJump, momentumJump, energyJump, Pi.sub_apply, sub_eq_zero, and_assoc] <;>
    refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
  · cases p.plus
    cases p.minus
    simp only [Trace.mk.injEq, funext_iff]
  · rw [hm] at hcal
    exact ⟨fun ⟨a, b, c, d, e, f, g, i⟩ => ⟨a, b, c, d, e, f, g, i, hcal⟩,
      fun H => ⟨H.transport, H.forward, H.momentum, H.total, H.conduction,
        H.upstream, H.downstream, H.entropy⟩⟩
  · exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, add_eq_zero_iff_eq_neg.mp g⟩,
      fun H => ⟨H.friction, H.left, H.right, H.motion, H.traction, H.balance,
        add_eq_zero_iff_eq_neg.mpr H.total⟩⟩

end Kasumi.General.Face.Pair
#print axioms Kasumi.General.Face.Pair.traceDefect_nonneg
#print axioms Kasumi.General.Face.Pair.trace_iff
