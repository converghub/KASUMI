import ImpactEntropyFlux

/-! Distributional laws on the fixed box. No continuity assumption on a
function of entropy is required. It takes only finitely many values on
the physical panels up to a set of volume zero. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

namespace Incident

variable (i : Incident) (b : Load) {G : ℝ → ℝ}

theorem incidentRate_nonneg (h : Monotone G) : 0 ≤ i.incidentRate G := by
  apply mul_nonneg i.Z_pos.le
  apply sub_nonneg.mpr
  apply h
  rw [post,Fluid.entropy_post]
  exact le_add_of_nonneg_right (mul_pos i.a.g.capacity (i.a.σ_pos i.strong)).le

theorem reflectedRate_nonneg (h : Monotone G) : 0 ≤ i.reflectedRate b G := by
  rcases le_or_gt (i.delta b) 0 with h'|h'
  · rw [i.reflectedRate_zero b G h']
  apply mul_nonneg (i.post.Z_pos (le_max_left _ _)).le
  apply sub_nonneg.mpr
  apply h
  rw [i.entropy_out]
  exact le_add_of_nonneg_right (mul_pos i.post.g.capacity
    (i.post.σ_pos (lt_max_of_lt_right h'))).le

end Incident

namespace Window

variable {S : Stack} (w : Window S) (h : S.Oriented) (φ : Scalar)
  (hp : ContDiff ℝ 1 φ) (hs : w.Supported φ)

include h hp hs

theorem phase_mass (m : Matter) :
    IntegrableOn (Wedge.work φ (w.phaseMass m)) w.box volume ∧
      (∫ z in w.box, ∑ k, w.phaseMass m k z * dx k φ z) = 0 := by
  rw [w.phaseMass_eq]
  have p := w.weighted (fun _ => if Matter.gas = m then 1 else 0)
    (fun _ => if Matter.liquid = m then 1 else 0) (if Matter.solid = m then 1 else 0)
    φ h hp hs
  rw [w.gas_const,w.liquid_const,add_zero,add_zero] at p
  exact p

theorem three_masses :
    (∫ z in w.box, ∑ k, w.phaseMass .gas k z * dx k φ z) = 0 ∧
    (∫ z in w.box, ∑ k, w.phaseMass .liquid k z * dx k φ z) = 0 ∧
    (∫ z in w.box, ∑ k, w.phaseMass .solid k z * dx k φ z) = 0 :=
  ⟨(w.phase_mass h φ hp hs .gas).2,(w.phase_mass h φ hp hs .liquid).2,
    (w.phase_mass h φ hp hs .solid).2⟩

theorem phase_entropy (s : ℝ) (m : Matter) :
    IntegrableOn (Wedge.work φ (w.phaseEntropy s m)) w.box volume ∧
      (∫ z in w.box, ∑ k, w.phaseEntropy s m k z * dx k φ z) + w.phaseProduction m φ = 0 := by
  rw [w.phaseEntropy_eq,←w.phase_identity m hp.continuous]
  exact w.weighted _ _ _ _ h hp hs

theorem entropy_balance (s : ℝ) :
    IntegrableOn (Wedge.work φ (w.entropyFlux s)) w.box volume ∧
      (∫ z in w.box, ∑ k, w.entropyFlux s k z * dx k φ z) +
        (w.gasProduction φ + w.liquidProduction φ) = 0 := by
  rw [←w.gas_identity hp.continuous,←w.liquid_identity]
  exact w.weighted id id s φ h hp hs

theorem renormalized_inequality (hn : ∀ z, 0 ≤ φ z) {G W : ℝ → ℝ} (u : ℝ)
    (hg : Monotone G) (hw : Monotone W) :
    (∫ z in w.box, ∑ k, w.transport G W u k z * dx k φ z) ≤ 0 := by
  have g : 0 ≤ w.gasDefect G φ := add_nonneg
    (mul_nonneg (span_nonneg _ _ _ hn) (S.gas.incidentRate_nonneg hg)) (add_nonneg
      (mul_nonneg (span_nonneg _ _ _ hn) (S.gas.reflectedRate_nonneg _ hg))
      (mul_nonneg (span_nonneg _ _ _ hn) (S.gas.reflectedRate_nonneg _ hg)))
  have k : 0 ≤ w.liquidDefect W φ := add_nonneg
    (mul_nonneg (span_nonneg _ _ _ hn) (S.water.incidentRate_nonneg hw))
    (mul_nonneg (span_nonneg _ _ _ hn) (S.water.reflectedRate_nonneg _ hw))
  exact (le_add_of_nonneg_right (add_nonneg g k)).trans_eq (w.weighted G W u φ h hp hs).2

theorem entropy_inequality (s : ℝ) (hn : ∀ z, 0 ≤ φ z) :
    (∫ z in w.box, ∑ k, w.entropyFlux s k z * dx k φ z) ≤ 0 :=
  w.renormalized_inequality h φ hp hs hn s monotone_id monotone_id

end Window
end Kasumi.Impact
#print axioms Kasumi.Impact.Incident.incidentRate_nonneg
#print axioms Kasumi.Impact.Incident.reflectedRate_nonneg
#print axioms Kasumi.Impact.Window.phase_mass
#print axioms Kasumi.Impact.Window.three_masses
#print axioms Kasumi.Impact.Window.phase_entropy
#print axioms Kasumi.Impact.Window.entropy_balance
#print axioms Kasumi.Impact.Window.renormalized_inequality
#print axioms Kasumi.Impact.Window.entropy_inequality
