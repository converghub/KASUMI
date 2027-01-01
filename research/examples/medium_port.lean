import sweep_heat
import reaction_riesz
import free_body
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A finite measure on a compact set of labels drives a family of
linear observations of velocity. It can describe a surface load or a
distribution of pair differences. The same observation determines work. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding reversible
open MeasureTheory Material.Sweep
open scoped RealInnerProductSpace

structure Port (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  μ : Measure Vec
  finite : IsFiniteMeasure μ
  K : Set Vec
  compact : IsCompact K
  inside : ∀ᵐ x ∂μ, x ∈ K
  probe : Vec → H
  smooth : ContDiff ℝ 1 probe
  wind : Vec → ℝ
  regular : ContDiff ℝ 1 wind

namespace Port

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : Port H) (v : H)

def load := ∫ x, Reaction.push (b.wind x - ⟪b.probe x,v⟫) • b.probe x ∂b.μ
def shock := ∫ x, Reaction.heat (b.wind x - ⟪b.probe x,v⟫) ∂b.μ
def rev := ∫ x, reversible (b.wind x - ⟪b.probe x,v⟫) ∂b.μ
def input := ∫ x, supply (b.wind x) ⟪b.probe x,v⟫ ∂b.μ
def drag := ∫ x, ⟪b.probe x,v⟫ • b.probe x ∂b.μ
def loss := ∫ x, ⟪b.probe x,v⟫^2 ∂b.μ

theorem shock_nonneg : 0 ≤ b.shock v := integral_nonneg fun _ => Reaction.heat_nonneg _
theorem rev_nonneg : 0 ≤ b.rev v := integral_nonneg fun _ => reversible_nonneg _
theorem loss_nonneg : 0 ≤ b.loss v := integral_nonneg fun _ => sq_nonneg _

theorem integrable {E : Type} [NormedAddCommGroup E] {f : Vec → E}
    (h : Continuous f) : Integrable f b.μ := by
  letI := b.finite
  have hi : IntegrableOn f b.K b.μ := h.continuousOn.integrableOn_compact b.compact
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem b.inside] at hi

variable [CompleteSpace H]

theorem test {f : Vec → H} (h : Continuous f) :
    ⟪∫ x, f x ∂b.μ,v⟫ = ∫ x, ⟪f x,v⟫ ∂b.μ := by
  have he : (∫ x, ⟪v,f x⟫ ∂b.μ) = ⟪v,∫ x, f x ∂b.μ⟫ :=
    (innerSL ℝ v).integral_comp_comm (b.integrable h)
  simpa only [real_inner_comm v] using he.symm

theorem drag_work : ⟪b.drag v,v⟫ = b.loss v := by
  have hc := b.smooth.continuous
  rw [drag,b.test v ((hc.inner continuous_const).smul hc)]
  simp only [real_inner_smul_left,loss,pow_two]

theorem load_work : ⟪b.load v,v⟫ + b.rev v + b.shock v = b.input v := by
  have hc := b.smooth.continuous
  have hw : Continuous (fun x => ⟪b.probe x,v⟫) := hc.inner continuous_const
  have hr := b.regular.continuous.sub hw
  have hp : Continuous (fun x => Reaction.push (b.wind x - ⟪b.probe x,v⟫)) :=
    Reaction.push_continuous.comp hr
  have h₁ : Continuous (fun x => Reaction.push (b.wind x-⟪b.probe x,v⟫)*⟪b.probe x,v⟫) :=
    hp.mul hw
  have h₂ : Continuous (fun x => reversible (b.wind x-⟪b.probe x,v⟫)) := by
    apply Continuous.comp (g := reversible) _ hr
    unfold reversible Reaction.mach
    fun_prop (disch := intros; positivity)
  have h₃ : Continuous (fun x => Reaction.heat (b.wind x-⟪b.probe x,v⟫)) := by
    apply Continuous.comp (g := Reaction.heat) _ hr
    unfold Reaction.heat Reaction.push Reaction.mach
    fun_prop (disch := intros; positivity)
  rw [load,b.test v (hp.smul hc)]
  simp only [real_inner_smul_left,rev,shock]
  rw [← integral_add (b.integrable h₁) (b.integrable h₂),
      ← integral_add (b.integrable (h₁.add h₂)) (b.integrable h₃)]
  simp only [power_split,input]

end Port
end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.Port.shock_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Port.rev_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Port.loss_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Port.integrable
#print axioms Kasumi.FreeBoundary.Medium.Port.test
#print axioms Kasumi.FreeBoundary.Medium.Port.drag_work
#print axioms Kasumi.FreeBoundary.Medium.Port.load_work
