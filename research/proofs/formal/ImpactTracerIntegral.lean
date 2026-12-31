import ImpactTracerMasks

/-! Finite-volume mass identities for each stream and material. Gas
and plate are integrated on their moving subdomains, independently
of the liquid wave pattern. The complement includes the entire liquid
fan when it occurs. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (ψ : Scalar)

def streamTrace :=
  (lastRow d w b i).sectionAt .density ψ w.finish -
    (sheet d b i (waiting w)).sectionAt .density ψ w.start +
    rowSum d w b i (fun a e R => R.outward a e .density ψ)

def materialTrace : Matter → ℝ
  | .gas => gasTrace w ψ
  | .liquid => streamTrace d w b i ψ - gasTrace w ψ - solidTrace d w b i ψ
  | .solid => solidTrace d w b i ψ

theorem liquid_work :
    Wedge.work ψ (materialMass d w b i .liquid) = fun z =>
      Wedge.work ψ (streamFlux d w b i .density) z -
      Wedge.work ψ (materialMass d w b i .gas) z -
      Wedge.work ψ (materialMass d w b i .solid) z := by
  funext z
  have he : Wedge.work ψ (streamFlux d w b i .density) z =
      Wedge.work ψ (mass (field d w b i z)) z := rfl
  cases e : S.material z <;> simp [material_work,e,he]

variable {ψ} (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)

include h hp

theorem gas_integral :
    IntegrableOn (Wedge.work ψ (materialMass d w b i .gas)) w.box volume ∧
    (∫ z in w.box, Wedge.work ψ (materialMass d w b i .gas) z) = gasTrace w ψ := by
  have ht := S.time_pos.trans w.late
  have p := ribbon_mass b i w.early (initial_valid d w) hp
  have q := ribbon_mass b i ht (Film.gas_valid d w le_rfl le_rfl) hp
  dsimp only [sheet] at p q
  rw [w.gas_ends.1,w.gas_ends.2.1] at q
  have hr : Ordered w.start 0 (still 0) (still w.right) := by
    intro _ _
    rw [still_pos,still_pos]
    exact S.deep.le.trans w.right_gt.le
  have k := mass_append (mass_left p hr) (mass_left q (gas_inside w h)) w.early.le ht.le
  have he : Wedge.work ψ (materialMass d w b i .gas) =ᵐ[volume.restrict w.box] gasMask w ψ := by
    filter_upwards [Second.box_ae w] with z hz
    exact gas_projection d w b i ψ z hz
  exact ⟨Integrable.congr k.integrable he.symm,(integral_congr_ae he).trans k.integral⟩

theorem solid_integral :
    IntegrableOn (Wedge.work ψ (materialMass d w b i .solid)) w.box volume ∧
    (∫ z in w.box, Wedge.work ψ (materialMass d w b i .solid) z) = solidTrace d w b i ψ := by
  have ht := w.early.trans S.time_pos
  have p := ribbon_mass b i ht (support_valid d w _ _) hp
  have q := ribbon_mass b i w.late (moving_valid d w h) hp
  have hl : Ordered w.start S.arrive (still w.left) (still S.depth) := by
    intro _ _
    rw [still_pos,still_pos]
    exact w.left_neg.le.trans S.deep.le
  have hr : Ordered S.arrive w.finish (still w.left) (aligned S) := by
    intro t h'
    rw [still_pos,aligned,path_pos]
    exact (w.left_neg.le.trans S.deep.le).trans
      (le_add_of_nonneg_right (mul_nonneg S.speed_pos.le (sub_nonneg.mpr h'.1)))
  have k := mass_append (mass_right hl p) (mass_right hr q) ht.le w.late.le
  have he : Wedge.work ψ (materialMass d w b i .solid) =ᵐ[volume.restrict w.box]
      solidMask d w b i ψ := by
    filter_upwards [Second.box_ae w] with z hz
    exact solid_projection d w b i ψ z hz
  exact ⟨Integrable.congr k.integrable he.symm,(integral_congr_ae he).trans k.integral⟩

theorem stream_integral_mass :
    IntegrableOn (Wedge.work ψ (streamFlux d w b i .density)) w.box volume ∧
    (∫ z in w.box, Wedge.work ψ (streamFlux d w b i .density) z) = streamTrace d w b i ψ := by
  obtain ⟨hi,he⟩ := stream_work d w b i .density h hp
  refine ⟨hi,he.trans ?_⟩
  have hk := strip_closure d w b i .density hp h
  have hz := (stream_body d w b i .density h hp).2
  simp only [streamTrace,streamBulk,streamSource,mul_zero,integral_zero,rowSum,
    stripEquation,show Channel.density.weight = 0 from rfl,zero_mul,add_zero,
    fun a e => split_outward a e .density ψ b] at hz hk ⊢
  linear_combination hk + hz

theorem material_integral (m : Matter) :
    IntegrableOn (Wedge.work ψ (materialMass d w b i m)) w.box volume ∧
    (∫ z in w.box, Wedge.work ψ (materialMass d w b i m) z) = materialTrace d w b i ψ m := by
  cases m with
  | gas => exact gas_integral d w b i h hp
  | solid => exact solid_integral d w b i h hp
  | liquid =>
    obtain ⟨it,et⟩ := stream_integral_mass d w b i h hp
    obtain ⟨ig,eg⟩ := gas_integral d w b i h hp
    obtain ⟨is,es⟩ := solid_integral d w b i h hp
    rw [liquid_work]
    refine ⟨(it.sub ig).sub is,?_⟩
    refine (integral_sub (it.sub ig) is).trans ?_
    rw [integral_sub' it ig,et,eg,es]
    rfl

omit hp in
theorem mass_components (m : Matter) (k : Slot) :
    IntegrableOn (materialMass d w b i m k) w.box volume := by
  rw [←mass_test_slot (materialMass d w b i m) k]
  exact (material_integral d w b i h (contDiff_apply ℝ ℝ k) m).1

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.liquid_work
#print axioms Kasumi.Impact.Solution.gas_integral
#print axioms Kasumi.Impact.Solution.solid_integral
#print axioms Kasumi.Impact.Solution.stream_integral_mass
#print axioms Kasumi.Impact.Solution.material_integral
#print axioms Kasumi.Impact.Solution.mass_components
