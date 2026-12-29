import ImpactTracerBorel

/-! Every bounded Borel label on the strip is transported. In
particular, an arbitrary measurable sublayer of any one material
has its own conservation law, even across shocks and releases. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def taggedMass (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (m : Matter)
    (g : ℝ → ℝ) : Current := fun k z => g (z 2) * materialMass d w b i m k z

def tagTest (g : ℝ → ℝ) (ψ : Scalar) : Scalar := fun z => g (z 2) * ψ z

def BoundedTag (g : ℝ → ℝ) := ∃ C, ∀ y ∈ Set.Icc (0:ℝ) 1, ‖g y‖ ≤ C

variable {g : ℝ → ℝ} {ψ : Scalar}
section
variable {S : Stack} {w : Window S} {m : Matter}

theorem tag_test_smooth (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (tagTest g ψ) :=
  (hg.comp (contDiff_apply ℝ ℝ (2 : Slot))).mul hp

theorem tag_test_faces (hs : MassTest w ψ m) (g : ℝ → ℝ) :
    MassTest w (tagTest g ψ) m := by
  obtain ⟨hp,ha,he,hl⟩ := hs
  exact ⟨fun t x y => congrArg (g y * ·) (hp t x y),
    fun z h => by rw [tagTest,ha z h,mul_zero],
    fun z h => by rw [tagTest,he z h,mul_zero],
    fun hm z h => by rw [tagTest,hl hm z h,mul_zero]⟩

theorem tag_work (C : Current) (h : ∀ z, C 2 z = 0) (hp : ContDiff ℝ 1 ψ)
    (hg : ContDiff ℝ 1 g) (z : X) :
    Wedge.work (tagTest g ψ) C z = g (z 2) * Wedge.work ψ C z := by
  have hd : DifferentiableAt ℝ (fun r : X => g (r 2)) z :=
    (hg.comp (contDiff_apply ℝ ℝ (2 : Slot))).differentiable le_rfl z
  rw [Wedge.work,Wedge.work,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = 2
  · simp only [hk,h,zero_mul,mul_zero]
  have he : dx k (fun r => g (r 2)) z = 0 := by
    have q := along hd k
    have e (t : ℝ) : ray k z t 2 = z 2 := by
      simp [ray,basis,Pi.single_apply,Ne.symm hk]
    simp only [e] at q
    exact q.unique (hasDerivAt_const _ _)
  unfold tagTest
  rw [Chart.product hd (hp.differentiable le_rfl z) k,he,mul_zero,add_zero,mul_left_comm]

theorem tag_integrable {F : Scalar} (hi : IntegrableOn F w.box volume)
    (hg : Measurable g) (hb : BoundedTag g) :
    IntegrableOn (fun z => g (z 2) * F z) w.box volume := by
  obtain ⟨C,hC⟩ := hb
  refine Integrable.bdd_mul' hi (c := C)
    (hg.comp (continuous_apply (2 : Slot)).measurable).aestronglyMeasurable ?_
  filter_upwards [Second.box_ae w] with z hz
  exact hC _ hz.2.2.1

end

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (m : Matter)

theorem tagged_work (ψ : Scalar) (g : ℝ → ℝ) :
    Wedge.work ψ (taggedMass d w b i m g) =
      fun z => g (z 2) * Wedge.work ψ (materialMass d w b i m) z := by
  funext z
  simp only [Wedge.work,taggedMass,Finset.mul_sum,mul_assoc]

variable (h : S.Oriented) (hp : ContDiff ℝ 1 ψ) (hs : MassTest w ψ m)

include h in
theorem tagged_components (hg : Measurable g) (hb : BoundedTag g) (k : Slot) :
    IntegrableOn (taggedMass d w b i m g k) w.box volume :=
  tag_integrable (mass_components d w b i h m k) hg hb

include h hp hs

theorem tagged_smooth (hg : ContDiff ℝ 1 g) :
    (∫ z in w.box, g (z 2) * Wedge.work ψ (materialMass d w b i m) z) = 0 := by
  have he := (material_weak d w b i h (tag_test_smooth hg hp) m (tag_test_faces hs g)).2
  change (∫ z in w.box, Wedge.work (tagTest g ψ) (materialMass d w b i m) z) = 0 at he
  simpa only [tag_work _ (material_parallel d w b i m) hp hg] using he

theorem tagged_measurable (hg : Measurable g)
    (hi : IntegrableOn (Wedge.work ψ (taggedMass d w b i m g)) w.box volume) :
    (∫ z in w.box, Wedge.work ψ (taggedMass d w b i m g) z) = 0 := by
  rw [tagged_work] at hi ⊢
  exact measurable_reweight (continuous_apply (2 : Slot)).measurable
    (material_weak d w b i h hp m hs).1 (fun _ => tagged_smooth d w b i m h hp hs) hg hi

theorem tagged_weak (hg : Measurable g) (hb : BoundedTag g) :
    IntegrableOn (Wedge.work ψ (taggedMass d w b i m g)) w.box volume ∧
      (∫ z in w.box, ∑ k, taggedMass d w b i m g k z * dx k ψ z) = 0 := by
  have hi : IntegrableOn (Wedge.work ψ (taggedMass d w b i m g)) w.box volume := by
    rw [tagged_work]
    exact tag_integrable (material_weak d w b i h hp m hs).1 hg hb
  exact ⟨hi,tagged_measurable d w b i m h hp hs hg hi⟩

theorem sublayer_mass {s : Set ℝ} (hm : MeasurableSet s) :
    (∫ z in w.box ∩ {z | z 2 ∈ s}, ∑ k, materialMass d w b i m k z * dx k ψ z) = 0 := by
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm
  have hb : BoundedTag g := by
    refine ⟨1,fun y _ => ?_⟩
    by_cases hy : y ∈ s <;> simp [g,hy]
  have he := (tagged_weak d w b i m h hp hs hg hb).2
  change (∫ z in w.box, Wedge.work ψ (taggedMass d w b i m g) z) = 0 at he
  have hk : Wedge.work ψ (taggedMass d w b i m g) =
      {z : X | z 2 ∈ s}.indicator (Wedge.work ψ (materialMass d w b i m)) := by
    rw [tagged_work]
    funext z
    by_cases hz : z 2 ∈ s <;> simp [g,hz]
  have hm' : MeasurableSet {z : X | z 2 ∈ s} := (continuous_apply (2 : Slot)).measurable hm
  rw [hk,integral_indicator hm',Measure.restrict_restrict hm',Set.inter_comm] at he
  exact he

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.tag_test_smooth
#print axioms Kasumi.Impact.Solution.tag_test_faces
#print axioms Kasumi.Impact.Solution.tag_work
#print axioms Kasumi.Impact.Solution.tag_integrable
#print axioms Kasumi.Impact.Solution.tagged_work
#print axioms Kasumi.Impact.Solution.tagged_components
#print axioms Kasumi.Impact.Solution.tagged_smooth
#print axioms Kasumi.Impact.Solution.tagged_measurable
#print axioms Kasumi.Impact.Solution.tagged_weak
#print axioms Kasumi.Impact.Solution.sublayer_mass
