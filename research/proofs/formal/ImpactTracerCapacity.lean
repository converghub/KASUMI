import ImpactTracerLabels

/-! The local heat capacity chosen by the liquid equation of state
is a transported material label. Its density is extended by zero
into the gas and plate and is not reset at either event. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def capacityTag (A : Fluid) (b : Bool) (s : ℝ) := effCv A b ![0,0,s,0]

def capacityMass (d : Setup) {S : Stack} (w : Window S) (b i : Bool) : Current :=
  fun k z => if S.material z = .liquid then mass (field d w b i z) k z * effCv S.liquid b z
    else 0

theorem capacity_range (A : Fluid) (b : Bool) (z : X) (hz : z 2 ∈ Set.Icc (0:ℝ) 1) :
    effCv A b z ∈ Set.Icc (A.g.cv / 3) (2 * A.g.cv / 3) := by
  obtain ⟨hl,hr⟩ := distance_bounds b z hz
  have hs : (sign b * y b z)^2 ≤ 1 := by nlinarith only [hl,hr]
  rw [mul_pow,sign_sq,one_mul] at hs
  have hp := A.g.capacity
  have hf : (3:ℝ)/2 ≤ factor b z := by unfold factor; linarith only [hr,hs]
  have hu : factor b z ≤ 3 := by unfold factor; linarith only [hl,sq_nonneg (y b z)]
  rw [effCv,Set.mem_Icc]
  refine ⟨div_le_div_of_nonneg_left hp.le (factor_pos b z hz) hu,?_⟩
  refine (div_le_div_of_nonneg_left hp.le (by norm_num : (0:ℝ) < 3/2) hf).trans_eq ?_
  ring

theorem capacity_measurable (A : Fluid) (b : Bool) : Measurable (capacityTag A b) := by
  have hc : Continuous (fun s : ℝ => (![0,0,s,0] : X)) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const (y := (0:ℝ))
    · exact continuous_const (y := (0:ℝ))
    · exact continuous_id
    exact continuous_const (y := (0:ℝ))
  exact measurable_const.div ((factor_smooth b).continuous.comp hc).measurable

theorem capacity_bounded (A : Fluid) (b : Bool) : BoundedTag (capacityTag A b) := by
  refine ⟨2 * A.g.cv / 3,fun s hs => ?_⟩
  rw [capacityTag,Real.norm_of_nonneg (effCv_pos A b ![0,0,s,0] hs).le]
  exact (capacity_range A b _ hs).2

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem capacity_tag :
    capacityMass d w b i = taggedMass d w b i .liquid (capacityTag S.liquid b) := by
  funext k z
  simp only [capacityMass,taggedMass,materialMass]
  split
  · rw [mul_comm]
    rfl
  exact (mul_zero _).symm

theorem capacity_local (z : X) (hz : z ∈ w.box) (hl : S.material z = .liquid) :
    let B := field d w b i z
    waterLaw d b z S.liquid B (relative d w b z) ∧
    (∀ k, capacityMass d w b i k z = mass B k z * effCv S.liquid b z) ∧
    divergence (fun k p => mass B k p * effCv S.liquid b p) z = 0 := by
  have h := (liquid d w b i z hz hl).2.2
  exact ⟨h,fun _ => if_pos hl,h.2.2.2.2.2.1⟩

variable {ψ : Scalar} (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)

include h in
theorem capacity_components (k : Slot) : IntegrableOn (capacityMass d w b i k) w.box volume := by
  rw [capacity_tag]
  exact tagged_components d w b i .liquid h (capacity_measurable _ _) (capacity_bounded _ _) k

include h hp

theorem capacity_weak (hs : MassTest w ψ .liquid) :
    IntegrableOn (Wedge.work ψ (capacityMass d w b i)) w.box volume ∧
      (∫ z in w.box, ∑ k, capacityMass d w b i k z * dx k ψ z) = 0 := by
  rw [capacity_tag]
  exact tagged_weak d w b i .liquid h hp hs (capacity_measurable _ _) (capacity_bounded _ _)

theorem capacity_mass (hs : w.Supported ψ) :
    IntegrableOn (Wedge.work ψ (capacityMass d w b i)) w.box volume ∧
      (∫ z in w.box, ∑ k, capacityMass d w b i k z * dx k ψ z) = 0 :=
  capacity_weak d w b i h hp (mass_test_supported w hs _)

omit hp in
theorem capacity_outer {φ : Bool → Scalar} (hφ : ContDiff ℝ 1 (φ b)) (hs : OuterZero w φ) :
    IntegrableOn (Wedge.work (φ b) (capacityMass d w b i)) w.box volume ∧
      (∫ z in w.box, ∑ k, capacityMass d w b i k z * dx k (φ b) z) = 0 :=
  capacity_weak d w b i h hφ (mass_test_outer w b hs _)

omit h hp in
theorem capacity_transform (G : ℝ → ℝ) :
    (fun k z => G (effCv S.liquid b z) * materialMass d w b i .liquid k z) =
      taggedMass d w b i .liquid (G ∘ capacityTag S.liquid b) := by
  funext k z
  rw [taggedMass,Function.comp_apply]
  rfl

theorem capacity_renormalized (hs : MassTest w ψ .liquid) {G : ℝ → ℝ} (hg : Measurable G)
    (hb : ∃ C, ∀ x ∈ Set.Icc (S.liquid.g.cv / 3) (2 * S.liquid.g.cv / 3), ‖G x‖ ≤ C) :
    let F : Current := fun k z => G (effCv S.liquid b z) * materialMass d w b i .liquid k z
    (∀ k, IntegrableOn (F k) w.box volume) ∧ IntegrableOn (Wedge.work ψ F) w.box volume ∧
      (∫ z in w.box, ∑ k, F k z * dx k ψ z) = 0 := by
  intro F
  have he : F = taggedMass d w b i .liquid (G ∘ capacityTag S.liquid b) :=
    capacity_transform d w b i G
  rw [he]
  have hm : Measurable (G ∘ capacityTag S.liquid b) := hg.comp (capacity_measurable S.liquid b)
  have ht : BoundedTag (G ∘ capacityTag S.liquid b) := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨C,fun s h' => hC (capacityTag S.liquid b s) ?_⟩
    exact capacity_range S.liquid b ![0,0,s,0] h'
  exact ⟨tagged_components d w b i .liquid h hm ht,
    tagged_weak d w b i .liquid h hp hs hm ht⟩

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.capacity_range
#print axioms Kasumi.Impact.Solution.capacity_measurable
#print axioms Kasumi.Impact.Solution.capacity_bounded
#print axioms Kasumi.Impact.Solution.capacity_tag
#print axioms Kasumi.Impact.Solution.capacity_local
#print axioms Kasumi.Impact.Solution.capacity_components
#print axioms Kasumi.Impact.Solution.capacity_weak
#print axioms Kasumi.Impact.Solution.capacity_mass
#print axioms Kasumi.Impact.Solution.capacity_outer
#print axioms Kasumi.Impact.Solution.capacity_transform
#print axioms Kasumi.Impact.Solution.capacity_renormalized
