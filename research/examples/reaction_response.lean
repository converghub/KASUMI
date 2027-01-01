import reaction_acceleration
import reaction_riesz
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The instantaneous acceleration problem at a fixed configuration.
The mass measure is transported by the actual placement. Smooth scalar
tests separate components in the whole spatial L² space, so there is no
unobservable orthogonal complement in the acceleration theorem. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open MeasureTheory Coupled Reaction
open scoped RealInnerProductSpace

abbrev Field := EuclideanSpace ℝ Axis
abbrev Probe := {f : Vec → Vec // ContDiff ℝ 1 f}

def eu : Vec ≃L[ℝ] Field := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm

theorem eu_pair (u v : Vec) : ⟪eu u, eu v⟫ = pair u v := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    change ⟪u i, v i⟫ = u i * v i
    exact mul_comm (v i) (u i)

variable {m : Motion} {b : Body} {c t : ℝ}

def current (m : Motion) (b : Body) (t : ℝ) := b.mass.map (m.pos t)

instance current_finite : IsFiniteMeasure (m.current b t) := by unfold current; infer_instance

abbrev Acc (m : Motion) (b : Body) (t : ℝ) := Lp Field 2 (m.current b t)

theorem vector_mem (hp : Continuous (m.pos t)) (b : Body) {f : Vec → Vec}
    (hf : Continuous f) : MemLp (fun y => eu (f y)) 2 (m.current b t) := by
  have hu := eu.continuous.comp hf
  obtain ⟨C,hC⟩ := (b.compact.image hp).exists_bound_of_continuousOn hu.continuousOn
  apply MemLp.of_bound hu.aestronglyMeasurable C
  have hm := (b.compact.image hp).measurableSet
  have he : ∀ᵐ y ∂m.current b t, y ∈ m.pos t '' b.region :=
    (ae_map_iff hp.aemeasurable hm).mpr (b.mass_inside.mono fun x hx =>
      Set.mem_image_of_mem _ hx)
  exact he.mono hC

def probe (hp : Continuous (m.pos t)) (b : Body) (f : Probe) : m.Acc b t :=
  (vector_mem hp b f.property.continuous).toLp _

theorem probe_inner (hp : Continuous (m.pos t)) (a : m.Acc b t) (f : Probe) :
    ⟪a, probe hp b f⟫ = ∫ y, ⟪a y, eu (f.val y)⟫ ∂m.current b t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(vector_mem hp b f.property.continuous).coeFn_toLp] with y hy
  exact congrArg (fun v => ⟪a y, v⟫) hy

theorem field_unique (hp : Continuous (m.pos t)) {a d : m.Acc b t}
    (he : ∀ f, ⟪a, probe hp b f⟫ = ⟪d, probe hp b f⟫) : a = d := by
  have hi (u : m.Acc b t) : Integrable (fun x => u x) (m.current b t) :=
    (Lp.memLp u).integrable (by norm_num)
  have hu (v : Vec) :
      ∀ᵐ x ∂m.current b t, ⟪a x, eu v⟫ = ⟪d x, eu v⟫ := by
    apply ae_eq_of_integral_contDiff_smul_eq ((hi a).inner_const (eu v)).locallyIntegrable
      ((hi d).inner_const (eu v)).locallyIntegrable
    intro g hg _
    let f : Probe := ⟨fun x => g x • v,(hg.of_le (by simp)).smul contDiff_const⟩
    have hj := he f
    rw [probe_inner,probe_inner] at hj
    simpa only [f,map_smul,real_inner_smul_right,smul_eq_mul] using hj
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i : Axis => hu (Pi.single i 1))] with x hx
  apply eu.symm.injective
  funext i
  have hj := hx i
  rw [← eu.apply_symm_apply (a x),← eu.apply_symm_apply (d x),eu_pair,eu_pair] at hj
  simpa [pair,Pi.single_apply] using hj

def forcing (m : Motion) (b : Body) (c t : ℝ) (f : Probe) :=
  -(∫ x, m.tension f.val t x ∂b.shear) + ∫ x, m.traction b c f.val t x ∂b.vol

def stressFinite (m : Motion) (b : Body) (c t : ℝ) : Prop :=
  ∀ f : Probe, Integrable (m.tension f.val t) b.shear ∧
    Integrable (m.traction b c f.val t) b.vol

def responds (hp : Continuous (m.pos t)) (b : Body) (c : ℝ) (a : m.Acc b t) :=
  m.stressFinite b c t ∧ ∀ f, ⟪a, probe hp b f⟫ = m.forcing b c t f

theorem instantaneous (hp : Continuous (m.pos t)) {C : ℝ} (hc : 0 ≤ C) :
    m.stressFinite b c t ∧ Tested (probe hp b) (m.forcing b c t) C ↔
      ∃! a : m.Acc b t, ‖a‖ ≤ C ∧ responds hp b c a := by
  constructor
  · rintro ⟨hi,ht⟩
    obtain ⟨a,⟨_,hn,he⟩,_⟩ := (representation _ _ hc).mp ht
    exact ⟨a,⟨hn,hi,he⟩,fun _ hd =>
      field_unique hp (fun f => (hd.2.2 f).trans (he f).symm)⟩
  · rintro ⟨a,⟨hn,hi,he⟩,_⟩
    exact ⟨hi,tested_of_moments hn he⟩

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.eu_pair
#print axioms Kasumi.FreeBoundary.Motion.vector_mem
#print axioms Kasumi.FreeBoundary.Motion.probe_inner
#print axioms Kasumi.FreeBoundary.Motion.field_unique
#print axioms Kasumi.FreeBoundary.Motion.instantaneous
