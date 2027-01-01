import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local estimates around a single state. Outside the neighborhood the
constitutive functions may be singular or discontinuous. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Filter
open scoped NNReal Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {x : E}

def NearLip (f : E → F) (x : E) : Prop :=
  ∃ K : ℝ≥0, ∃ S ∈ 𝓝 x, LipschitzOnWith K f S

theorem smooth_lip [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
    (h : ContDiffAt ℝ 1 f x) : NearLip f x :=
  h.exists_lipschitzOnWith

namespace NearLip

theorem at_continuous {f : E → F} (hf : NearLip f x) : ContinuousAt f x := by
  obtain ⟨_,_,hS,h⟩ := hf
  exact h.continuousOn.continuousAt hS

theorem comp {f : F → G} {g : E → F} (hf : NearLip f (g x)) (hg : NearLip g x) :
    NearLip (fun y => f (g y)) x := by
  have hc := hg.at_continuous
  obtain ⟨K,S,hS,h⟩ := hf
  obtain ⟨L,T,hT,h'⟩ := hg
  exact ⟨K*L,T ∩ g ⁻¹' S,inter_mem hT (hc hS),
    h.comp (h'.mono inter_subset_left) (fun _ hy => hy.2)⟩

theorem pair {f : E → F} {g : E → G} (hf : NearLip f x) (hg : NearLip g x) :
    NearLip (fun y => (f y,g y)) x := by
  obtain ⟨K,S,hS,h⟩ := hf
  obtain ⟨L,T,hT,h'⟩ := hg
  exact ⟨max K L,S ∩ T,inter_mem hS hT,
    (h.mono inter_subset_left).prodMk (h'.mono inter_subset_right)⟩

theorem const (c : F) : NearLip (fun _ : E => c) x :=
  ⟨0,univ,univ_mem,(LipschitzWith.const c).lipschitzOnWith⟩

theorem add {f g : E → F} (hf : NearLip f x) (hg : NearLip g x) :
    NearLip (fun y => f y + g y) x := by
  obtain ⟨K,S,hS,h⟩ := hf
  obtain ⟨L,T,hT,h'⟩ := hg
  exact ⟨K+L,S ∩ T,inter_mem hS hT,(h.mono inter_subset_left).add (h'.mono inter_subset_right)⟩

theorem sub {f g : E → F} (hf : NearLip f x) (hg : NearLip g x) :
    NearLip (fun y => f y - g y) x := by
  obtain ⟨K,S,hS,h⟩ := hf
  obtain ⟨L,T,hT,h'⟩ := hg
  exact ⟨K+L,S ∩ T,inter_mem hS hT,(h.mono inter_subset_left).sub (h'.mono inter_subset_right)⟩

theorem mul {f g : E → ℝ} (hf : NearLip f x) (hg : NearLip g x) :
    NearLip (fun y => f y * g y) x :=
  (smooth_lip (f := fun p : ℝ × ℝ => p.1 * p.2) (contDiff_fst.contDiffAt.mul contDiff_snd.contDiffAt)).comp (hf.pair hg)

theorem smul [NormedSpace ℝ F] {f : E → ℝ} {g : E → F} (hf : NearLip f x) (hg : NearLip g x) :
    NearLip (fun y => f y • g y) x :=
  (smooth_lip (f := fun p : ℝ × F => p.1 • p.2) (contDiff_fst.contDiffAt.smul contDiff_snd.contDiffAt)).comp (hf.pair hg)

theorem posPart {f : E → ℝ} (hf : NearLip f x) :
    NearLip (fun y => max (f y) 0) x := by
  have h : NearLip (fun y : ℝ => max y 0) (f x) :=
    ⟨1,univ,univ_mem,(LipschitzWith.id.max_const 0).lipschitzOnWith⟩
  exact h.comp hf

theorem sum {ι : Type} (s : Finset ι) {f : ι → E → F}
    (h : ∀ i ∈ s, NearLip (f i) x) : NearLip (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end NearLip

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.smooth_lip
#print axioms Kasumi.FreeBoundary.Medium.NearLip.at_continuous
#print axioms Kasumi.FreeBoundary.Medium.NearLip.comp
#print axioms Kasumi.FreeBoundary.Medium.NearLip.pair
#print axioms Kasumi.FreeBoundary.Medium.NearLip.const
#print axioms Kasumi.FreeBoundary.Medium.NearLip.add
#print axioms Kasumi.FreeBoundary.Medium.NearLip.sub
#print axioms Kasumi.FreeBoundary.Medium.NearLip.mul
#print axioms Kasumi.FreeBoundary.Medium.NearLip.smul
#print axioms Kasumi.FreeBoundary.Medium.NearLip.posPart
#print axioms Kasumi.FreeBoundary.Medium.NearLip.sum
