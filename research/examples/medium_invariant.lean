import medium_collapse

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A closed linear subsystem inherits a global trajectory from the full
problem. No global growth bound on the reduced vector field is needed. -/
theorem invariant_path (J : E →L[ℝ] F) (P : F →L[ℝ] E) (hi : ∀ a, P (J a) = a)
    {f : F → F} {g : E → E} {u : E} {x : ℝ → F}
    (hf : ∀ a, NearLip f a) (he : ∀ a, f (J a) = J (g a))
    (hx : ∀ t : ℝ, 0 ≤ t → Path f univ (J u) t x) :
    (∀ a, NearLip g a) ∧ ∀ t : ℝ, 0 ≤ t → Path g univ u t (fun s => P (x s)) ∧
      J (P (x t)) = x t := by
  have hg (a) : NearLip g a := by
    have eq : g = fun z => P (f (J z)) := funext fun z => by rw [he,hi]
    rw [eq]
    exact (smooth_lip P.contDiff.contDiffAt).comp
      ((hf (J a)).comp (smooth_lip J.contDiff.contDiffAt))
  have agree {y : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hy : Path g univ u T y) :
      EqOn (fun s => J (y s)) x (Icc 0 T) := by
    refine path_unique (fun z _ => hf z) ?_ (hx T hT)
    refine ⟨by exact congrArg J hy.1,fun s hs => ⟨mem_univ _,?_⟩⟩
    rw [he]
    exact J.hasFDerivAt.comp_hasDerivAt s (hy.2 s hs).2
  have complete (T : ℝ) (hT : 0 ≤ T) : ∃ y, Path g univ u T y := by
    refine continue_path hT isOpen_univ (fun z _ => hg z) (mem_univ u) ?_
    intro b hb y h0 hd
    have ht := ((hx b hb.1.le).2 b (right_mem_Icc.mpr hb.1.le)).2.continuousAt
    refine ⟨P (x b),mem_univ _,((P.continuous.continuousAt.comp ht).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT hb.1] with s hs
    have h : Path g univ u s y := ⟨h0,fun _ ht => hd _ ⟨ht.1,ht.2.trans_lt hs.2⟩⟩
    change P (x s) = y s
    rw [← agree hs.1 h (right_mem_Icc.mpr hs.1),hi]
  have fixed (t : ℝ) (ht : 0 ≤ t) : J (P (x t)) = x t := by
    obtain ⟨y,hy⟩ := complete t ht
    have h : J (y t) = x t := agree ht hy (right_mem_Icc.mpr ht)
    rw [← h,hi]
  refine ⟨hg,fun t ht => ⟨⟨by change P (x 0) = u; rw [(hx t ht).1,hi],fun s hs => ⟨mem_univ _,?_⟩⟩,
    fixed t ht⟩⟩
  have hd := P.hasFDerivAt.comp_hasDerivAt s ((hx t ht).2 s hs).2
  refine hd.congr_deriv ?_
  rw [← fixed s hs.1,he,hi]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.invariant_path
