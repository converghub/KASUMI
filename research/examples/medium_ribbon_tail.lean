import medium_ribbon_trace
import medium_duo_panel

/-! Exact reconstruction away from the two observed coordinates.
The transverse fluid motion remains visible in the physical field. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material Set
open scoped RealInnerProductSpace

variable {T t : ℝ}

theorem trace_affine {f : ℝ → ℝ} {c : ℝ} (ht : t ∈ Icc 0 T)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt f c s) : f t = f 0 + t * c := by
  let g := fun s => f s - s * c
  have hg (s) (hs : s ∈ Icc 0 T) : HasDerivAt g 0 s := by
    simpa only [one_mul,sub_self] using (hd s hs).sub ((hasDerivAt_id' s).mul_const c)
  have hc : ContinuousOn g (Icc 0 T) :=
    fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ g (interior (Icc 0 T)) :=
    fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hi := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he : g t = g 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hf
      (fun _ h => (hg _ (interior_subset h)).deriv.le) hi ht ht.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hf
      (fun _ h => (hg _ (interior_subset h)).deriv.ge) hi ht ht.1)
  simpa only [g,zero_mul,sub_zero,sub_eq_iff_eq_add] using he

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : Kernel H} (R : Ribbon L) {q v : H} {x : ℝ → State H}

theorem trace_free (hx : OrdinaryMotion (weighted (traced R)) q v T x)
    (ht : t ∈ Icc 0 T) (p : Vec) {i : Axis} (hi : i ≠ 1) :
    displ L (x t).1 p i = displ L q p i + t * displ L v p i ∧
    displ L (x t).2.1 p i = displ L v p i := by
  have hv (u) (hu : u ∈ Icc 0 T) : displ L (x u).2.1 p i = displ L v p i := by
    have hd (s) (hs : s ∈ Icc 0 T) :
        HasDerivAt (fun r => displ L (x r).2.1 p i) 0 s := by
      obtain ⟨a,hv,ha⟩ := (hx.2 s hs).2.2.1
      have hz : displ L a p i = 0 := by
        rw [trace_accel R (x s).1 (x s).2.1 a (x s).2.2 ha,R.unit,duo_value,if_neg hi]
      exact ((innerSL ℝ (L.e i p)).hasFDerivAt.comp_hasDerivAt s hv).congr_deriv hz
    simpa only [hx.1,start,mul_zero,add_zero] using trace_affine hu hd
  refine ⟨?_,hv t ht⟩
  have hd (s) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun r => displ L (x r).1 p i) (displ L v p i) s :=
    ((innerSL ℝ (L.e i p)).hasFDerivAt.comp_hasDerivAt s (hx.2 s hs).2.1).congr_deriv (hv s hs)
  simpa only [hx.1,start] using trace_affine ht hd

theorem transverse_free (hx : OrdinaryMotion (weighted (traced R)) q v T x)
    (ht : t ∈ Icc 0 T) (p : Vec) :
    displ L (x t).1 p 2 = displ L q p 2 + t * displ L v p 2 ∧
    displ L (x t).2.1 p 2 = displ L v p 2 :=
  trace_free R hx ht p (by decide)

/-- Keep the components of a reference state outside the observed subspace. -/
def withTail (u : H) (a : Duo) : H := u + R.embed (a - R.pick u)

omit [CompleteSpace H] in
theorem withTail_value (u : H) (a : Duo) (p : Vec) (i : Axis) :
    displ L (withTail R u a) p i =
      if i = 1 then displ duoKernel a p i else displ L u p i := by
  have hd : displ L (withTail R u a) p i =
      displ L u p i + displ L (R.embed (a - R.pick u)) p i := inner_add_right ..
  rw [hd,R.unit]
  by_cases h : i = 1
  · subst i
    rw [R.vertical,if_pos rfl]
    simp only [displ,inner_sub_right]
    abel
  · simp only [duo_value,if_neg h,add_zero]

omit [CompleteSpace H] in
theorem withTail_eq (u w : H) (h : ∀ p i, i ≠ (1 : Axis) → displ L w p i = displ L u p i) :
    w = withTail R u (R.pick w) := by
  apply sub_eq_zero.mp
  apply R.visible
  intro p _
  funext i
  have hd : displ L (w - withTail R u (R.pick w)) p i =
      displ L w p i - displ L (withTail R u (R.pick w)) p i := inner_sub_right ..
  rw [hd,withTail_value]
  by_cases hi : i = 1
  · subst i
    rw [if_pos rfl,R.vertical,sub_self]
    rfl
  · rw [if_neg hi,h p i hi,sub_self]
    rfl

def reconstruct (q v : H) (t : ℝ) (a : State Duo) : State H :=
  (withTail R (q + t • v) a.1,withTail R v a.2.1,a.2.2)

theorem reconstruct_trace (hx : OrdinaryMotion (weighted (traced R)) q v T x)
    (ht : t ∈ Icc 0 T) : x t = reconstruct R q v t (traceState R (x t)) := by
  refine Prod.ext (withTail_eq R _ _ ?_)
    (Prod.ext (withTail_eq R _ _ (fun p _ hi => (trace_free R hx ht p hi).2)) rfl)
  intro p i hi
  rw [(trace_free R hx ht p hi).1]
  simp only [displ,inner_add_right,real_inner_smul_right]

omit [CompleteSpace H] in
theorem withTail_gradient (u : H) (a : Duo) (p : Vec) (i j : Axis) :
    grad L (withTail R u a) p i j = grad L u p i j +
      if i = 1 ∧ j = 0 then 2 * p 0 * (a 1 - R.pick u 1) else 0 := by
  have hd : grad L (withTail R u a) p i j =
      grad L u p i j + grad L (R.embed (a - R.pick u)) p i j := inner_add_right ..
  rw [hd,← grad_displ L (R.embed _),funext (R.unit _),grad_displ,duo_simple _ p i j]
  rfl

omit [CompleteSpace H] in
theorem trace_errors (u : H) {a b : Duo} {r s : ℝ}
    (hr : |a 0 - b 0| ≤ r) (hs : |a 1 - b 1| ≤ s)
    {p : Vec} (hp : p ∈ lake.region) (i j : Axis) :
    |displ L (withTail R u a) p i - displ L (withTail R u b) p i| ≤ r + 2*s ∧
    |grad L (withTail R u a) p i j - grad L (withTail R u b) p i j| ≤ 2*s := by
  change p ∈ Metric.closedBall (0 : Vec) 1 at hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hp
  obtain ⟨h,k⟩ := all_heights hr hs (z:=p 0) (by simpa [Real.norm_eq_abs] using hp 0)
  constructor
  · by_cases hi : i = 1
    · simpa only [withTail_value,hi,if_true,duo_value] using h
    · simp only [withTail_value,if_neg hi,sub_self,abs_zero]
      exact (abs_nonneg _).trans h
  · rw [withTail_gradient,withTail_gradient,add_sub_add_left_eq_sub]
    by_cases hc : i = 1 ∧ j = 0
    · rw [if_pos hc,if_pos hc,mul_sub,mul_sub,sub_sub_sub_cancel_right]
      exact k
    · simp only [if_neg hc,sub_self,abs_zero]
      exact (abs_nonneg _).trans k

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.trace_affine
#print axioms Kasumi.FreeBoundary.Medium.trace_free
#print axioms Kasumi.FreeBoundary.Medium.transverse_free
#print axioms Kasumi.FreeBoundary.Medium.withTail_value
#print axioms Kasumi.FreeBoundary.Medium.withTail_eq
#print axioms Kasumi.FreeBoundary.Medium.reconstruct_trace
#print axioms Kasumi.FreeBoundary.Medium.withTail_gradient
#print axioms Kasumi.FreeBoundary.Medium.trace_errors
