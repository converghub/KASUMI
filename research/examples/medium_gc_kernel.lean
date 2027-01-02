import medium_physical
import medium_gc_homeo
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Independent smooth material modes with prescribed values and first derivatives
at any finite set of distinct interior labels. No shape assumption on the body
is needed beyond the availability of these labels. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled Set Filter
open scoped RealInnerProductSpace Topology ContDiff

variable {n : ℕ} {b : Body}

structure Patches (b : Body) (n : ℕ) where
  center : Fin n → Vec
  inside : ∀ k, center k ∈ interior b.region
  window : Fin n → Vec → ℝ
  smooth : ∀ k, ContDiff ℝ ∞ (window k)
  localized : ∀ k, tsupport (window k) ⊆ interior b.region
  separate : Pairwise (fun k l => Disjoint (tsupport (window k)) (tsupport (window l)))
  peak : ∀ k, window k (center k) = 1
  bound : ∀ k x, window k x ≤ 1

theorem patches_at (c : Fin n → Vec) (hc : Function.Injective c)
    (hi : ∀ k, c k ∈ interior b.region) :
    ∃ p : Patches b n, p.center = c := by
  obtain ⟨U,hu,hd⟩ := (finite_range c).t2_separation
  have h (k : Fin n) : interior b.region ∩ U (c k) ∈ 𝓝 (c k) :=
    inter_mem (isOpen_interior.mem_nhds (hi k)) ((hu _).2.mem_nhds (hu _).1)
  choose f hs _ hf hb he using fun k => exists_smooth_tsupport_subset (h k)
  refine ⟨⟨c,hi,f,hf,fun k => (hs k).trans inter_subset_left,?_,he,?_⟩,rfl⟩
  · intro k l hkl
    exact (hd (mem_range_self k) (mem_range_self l) (hc.ne hkl)).mono
      ((hs k).trans inter_subset_right) ((hs l).trans inter_subset_right)
  · exact fun k x => (hb k (mem_range_self x)).2

theorem patches_exist (b : Body) (hb : b.region.Nonempty) (n : ℕ) :
    Nonempty (Patches b n) := by
  obtain ⟨x,hx⟩ := (hb.mono b.full).of_closure
  haveI : Infinite (interior b.region) :=
    infinite_coe_iff.mpr (infinite_of_mem_nhds x (isOpen_interior.mem_nhds hx))
  let e := Infinite.natEmbedding (interior b.region)
  obtain ⟨p,_⟩ := patches_at (b := b) (fun k : Fin n => (e k.val).val)
    (fun _ _ h => Fin.ext (e.injective (Subtype.ext h))) (fun k => (e k.val).property)
  exact ⟨p⟩

variable (p : Patches b n) (d : Fin n → Vec) (A : Fin n → Axis → Vec →L[ℝ] ℝ)

theorem window_away {k l : Fin n} (h : k ≠ l) :
    p.center l ∉ tsupport (p.window k) := by
  apply Set.disjoint_left.mp (p.separate h).symm
  exact subset_tsupport _ (Function.mem_support.mpr ((p.peak l).trans_ne one_ne_zero))

def localizedMode (k : Fin n) (i : Axis) (x : Vec) : ℝ :=
  p.window k x * (A k i x - A k i (p.center k) + d k i)

theorem mode_smooth (k : Fin n) (i : Axis) :
    ContDiff ℝ ∞ (localizedMode p d A k i) :=
  (p.smooth k).mul (((A k i).contDiff.sub contDiff_const).add contDiff_const)

theorem mode_zero (k : Fin n) (i : Axis) {x : Vec} (hx : x ∉ tsupport (p.window k)) :
    localizedMode p d A k i x = 0 := by
  have hz : p.window k x = 0 := by
    by_contra hn
    exact hx (subset_tsupport _ hn)
  simp only [localizedMode,hz,zero_mul]

theorem mode_derivative (k : Fin n) (i : Axis) :
    fderiv ℝ (localizedMode p d A k i) (p.center k) = A k i := by
  have hm : IsLocalMax (p.window k) (p.center k) :=
    Eventually.of_forall fun x => (p.bound k x).trans (p.peak k).ge
  have ha := (((A k i).differentiableAt (x := p.center k)).sub
    (differentiableAt_const (A k i (p.center k)))).add (differentiableAt_const (d k i))
  unfold localizedMode
  rw [fderiv_mul ((p.smooth k).differentiable (by simp) _) ha,hm.fderiv_eq_zero,p.peak,
    fderiv_add_const,fderiv_sub_const,ContinuousLinearMap.fderiv]
  simp

abbrev Amplitudes (n : ℕ) := EuclideanSpace ℝ (Fin n)

def patchKernel : Kernel (Amplitudes n) where
  e i x := ∑ k, localizedMode p d A k i x • EuclideanSpace.single k (1:ℝ)
  smooth i := ContDiff.sum fun k _ =>
    ((mode_smooth p d A k i).of_le (by decide)).smul contDiff_const

theorem patch_anchored : Anchored (patchKernel p d A) b := by
  intro q x hx
  have he (i : Axis) : (patchKernel p d A).e i x = 0 := by
    simp only [patchKernel]
    apply Finset.sum_eq_zero
    intro k _
    rw [mode_zero p d A k i (fun h => hx (interior_subset (p.localized k h))),zero_smul]
  ext i
  simp only [place,Pi.add_apply,displ,he,inner_zero_left,add_zero]

theorem patch_near (l : Fin n) (i : Axis) :
    (patchKernel p d A).e i =ᶠ[𝓝 (p.center l)] fun x =>
      localizedMode p d A l i x • EuclideanSpace.single l (1:ℝ) := by
  have h : ∀ᶠ x in 𝓝 (p.center l), ∀ k : Fin n, k ≠ l → x ∉ tsupport (p.window k) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k = l
    · exact Eventually.of_forall fun _ hn => (hn hk).elim
    filter_upwards [(isClosed_tsupport (p.window k)).isOpen_compl.mem_nhds
      (window_away p hk)] with _ hx _
    exact hx
  filter_upwards [h] with x hx
  apply Finset.sum_eq_single_of_mem l (Finset.mem_univ _)
  intro k _ hk
  rw [mode_zero p d A k i (hx k hk),zero_smul]

theorem patch_value (q : Amplitudes n) (k : Fin n) (i : Axis) :
    displ (patchKernel p d A) q (p.center k) i = d k i * q k := by
  rw [displ,(patch_near p d A k i).eq_of_nhds,real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp only [localizedMode,p.peak,sub_self,zero_add,one_mul,map_one]

theorem patch_gradient (q : Amplitudes n) (k : Fin n) (i j : Axis) :
    grad (patchKernel p d A) q (p.center k) i j = A k i (Pi.single j 1) * q k := by
  rw [grad,basis,(patch_near p d A k i).fderiv_eq,
    fderiv_smul_const ((mode_smooth p d A k i).differentiable (by simp) _),
    mode_derivative,ContinuousLinearMap.smulRight_apply,real_inner_smul_left,
    EuclideanSpace.inner_single_left,map_one,one_mul]

theorem patch_visible (hd : ∀ k, d k ≠ 0) : Visible (patchKernel p d A) b := by
  intro q h
  apply PiLp.ext
  intro k
  change q k = 0
  by_contra hn
  apply hd k
  funext i
  have he := congrFun (h _ (interior_subset (p.inside k))) i
  rw [patch_value,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_right hn

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.patches_at
#print axioms Kasumi.FreeBoundary.Medium.Global.patches_exist
#print axioms Kasumi.FreeBoundary.Medium.Global.window_away
#print axioms Kasumi.FreeBoundary.Medium.Global.mode_smooth
#print axioms Kasumi.FreeBoundary.Medium.Global.mode_zero
#print axioms Kasumi.FreeBoundary.Medium.Global.mode_derivative
#print axioms Kasumi.FreeBoundary.Medium.Global.patch_anchored
#print axioms Kasumi.FreeBoundary.Medium.Global.patch_near
#print axioms Kasumi.FreeBoundary.Medium.Global.patch_value
#print axioms Kasumi.FreeBoundary.Medium.Global.patch_gradient
#print axioms Kasumi.FreeBoundary.Medium.Global.patch_visible
