import free_geometry
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Local recovery of labels near an entire time slice. The required
nonfolding conditions concern only that slice of the occupied body. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled Set Filter
open scoped Topology

def sweep (v : Vec → Vec) (q : ℝ × Vec) := (q.1, (coast v).pos q.1 q.2)

theorem sweep_c1 {v : Vec → Vec} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (sweep v) :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul (hv.comp contDiff_snd)))

/-- The first coordinate fixes time. On tangent vectors with zero time
component, the second coordinate differentiates just the spatial map. -/
theorem sweep_regular {v : Vec → Vec} {t : ℝ} {x : Vec}
    (hv : ContDiff ℝ 1 v) (hd : (fderiv ℝ ((coast v).pos t) x).det ≠ 0) :
    ∃ A : (ℝ × Vec) ≃L[ℝ] (ℝ × Vec),
      HasStrictFDerivAt (sweep v) (A : (ℝ × Vec) →L[ℝ] (ℝ × Vec)) (t,x) := by
  let D := fderiv ℝ (sweep v) (t,x)
  have hD : HasFDerivAt (sweep v) D (t,x) :=
    ((sweep_c1 hv).differentiable le_rfl (t,x)).hasFDerivAt
  have htime := ((hasFDerivAt_fst (𝕜 := ℝ) (p := sweep v (t,x))).comp (t,x) hD).unique
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x)))
  have hj := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hspace := (((hasFDerivAt_snd (𝕜 := ℝ) (p := sweep v (t,x))).comp (t,x) hD).comp
    (f := fun y => (t,y)) x hj).fderiv
  have hin : Function.Injective D.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨s,y⟩ hy
    change D (s,y) = 0 at hy
    have hs : (D (s,y)).1 = s := DFunLike.congr_fun htime (s,y)
    rw [hy] at hs
    change 0 = s at hs
    subst s
    have hsp : (fderiv ℝ ((coast v).pos t) x) y = (D (0,y)).2 :=
      DFunLike.congr_fun hspace y
    rw [hy] at hsp
    let B := (fderiv ℝ ((coast v).pos t) x).toLinearMap.equivOfDetNeZero hd
    have hy0 : y = 0 := B.injective (hsp.trans (map_zero B).symm)
    rw [hy0]
    rfl
  exact ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hin).toContinuousLinearEquiv,
    (sweep_c1 hv).hasStrictFDerivAt le_rfl⟩

theorem open_chart {v : Vec → Vec} {t : ℝ} {x : Vec}
    (hv : ContDiff ℝ 1 v) (hd : (fderiv ℝ ((coast v).pos t) x).det ≠ 0) :
    Filter.map (fun q : ℝ × Vec => (q.1,(coast v).pos q.1 q.2)) (𝓝 (t,x)) =
      𝓝 (t,(coast v).pos t x) := by
  obtain ⟨A,hA⟩ := sweep_regular hv hd
  exact hA.map_nhds_eq_of_equiv

/-- A common inverse on a neighbourhood of a compact regular slice,
extended smoothly to first order on the entire ambient space. The
identity for its composition with the forward map holds near the slice. -/
theorem compact_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {f : X → X}
    (hc : IsCompact K) (hf : ContDiff ℝ 1 f) (hi : InjOn f K)
    (hd : ∀ x ∈ K, ∃ A : X ≃L[ℝ] X, HasStrictFDerivAt f (A : X →L[ℝ] X) x) :
    ∃ H : X → X, ContDiff ℝ 1 H ∧ ∀ x ∈ K, ∀ᶠ z in 𝓝 x, H (f z) = z := by
  have loc : ∀ x ∈ K, ∃ u ∈ 𝓝 x, InjOn f u := by
    intro x hx
    obtain ⟨A,hA⟩ := hd x hx
    let e := hA.toPartialHomeomorph f
    have he : x ∈ e.source := hA.mem_toPartialHomeomorph_source
    exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩
  obtain ⟨u,hu,hKu,hinj⟩ :=
    hi.exists_isOpen_superset hc (fun _ _ => hf.continuous.continuousAt) loc
  let g := Function.invFunOn f u
  have hg : LeftInvOn g f u := hinj.leftInvOn_invFunOn
  let s := {z | ContDiffAt ℝ 1 g z}
  have ho : IsOpen s := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 1 g z from hz).eventually (by simp)
  have sub : f '' K ⊆ s := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hA⟩ := hd x hx
    let e := hA.toPartialHomeomorph f
    have he : x ∈ e.source := hA.mem_toPartialHomeomorph_source
    have hinv : ContDiffAt ℝ 1 e.symm (f x) := by
      apply e.contDiffAt_symm (f₀' := A) (e.map_source he)
      · rw [e.left_inv he]
        exact hA.hasFDerivAt
      · rw [e.left_inv he]
        exact hf.contDiffAt
    apply hinv.congr_of_eventuallyEq
    rw [← hA.map_nhds_eq_of_equiv]
    change ∀ᶠ z in 𝓝 x, g (f z) = e.symm (f z)
    filter_upwards [hu.mem_nhds (hKu hx),e.open_source.mem_nhds he] with z hz hz'
    exact (hg hz).trans (e.left_inv hz').symm
  obtain ⟨φ,hz,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ X)
    ho.isClosed_compl (hc.image hf.continuous).isClosed
    (Set.disjoint_right.mpr (fun _ hx h => h (sub hx)))
  have hp : ContDiff ℝ 1 φ := contDiff_infty.mp (contMDiff_iff_contDiff.mp φ.contMDiff) 1
  refine ⟨fun z => φ z • g z, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases h : z ∈ s
    · exact hp.contDiffAt.smul (show ContDiffAt ℝ 1 g z from h)
    · apply (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq
      filter_upwards [eventually_nhdsSet_iff_forall.mp hz z h] with y hy
      simp [hy]
  · intro x hx
    have he := eventually_nhdsSet_iff_forall.mp h1 (f x) (mem_image_of_mem f hx)
    filter_upwards [hu.mem_nhds (hKu hx), hf.continuous.continuousAt.eventually he] with z hu' hφ
    rw [hφ,one_smul,hg hu']

/-- Eulerian velocity on a space-time neighbourhood of the moving body. -/
theorem chart {b : Body} {v : Vec → Vec} {t : ℝ} (hv : ContDiff ℝ 1 v)
    (hi : InjOn ((coast v).pos t) b.region)
    (hd : ∀ x ∈ b.region, (fderiv ℝ ((coast v).pos t) x).det ≠ 0) :
    ∃ W : ℝ × Vec → Vec, ContDiff ℝ 1 W ∧
      ∀ x ∈ b.region, ∀ᶠ q : ℝ × Vec in 𝓝 (t,x),
        W (q.1,(coast v).pos q.1 q.2) = v q.2 := by
  let K := ({t} : Set ℝ) ×ˢ b.region
  have hc : IsCompact K := isCompact_singleton.prod b.compact
  have hsi : InjOn (sweep v) K := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩ ⟨r,y⟩ ⟨hr,hy⟩ h
    change s = t at hs
    change r = t at hr
    subst s r
    exact Prod.ext rfl (hi hx hy (congrArg Prod.snd h))
  obtain ⟨H,hH,he⟩ := compact_inverse hc (sweep_c1 hv) hsi (by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    change s = t at hs
    subst s
    exact sweep_regular hv (hd x hx))
  refine ⟨v ∘ Prod.snd ∘ H, hv.comp (contDiff_snd.comp hH), ?_⟩
  intro x hx
  filter_upwards [he (t,x) ⟨rfl,hx⟩] with q hq
  exact congrArg (v ∘ Prod.snd) hq

#print axioms Kasumi.FreeBoundary.Horizon.sweep_c1
#print axioms Kasumi.FreeBoundary.Horizon.sweep_regular
#print axioms Kasumi.FreeBoundary.Horizon.open_chart
#print axioms Kasumi.FreeBoundary.Horizon.compact_inverse
#print axioms Kasumi.FreeBoundary.Horizon.chart
end Kasumi.FreeBoundary.Horizon
