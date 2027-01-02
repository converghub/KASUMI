import medium_ann_material_integral
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

open Metric Filter MeasureTheory
open scoped Topology

variable {a c b t L A : ℝ}

/-- On any compact interval of nonnegative material labels the derivative
is uniformly bounded for times in a closed neighborhood of t > 0. -/
theorem annular_integral_rate (hb : 0 < b) (ht : 0 < t) (ha : 0 ≤ a) (hac : a ≤ c)
    (ρ G : ℝ) :
    HasDerivAt (fun u => ∫ y in a..c, ρ/2*(radial b u (radius b u y))^2 + stored b u G y)
      (∫ y in a..c, deriv (fun u => ρ/2*(radial b u (radius b u y))^2 + stored b u G y) t) t := by
  let F := fun u y => ρ/2*(radial b u (radius b u y))^2 + stored b u G y
  let D := fun u y => ρ*accel b u (radius b u y)*radial b u (radius b u y) +
    stretch b u G (radius b u y)*(rate b u/(radius b u y)^2)
  let m := volume.restrict (Ioc a c)
  have hy (y) (h : y ∈ Icc a c) : 0 ≤ y := ha.trans h.1
  have he : ∀ᵐ y ∂m, y ∈ Icc a c :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
  have hi {f : ℝ → ℝ} (h : ContinuousOn f (Icc a c)) : Integrable f m :=
    integrableOn_Icc_iff_integrableOn_Ioc.mp (h.integrableOn_compact isCompact_Icc)
  have hf (u) (hu : 0 < u) : Integrable (F u) m := by
    refine hi ?_
    have hr : ContinuousOn (radius b u) (Icc a c) :=
      fun y h => (radius_label hb hu (hy y h)).continuousAt.continuousWithinAt
    have hn (y) (h : y ∈ Icc a c) := (radius_pos hb hu (hy y h)).ne'
    have hq (y) (h : y ∈ Icc a c) : 0 < b^2+2*y := by
      have := hy y h
      positivity
    have hs : ContinuousOn (strain b u) (Icc a c) :=
      (hr.pow 2).div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun y h => (hq y h).ne')
    have hsn (y) (h : y ∈ Icc a c) : strain b u y ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (hn y h)) (hq y h).ne'
    exact (continuousOn_const.mul ((continuousOn_const.div hr hn).pow 2)).add
      (continuousOn_const.mul ((hs.add (continuousOn_const.div hs hsn)).sub continuousOn_const))
  have hd : Integrable (D t) m := by
    obtain ⟨hk,hg⟩ := radial_continuity hb ht hy ρ G
    exact hi (hk.add hg)
  have ht' : ∀ᶠ u in 𝓝 t, 0 < u := Ioi_mem_nhds ht
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht'
  have hc : ContinuousOn (Function.uncurry D) (closedBall t r ×ˢ Icc a c) := by
    intro z hz
    have h0 : 0 < z.1 := hu hz.1
    have h1 := hy z.2 hz.2
    have h2 := radius_pos hb h0 h1
    have h3 : 0 < (radius b z.1 z.2)^2-offset b z.1 := by
      rw [stretch_domain b z.1 h1]
      positivity
    apply ContinuousAt.continuousWithinAt
    dsimp only [Function.uncurry,D,accel,radial,stretch]
    have hm : ContinuousAt (fun w : ℝ × ℝ => radius b w.1 w.2) z := by
      unfold radius face
      fun_prop
    have ho : ContinuousAt (fun w : ℝ × ℝ => offset b w.1) z := by
      unfold offset face
      fun_prop
    unfold slope rate
    fun_prop (disch := positivity)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hp (u) (hu : 0 < u) (y) (hy : 0 ≤ y) : HasDerivAt (F · y) (D u y) u :=
    (radial_kinetic hb hu hy ρ).add (elastic_power hb hu hy G)
  have bound : Integrable (fun _ => M) m := hi continuousOn_const
  have hmain : HasDerivAt (fun u => ∫ y, F u y ∂m) (∫ y, D t y ∂m) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hr
      (ht'.mono (fun u h => (hf u h).aestronglyMeasurable)) (hf t ht)
      hd.aestronglyMeasurable ?_ bound ?_).2
    · exact he.mono (fun y h u k => hM (u,y) ⟨ball_subset_closedBall k,h⟩)
    · exact he.mono (fun y h u k => hp u (hu (ball_subset_closedBall k)) y (hy y h))
  simp only [intervalIntegral.integral_of_le hac]
  exact hmain.congr_deriv (integral_congr_ae (he.mono (fun y h => (hp t ht y (hy y h)).deriv.symm)))

def radialEnergy (b t L A ρl ρs G : ℝ) :=
  (∫ y in (0:ℝ)..L, ρl/2*(radial b t (radius b t y))^2) +
  (∫ y in L..(L+A), ρs/2*(radial b t (radius b t y))^2 + stored b t G y)

theorem radial_total_rate (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (ρl ρs G : ℝ) :
    HasDerivAt (fun u => radialEnergy b u L A ρl ρs G)
      ((∫ y in (0:ℝ)..L, deriv (fun s => ρl/2*(radial b s (radius b s y))^2) t) +
       (∫ y in L..(L+A), deriv (fun s => ρs/2*(radial b s (radius b s y))^2 + stored b s G y) t)) t := by
  have hl := annular_integral_rate hb ht le_rfl hL.le ρl 0
  simp only [stored,zero_div,zero_mul,add_zero] at hl
  exact hl.add (annular_integral_rate hb ht hL.le (le_add_of_nonneg_right hA.le) ρs G)

/-- The two moving layers have a single mechanical energy derivative.
The tractions at the internal liquid–solid contact cancel. -/
theorem radial_total_budget (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (P ρl ρs α μ G η : ℝ) :
    let H := rate b t
    let q := face b t
    let rL := radius b t L
    let rO := radius b t (L+A)
    HasDerivAt (fun u => radialEnergy b u L A ρl ρs G)
      (H*solidT b t P L ρl ρs α μ G η rO + H*P*t^4 -
        α*H^2*(Real.log rL-Real.log q) - 2*μ*H^2*(1/q^2-1/rL^2) -
        2*η*H^2*(1/rL^2-1/rO^2)) t := by
  have he := radial_budget hb ht hL hA P ρl ρs α μ G η
  dsimp only [RadialBudget] at he ⊢
  refine (radial_total_rate hb ht hL hA ρl ρs G).congr_deriv ?_
  rw [← he]
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.annular_integral_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_total_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_total_budget
