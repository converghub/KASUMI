import traction_layer
import traction_tangent

/-! Freeze the current position in the rank-one matrix during the time
mean value argument. Only the stress is differentiated, so a C¹ test
and a C¹ level function suffice. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m : Motion} {b : Body} {H : Vec → ℝ} {v : Vec → Vec} {c T : ℝ} {p : Vec}

def firstStress (u : Vec → Vec) (x : Vec) : Mat :=
  fun i j => 2 * deviator (fun a b => spatial u x a b + spatial u x b a) i j

def fluxSlope (m : Motion) (H : Vec → ℝ) (v : Vec → Vec) (z : (ℝ × Vec) × Vec) : ℝ :=
  contract (fun i j =>
    timeSlope (fun a => shearStress (m.F a.1 a.2) i j) z.1) (outer H v z.2)

theorem flux_cont (h : Launch m b c T) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v) :
    Continuous (fluxSlope m H v) := by
  have ho (i j : Axis) : Continuous (fun y => outer H v y i j) :=
    ((continuous_apply i).comp hv.continuous).mul
      ((hH.continuous_fderiv le_rfl).clm_apply (continuous_const (y := (Pi.single j 1 : Vec))))
  exact continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ =>
    ((slope_cont (tensor_smooth m h.smooth i j)).comp continuous_fst).mul
      ((ho i j).comp continuous_snd)

theorem flux_rate (h : Launch m b c T) (H : Vec → ℝ) (v : Vec → Vec)
    (s : ℝ) (x y : Vec) :
    HasDerivAt (fun t => work (m.F t x) (outer H v y))
      (fluxSlope m H v ((s,x),y)) s :=
  HasDerivAt.sum (u := Finset.univ) fun i _ => HasDerivAt.sum (u := Finset.univ) fun j _ =>
    (slope_at (tensor_smooth m h.smooth i j) s x).mul_const (outer H v y i j)

theorem flux_start (h : Launch m b c T) (H : Vec → ℝ) (v : Vec → Vec) (p : Vec) :
    fluxSlope m H v ((0,p),p) = contract (firstStress (m.vel 0) p) (outer H v p) := by
  have he : (fun i j : Axis => timeSlope (fun a => shearStress (m.F a.1 a.2) i j) (0,p)) =
      firstStress (m.vel 0) p := by
    funext i j
    exact (slope_at (tensor_smooth m h.smooth i j) 0 p).unique
      (tensor_rate m h.smooth h.start (h.velocity 0) p i j)
  exact congrArg (fun A : Mat => contract A (outer H v p)) he

theorem flux_positive (h : Launch m b c T) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v)
    (hp : 0 < contract (firstStress (m.vel 0) p) (outer H v p)) :
    ∃ k : ℝ, 0 < k ∧ ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Ioo (0 : ℝ) R,
      ∀ x ∈ ball p R, ∀ y ∈ ball p R, k*t ≤ work (m.F t x) (outer H v y) := by
  rw [← flux_start h] at hp
  obtain ⟨k,hk,hk'⟩ := exists_between hp
  obtain ⟨R,hR,hg⟩ := Metric.eventually_nhds_iff.mp (continuousAt_const.eventually_lt
    (flux_cont h hH hv).continuousAt hk')
  refine ⟨k,hk,R,hR,?_⟩
  intro t ht x hx y hy
  let f := fun s => work (m.F s x) (outer H v y)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s =>
    (flux_rate h H v s x y).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f
    (fun u => fluxSlope m H v ((u,x),y)) ht.1 hc.continuousOn
    (fun u _ => flux_rate h H v u x y)
  have hb : k < fluxSlope m H v ((s,x),y) := hg (y := ((s,x),y)) (by
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs.1]
    exact max_lt (max_lt (hs.2.trans ht.2) hx) hy)
  have hf : f 0 = 0 := by
    unfold f
    rw [initial_gradient h.start]
    simpa only [one_smul] using work_scale 1 (outer H v y)
  rw [he,hf,sub_zero,sub_zero,lt_div_iff₀ ht.1] at hb
  exact hb.le

theorem local_tangent (H : Vec → ℝ) (v : Vec → Vec)
    (ht : ∀ y, trace (outer H v y) = 0) (φ : Vec → ℝ) (y : Vec) :
    trace (outer H (fun z => φ z • v z) y) = 0 := by
  simp only [trace_outer,map_smul,← trace_outer H v y,ht,smul_zero]

theorem local_work (H : Vec → ℝ) (v : Vec → Vec) (φ : Vec → ℝ) (F : Mat) (y : Vec) :
    work F (outer H (fun z => φ z • v z) y) = φ y * work F (outer H v y) := by
  simp only [work,outer,contract,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.flux_cont
#print axioms Kasumi.FreeBoundary.Traction.flux_rate
#print axioms Kasumi.FreeBoundary.Traction.flux_start
#print axioms Kasumi.FreeBoundary.Traction.flux_positive
#print axioms Kasumi.FreeBoundary.Traction.local_tangent
#print axioms Kasumi.FreeBoundary.Traction.local_work
