import ImpactTwinPeaks

/-! On the common interior the derivative of the log density ratio
has a positive denominator and an affine numerator with strictly
negative slope. Clipping the two profiles preserves continuity. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

def lineLog (S : Stack) (s : ℝ) := log (lineDensity S s)
def logGap (S T : Stack) (s : ℝ) := log (massDensity T s) - log (massDensity S s)
def numerator (S T : Stack) (s : ℝ) :=
  Fan.slope S.gas.post * lineSound T s - Fan.slope T.gas.post * lineSound S s

variable {o : Shot} {a b : Fluid} {S T : Stack} {s : ℝ}

theorem line_deriv (hc : 0 < lineSound S s) :
    HasDerivAt (lineLog S) (-Fan.slope S.gas.post / lineSound S s) s := by
  have hp := Fan.rho_pos S.gas.post S.gas.v hc
  apply ((Fan.rho_deriv _ _ hc).log hp.ne').congr_deriv
  unfold lineSound at *
  field_simp
  ring

theorem line_falling (h : S.gas.delta S.liquid.load < 0) :
    StrictAntiOn (lineLog S) (Iic (lastRay S)) := by
  intro x _ y hy hxy
  rw [←neg_lt_neg_iff]
  have h' {v : ℝ} (hv : v ∈ Icc x y) := ray_sound h (hv.2.trans hy)
  exact inc (f := fun t => -lineLog S t) hxy (fun _ hv => (line_deriv (h' hv)).neg)
    (fun _ hv => neg_pos.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (Fan.slope_pos _))
      (h' (Ioo_subset_Icc_self hv))))

theorem clipped_le (S : Stack) (s : ℝ) : clipRay S s ≤ lastRay S :=
  max_le (ray_order S) (min_le_right _ _)

theorem mass_positive (h : S.gas.delta S.liquid.load < 0) (s : ℝ) :
    0 < massDensity S s :=
  Fan.rho_pos _ _ (ray_sound h (clipped_le S s))

theorem log_continuous (h : S.gas.delta S.liquid.load < 0) :
    Continuous (fun s => log (massDensity S s)) := by
  have hc : Continuous (clipRay S) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact continuous_iff_continuousAt.mpr fun s =>
    (line_deriv (ray_sound h (clipped_le S s))).continuousAt.comp hc.continuousAt

theorem numerator_deriv (S T : Stack) (s : ℝ) :
    HasDerivAt (numerator S T) (Fan.slope T.gas.post - Fan.slope S.gas.post) s := by
  apply (((Fan.C_deriv T.gas.post T.gas.v s).const_mul (Fan.slope S.gas.post)).sub
    ((Fan.C_deriv S.gas.post S.gas.v s).const_mul (Fan.slope T.gas.post))).congr_deriv
  rw [←Fan.slope_eq,←Fan.slope_eq]
  ring

theorem gap_slope (hc : 0 < lineSound S s) (hd : 0 < lineSound T s) :
    HasDerivAt (fun x => lineLog T x - lineLog S x)
      (numerator S T s / (lineSound S s * lineSound T s)) s := by
  apply ((line_deriv hd).sub (line_deriv hc)).congr_deriv
  unfold numerator
  field_simp
  ring

namespace Twin

variable (p : Twin o a b S T)
include p

theorem numerator_falling : StrictAnti (numerator S T) := by
  intro x y h
  rw [←neg_lt_neg_iff]
  exact inc (f := fun t => -numerator S T t) h (fun t _ => (numerator_deriv S T t).neg)
    (fun _ _ => neg_pos.mpr (sub_neg.mpr p.steeper))

theorem outside_falling : StrictAntiOn (logGap S T) (Icc (lastRay S) (lastRay T)) := by
  intro x hx y hy hxy
  have h₁ : firstRay T ≤ lastRay S := p.heads.le.trans (ray_order S)
  rw [logGap,logGap,massDensity,massDensity,massDensity,massDensity,
    ray_inner ⟨h₁.trans hx.1,hx.2⟩,ray_inner ⟨h₁.trans hy.1,hy.2⟩,
    ray_after hx.1,ray_after hy.1]
  exact sub_lt_sub_right (line_falling p.released.2 hx.2 hy.2 hxy) _

theorem gap_peak : SinglePeak (logGap S T) (firstRay S) (lastRay T) := by
  have h {x : ℝ} (hx : x ∈ Icc (firstRay S) (lastRay S)) :
      x ∈ Icc (firstRay T) (lastRay T) := ⟨p.heads.le.trans hx.1,hx.2.trans p.tips.le⟩
  refine one_peak (g := fun x => lineLog T x - lineLog S x)
    (h := numerator S T) (k := fun x => lineSound S x * lineSound T x)
    (u := lastRay S) p.tips.le ?_ ?_ ?_ (p.numerator_falling.strictAntiOn _) p.outside_falling
  · intro x hx
    rw [logGap,massDensity,massDensity,ray_inner hx,ray_inner (h hx)]
    rfl
  · exact fun _ hx => gap_slope (ray_sound p.released.1 hx.2) (ray_sound p.released.2 (h hx).2)
  exact fun _ hx => mul_pos (ray_sound p.released.1 hx.2) (ray_sound p.released.2 (h hx).2)

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.line_deriv
#print axioms Kasumi.Impact.Echo.line_falling
#print axioms Kasumi.Impact.Echo.clipped_le
#print axioms Kasumi.Impact.Echo.mass_positive
#print axioms Kasumi.Impact.Echo.log_continuous
#print axioms Kasumi.Impact.Echo.numerator_deriv
#print axioms Kasumi.Impact.Echo.gap_slope
#print axioms Kasumi.Impact.Echo.Twin.numerator_falling
#print axioms Kasumi.Impact.Echo.Twin.outside_falling
#print axioms Kasumi.Impact.Echo.Twin.gap_peak
