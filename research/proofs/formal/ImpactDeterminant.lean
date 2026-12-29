import ImpactMinor

/-! Twice integrating the slope minor gives a strict and quantitatively
conditioned order-two determinant of the release speeds. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {a b h x y : ℝ}

theorem single_minor (p : Range a b h) (hx : -h ≤ x) (hy : y ≤ h) (hxy : x ≤ y) :
    contrastGain a b h / 4 * ((x+h)*y-(x^2-h^2)/2) ≤
      density b h y * speed a h x - density a h y * speed b h x := by
  have k := weakInc hx
    (f := fun z => density b h y * speed a h z - density a h y * speed b h z -
      contrastGain a b h / 4 * (y*z-z^2/2))
    (f' := fun z => density b h y * density a h z - density a h y * density b h z -
      contrastGain a b h / 4 * (y-z))
    (by
      intro z hz
      obtain ⟨ha,hb,_⟩ := domain p ⟨hz.1,hz.2.trans (hxy.trans hy)⟩
      have u := (speed_deriv h p.first ha).const_mul (density b h y)
      have v := (speed_deriv h (p.first.trans p.order) hb).const_mul (density a h y)
      have w := (((hasDerivAt_id' z).const_mul y).sub
        (((hasDerivAt_id' z).pow 2).div_const 2)).const_mul (contrastGain a b h / 4)
      apply ((u.sub v).sub w).congr_deriv
      norm_num)
    (fun z hz => sub_nonneg.mpr (slope_minor p hz.1.le hy (hz.2.le.trans hxy)))
  dsimp only at k
  rw [origin p.first p.width,origin (p.first.trans p.order) p.width] at k
  linarith only [k]

theorem speed_minor (p : Range a b h) (hx : -h ≤ x) (hy : y ≤ h) (hxy : x ≤ y) :
    (b-a)*(1-h)/64 * (x+h)*(y-x)*(y+h) ≤
      speed b h y * speed a h x - speed a h y * speed b h x := by
  have k := weakInc hxy
    (f := fun z => speed b h z * speed a h x - speed a h z * speed b h x -
      contrastGain a b h / 4 * ((x+h)*(z^2/2)-(x^2-h^2)/2*z))
    (f' := fun z => density b h z * speed a h x - density a h z * speed b h x -
      contrastGain a b h / 4 * ((x+h)*z-(x^2-h^2)/2))
    (by
      intro z hz
      obtain ⟨ha,hb,_⟩ := domain p ⟨hx.trans hz.1,hz.2.trans hy⟩
      have u := (speed_deriv h (p.first.trans p.order) hb).mul_const (speed a h x)
      have v := (speed_deriv h p.first ha).mul_const (speed b h x)
      have w := (((((hasDerivAt_id' z).pow 2).div_const 2).const_mul (x+h)).sub
        ((hasDerivAt_id' z).const_mul ((x^2-h^2)/2))).const_mul (contrastGain a b h / 4)
      apply ((u.sub v).sub w).congr_deriv
      norm_num)
    (fun z hz => sub_nonneg.mpr (single_minor p hx (hz.2.le.trans hy) hz.1.le))
  dsimp only [contrastGain] at k
  linarith only [k]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.single_minor
#print axioms Kasumi.Impact.Echo.speed_minor
