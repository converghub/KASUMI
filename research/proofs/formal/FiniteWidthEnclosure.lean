import FiniteWidthEndData
import FiniteWidthQuadrature

/-! A midpoint split gives two lower tangents for the integral and a secant gives the opposite bound. The resulting polynomial estimates have no hidden constants. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem lower_tangent (h : bends p) (hx : x∈Ioo (0:ℝ) 1) :
    0≤p.eval x-p.eval 0-(derivative p).eval 0*x := by
  obtain ⟨t,ht,he⟩ := mean p hx.1
  have hs := mul_le_mul_of_nonneg_right
    (h 0 t le_rfl ht.1.le (ht.2.le.trans hx.2.le)) hx.1.le
  linarith only [hs,he]

theorem upper_tangent (h : bends p) (hx : x∈Ioo (0:ℝ) 1) :
    0≤p.eval x-(p.eval 1-(derivative p).eval 1)-(derivative p).eval 1*x := by
  obtain ⟨t,ht,he⟩ := mean p hx.2
  have hs := mul_le_mul_of_nonneg_right
    (h t 1 (hx.1.le.trans ht.1.le) ht.2.le le_rfl) (sub_nonneg.mpr hx.2.le)
  linarith only [hs,he]

theorem upper_trapezoid (h : bends (derivative p)) :
    ((derivative p).eval 0+(derivative p).eval 1)/2 -
      ((derivative (derivative p)).eval 1-(derivative (derivative p)).eval 0)/8 ≤
      p.eval 1-p.eval 0 := by
  obtain ⟨x,hx,he⟩ := affine_mean p (show (0:ℝ)<1/2 by norm_num) ((derivative p).eval 0)
    ((derivative (derivative p)).eval 0)
  obtain ⟨y,hy,hf⟩ := affine_mean p (show (1:ℝ)/2<1 by norm_num)
    ((derivative p).eval 1-(derivative (derivative p)).eval 1)
    ((derivative (derivative p)).eval 1)
  have hl := lower_tangent h (show x∈Ioo (0:ℝ) 1 from ⟨hx.1,hx.2.trans (by norm_num)⟩)
  have hu := upper_tangent h (show y∈Ioo (0:ℝ) 1 from ⟨lt_trans (by norm_num) hy.1,hy.2⟩)
  linarith only [hl,hu,he,hf]

theorem field_bends (hn : 1≤n) (hr : 0<r) (h : clear n r) : bends (field n r) :=
  fun x y _ hx hy => (cap_shape hn hr h).2.1 x y hx (hy.trans (clear_left hr h))

theorem bracket (hn : 1≤n) (hr : 0<r) (h : clear n r) :
    1-(n:ℝ)^2*r≤(threshold n).eval r ∧
    (threshold n).eval r≤1-(n:ℝ)^2*r+(n:ℝ)^2*((n:ℝ)^2-1)*r^2/6 := by
  have ht := field_bends hn hr h
  have hl := lower_trapezoid (p:=potential n r) ht
  have hu := upper_trapezoid (p:=potential n r) ht
  rw [field_total] at hl hu
  change 1≤((field n r).eval 0+(field n r).eval 1)/2 at hl
  change ((field n r).eval 0+(field n r).eval 1)/2-
    ((derivative (field n r)).eval 1-(derivative (field n r)).eval 0)/8≤1 at hu
  rw [field_turn] at hu
  rw [←endpoint]
  constructor <;> linarith only [field_difference n r,hl,hu]

theorem better (hn : 2≤n) (hr : 0<r) (h : clear n r) :
    1-(n:ℝ)^2*r<(threshold n).eval r := by
  have hs : bendsMore (field n r) :=
    fun x y _ hx hy => (cap_shape (show 1≤n by omega) hr h).2.2 hn x y hx (hy.trans (clear_left hr h))
  have hl := strict_trapezoid (p:=potential n r) hs
  rw [field_total] at hl
  change 1<((field n r).eval 0+(field n r).eval 1)/2 at hl
  rw [←endpoint]
  linarith only [hl,field_difference n r]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lower_tangent
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.upper_tangent
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.upper_trapezoid
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_bends
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.bracket
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.better
