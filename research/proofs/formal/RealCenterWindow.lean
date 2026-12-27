import RealCenterPrice
import RealCenterResolve

/-! The two bounds in heat coordinates reduce to positive rational shifts in the product coordinate. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K R c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)

theorem price_window :
    (price o a t l u x≤R ↔
      valueAt o a t x-valueAt o a t u≤R ∧ valueAt o a t l-valueAt o a t x≤R) ∧
    (price o a t l u x<R ↔
      valueAt o a t x-valueAt o a t u<R ∧ valueAt o a t l-valueAt o a t x<R) := by
  unfold price best risk
  rw [add_comm,le_sub_iff_add_le.symm,abs_le,lt_sub_iff_add_lt.symm,abs_lt]
  constructor <;> constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]

theorem shift_window {x y V : ℝ} (hx : 0<x) (hy : 0<y) (hv : 0<V) (hr : 0≤R) :
    (V/x-V/y≤R ↔ bend (R/V) y≤x) ∧ (V/x-V/y<R ↔ bend (R/V) y<x) := by
  have hh : 0<1+R/V*y := by positivity
  unfold bend
  rw [div_le_iff₀ hh,div_lt_iff₀ hh]
  have hxy : V/x-V/y=(V*y-x*V)/(x*y) := by field_simp
  have hxv : x*(1+R/V*y)=x*(V+R*y)/V := by field_simp
  rw [hxy,hxv,div_le_iff₀ (mul_pos hx hy),div_lt_iff₀ (mul_pos hx hy),
    le_div_iff₀ hv,lt_div_iff₀ hv]
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem value_window {x y : ℝ} (hx : 0<x) (hy : 0<y) (hv : 0<slopeAt o a t) (hr : 0≤R) :
    (valueAt o a t x-valueAt o a t y≤R ↔ bend (R/slopeAt o a t) y≤x) ∧
    (valueAt o a t x-valueAt o a t y<R ↔ bend (R/slopeAt o a t) y<x) := by
  simp only [valueAt,Hermite.heat,add_sub_add_left_eq_sub]
  exact shift_window hx hy hv hr

theorem agree (hl : 0<l) (hx : 0<x) (hu : 0<u) (hv : 0<slopeAt o a t) (hr : 0≤R) :
    (price o a t l u x≤R ↔ bend (R/slopeAt o a t) u≤x ∧ bend (R/slopeAt o a t) x≤l) ∧
    (price o a t l u x<R ↔ bend (R/slopeAt o a t) u<x ∧ bend (R/slopeAt o a t) x<l) :=
  ⟨price_window.1.trans (and_congr (value_window hx hu hv hr).1 (value_window hl hx hv hr).1),
   price_window.2.trans (and_congr (value_window hx hu hv hr).2 (value_window hl hx hv hr).2)⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.price_window
#print axioms Kasumi.Condition.RealCenter.shift_window
#print axioms Kasumi.Condition.RealCenter.value_window
#print axioms Kasumi.Condition.RealCenter.agree
