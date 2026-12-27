import PressureWorkCompress

/-! A single pressure improves the two-plane upper certificate by an explicit discount, strictly if the pressure difference costs energy at both endpoints. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

variable (u : Vec E) {x y : Vec V} (hx : 0 < rate g k p x) (hy : rate g k p y < 0)

theorem best_discount {d : ℝ} (hd : 0 ≤ d) (X Y A : ℝ) :
    max (A-d*X/2) (A-d*Y/2)=A-d*min X Y/2 := by
  rcases le_total X Y with h|h
  · rw [min_eq_left h,max_eq_left]
    linarith only [mul_le_mul_of_nonneg_left h hd]
  rw [min_eq_right h,max_eq_right]
  linarith only [mul_le_mul_of_nonneg_left h hd]

include hs hw hx hy

theorem compressed_cap :
    let a := rate g k p x
    let b := rate g k p y
    let l := crossWeight a b
    let T := crossValue a b (error g u p f x) (error g u p f y)
    worstTrial g k u p (convex l x y) f=T-l*(1-l)*min (energy g (x-y)) (energy k (x-y))/2 := by
  obtain ⟨ha,hb⟩ := opposing hx hy
  have he (z : Vec V) : error k u p f z=error g u p f z+rate g k p z :=
    by linarith only [rise g k hs hw p f u z]
  dsimp only
  rw [worstTrial,error_mix,error_mix,he x,he y,crossing_value hx hy,shifted_crossing hx hy]
  exact best_discount (mul_nonneg ha.le (sub_nonneg.mpr hb.le)) _ _ _

theorem compressed_strict :
    let a := rate g k p x
    let b := rate g k p y
    let l := crossWeight a b
    let T := crossValue a b (error g u p f x) (error g u p f y)
    worstTrial g k u p (convex l x y) f < T ↔
      0 < energy g (x-y) ∧ 0 < energy k (x-y) := by
  obtain ⟨ha,hb⟩ := opposing hx hy
  have hh := mul_pos ha (sub_pos.mpr hb)
  dsimp only
  rw [compressed_cap g k hs hw p f u hx hy,sub_lt_self_iff,div_pos_iff_of_pos_right two_pos,
    mul_pos_iff_of_pos_left hh,lt_min_iff]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.best_discount
#print axioms Kasumi.PressureWork.compressed_cap
#print axioms Kasumi.PressureWork.compressed_strict
