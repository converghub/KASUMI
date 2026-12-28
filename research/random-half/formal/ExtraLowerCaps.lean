import ExtraLowerCurrent

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
namespace Design
variable {D : Design} {d e : ℝ} {p : ℕ}
variable (K : Fleet D d) (A : Finset Tile) (J : Controls K A)
variable (v : D.Valid)
  (S : ∀ j, Survey (K j).H (D.L.guide j) D.L.n e)
  (hb : Layout.bill K A < 1) (hs : ∀ j, (S j).invoice A < 1)
  (hz : |drift 128 64 A.card| ≤ D.L.z)


include hb hs in
theorem prior_le (j : Bool) (y x : ℕ) :
    |prior (Layout.row K A j y) (x%64)| ≤
      (D.L.guide j).budget (D.L.R j) 64 (x%64) D.L.n := by
  let f := Layout.row K A j y
  have hf : ∑ i, f i = 0 := (K j).row A y
  have hh : ∀ i, |f i| ≤ D.L.R j := fun i =>
    (K j).H.small A (Layout.bill_each K A hb j).1 (y,i)
  refine Window.anchored f hf hh ?_ _ (Nat.mod_lt _ (by decide : 0 < 64)).le
  intro i hi
  rw [Window.suffix f hf ((S j).length i hi)]
  exact (S j).endpoints A (hs j) ⟨i,hi⟩ y

include v hb hs in
theorem noiseH (y x : ℕ) :
    |Window.point D.L.Y 128 y * (∑ j, Window.lift (D.L.X j) (Layout.row K A j y) x) +
      (stream K A J (y+1) x - stream K A J y x)| ≤
        Window.point D.L.Y 128 y * D.chargeH x + Rim.slope y * D.extra x := by
  have ht (j : Bool) := Bridge.along (J j) (v.Xn j) y x (prior_le K A S hb hs j y x)
  unfold stream chargeH extra
  rw [v.rim,mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun j _ => ht j

include v in
theorem noiseV (y x : ℕ) :
    |(∑ j, Window.point (D.L.X j) 64 x * Window.lift D.L.Y (Layout.col K A j x) y) -
      (stream K A J y (x+1) - stream K A J y x)| ≤ D.chargeV x := by
  unfold stream chargeV
  rw [v.rim,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun j _ => Bridge.across (J j) (v.Xn j) y x ((K j).col A x)

include v hz hb hs in
theorem capH {y x : ℕ} (hy : y < 1024) (hx : x ≤ 512) :
    |smoothH K A J y x| ≤ 1 := by
  have hb0 := ypos v y
  have hb1 := (v.scanY y hy.le).1
  have h0 := (v.scanX x hx).wall
  have ht := v.Fn x
  have hu : |Hmean D A y x| ≤
      (1-Window.point D.L.Y 128 y)*D.wall x+Window.point D.L.Y 128 y*D.F x := by
    have hw := add_nonneg (mul_nonneg (sub_nonneg.mpr hb1) h0) (mul_nonneg hb0 ht)
    rw [Hmean,abs_mul,abs_of_nonneg hw]
    exact mul_le_of_le_one_left hw (ratio_le A v hz)
  rw [smoothH,add_assoc]
  refine (abs_add_le _ _).trans ((add_le_add hu (noiseH K A J v S hb hs y x)).trans ?_)
  linarith only [safe v hy.le hx]

include v hz in
theorem capV {y x : ℕ} (hy : y ≤ 1024) (hx : x ≤ 512) :
    |smoothV K A J y x| ≤ 1 := by
  have ht := (v.scanY y hy).2
  have hv : |Vmean D A y x| ≤ 8*|D.weight x| * D.L.G := by
    rw [Vmean,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by norm_num) (ratio_le A v hz)) (abs_nonneg _)) ht
      (abs_nonneg _) (by positivity)
  rw [smoothV,add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add hv (noiseV K A J v y x)).trans (v.scanX x hx).top)

end Design

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Design.capH
#print axioms Kasumi.Grid.Extra.Design.capV
