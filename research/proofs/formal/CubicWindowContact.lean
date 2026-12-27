import CubicWindowReduction

/-! The intermediate regime balances a shorter boundary step against the full central step. There is at most one balancing position. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def shoulder (u : ℝ) := 3*(1/2-u)^2
def crest (u : ℝ) := u^2*(3/2-2*u)
def excess (h u : ℝ) := crest u-descent (shoulder u) h
def Contact (h u : ℝ) := 0<u ∧ u≤h ∧ u≤1/4 ∧ excess h u=0

theorem crest_value (u : ℝ) : curve (shoulder u) u=crest u := by
  unfold shoulder curve crest
  ring

theorem crest_highest (hu : u≤1/4) (hs : s≤1) : curve (shoulder u) s≤crest u := by
  rw [←crest_value]
  apply sub_nonneg.mp
  rw [shoulder,flat_top]
  exact mul_nonneg (sq_nonneg _) (by linarith only [hu,hs])

theorem crest_strict (hx : 0≤x) (hxy : x<y) (hy : y≤1/4) : crest x<crest y := by
  have h : 0<3/2-2*y-x := by linarith only [hy,hxy]
  have ht := flat_top y x
  have hu : y≠x := hxy.ne'
  have hv : curve (shoulder y) x<crest y := by
    rw [←crest_value,←sub_pos,shoulder,ht]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu)) h
  rw [←crest_value]
  apply lt_of_le_of_lt _ hv
  apply curve_anti _ hx
  unfold shoulder
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hy])
    (by linarith only [hxy]) 2) (by norm_num)

theorem excess_strict (hh : 0<h) (hx : 0≤x) (hxy : x<y) (hy : y≤1/4) :
    excess h x<excess h y := by
  have hs : shoulder y≤shoulder x := by
    unfold shoulder
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hy])
      (by linarith only [hxy]) 2) (by norm_num)
  unfold excess descent
  linarith only [crest_strict hx hxy hy,mul_le_mul_of_nonneg_left hs hh.le]

theorem unique_contact (hh : 0<h) (hx : Contact h x) (hy : Contact h y) : x=y := by
  rcases lt_trichotomy x y with he|he|he
  · have hu := excess_strict hh hx.1.le he hy.2.2.1
    rw [hx.2.2.2,hy.2.2.2] at hu
    exact False.elim (lt_irrefl _ hu)
  · exact he
  have hu := excess_strict hh hy.1.le he hx.2.2.1
  rw [hx.2.2.2,hy.2.2.2] at hu
  exact False.elim (lt_irrefl _ hu)

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.crest_value
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.crest_highest
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.crest_strict
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.excess_strict
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.unique_contact
