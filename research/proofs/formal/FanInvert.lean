import FanSecants

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

def invertU (R : ℝ) := (4+3*R+√(R*(32+9*R)))/4
def nearestU (a : Range) (y : ℝ) := max (upstream a.lo) (min (upstream a.hi) y)
def predictU (a : Range) (y : ℝ) := invertU (nearestU a y)

theorem invertU_gt (h : 0 < x) : 1 < invertU x := by
  unfold invertU
  linarith only [h,sqrt_nonneg (x*(32+9*x))]

theorem invertU_exact (h : 0 < x) : upstream (invertU x)=x := by
  rw [upstream,div_eq_iff (show 3*invertU x+1≠0 by linarith only [invertU_gt h])]
  unfold invertU
  linear_combination 1/8*sq_sqrt (by positivity : 0 ≤ x*(32+9*x))

theorem upstream_le_iff (h : 1 < p) (k : 1 < q) : upstream p ≤ upstream q ↔ p ≤ q :=
  upstream_strict.le_iff_le h k

theorem invertU_back (hp : 1 < p) : invertU (upstream p)=p :=
  upstream_strict.injOn (invertU_gt (rho_pre hp)) hp (invertU_exact (rho_pre hp))

theorem nearestU_bounds (a : Range) (x : ℝ) :
    nearestU a x ∈ Icc (upstream a.lo) (upstream a.hi) :=
  ⟨le_max_left _ _,max_le (up_order (lower_admits a) (upper_admits a) a.valid)
    (min_le_left ..)⟩

theorem nearestU_pos (a : Range) (x : ℝ) :
    0 < nearestU a x := (rho_pre a.strong).trans_le (nearestU_bounds a x).1

theorem predict_valid (a : Range) (x : ℝ) : Admits a (predictU a x) := by
  have he := nearestU_pos a x
  have hh := invertU_gt he
  rw [predictU]
  constructor
  · rw [←upstream_le_iff a.strong hh,invertU_exact he]
    exact (nearestU_bounds a x).1
  rw [←upstream_le_iff hh (a.strong.trans_le a.valid),invertU_exact he]
  exact (nearestU_bounds a x).2

theorem predict_back (a : Range) (x : ℝ) : upstream (predictU a x)=nearestU a x :=
  invertU_exact (nearestU_pos a x)

theorem predict_order (a : Range) : Monotone (predictU a) := by
  intro x y h
  rw [←upstream_le_iff (strong (predict_valid a x)) (strong (predict_valid a y)),
    predict_back,predict_back,nearestU,nearestU]
  gcongr

include hp
theorem predict_exact : predictU a (upstream p)=p := by
  rw [predictU,nearestU,min_eq_right (up_order hp (upper_admits a) hp.2),
    max_eq_right (up_order (lower_admits a) hp hp.1),invertU_back (strong hp)]

end Kasumi.Fan
#print axioms Kasumi.Fan.invertU_gt
#print axioms Kasumi.Fan.invertU_exact
#print axioms Kasumi.Fan.upstream_le_iff
#print axioms Kasumi.Fan.invertU_back
#print axioms Kasumi.Fan.nearestU_bounds
#print axioms Kasumi.Fan.nearestU_pos
#print axioms Kasumi.Fan.predict_valid
#print axioms Kasumi.Fan.predict_back
#print axioms Kasumi.Fan.predict_order
#print axioms Kasumi.Fan.predict_exact
