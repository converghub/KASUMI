import FanReceiver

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

variable (D B z α c r : ℝ) (hr : r^2=1) (i : I)

def sideZ (X : ℝ) :=
  let Q := sideSample hp D α c r t X
  (value D B z Q.1 t Q.2 i).v 2

def tileZ (X : ℝ) :=
  let Q := tileSample hp D α c t X
  (value D B z Q.1 t Q.2 i).v 2

include ht
include hr in
theorem side_obs (X : ℝ) :
    sideZ (t:=t) hp D B z α c r i X=
      markerZ z α r t (marker a p t (r*(X-(c+D*t)))) := by
  have he := side_velocity hp ht D B z α c r hr i (r*(X-(c+D*t)))
  rw [show c+D*t+r*(r*(X-(c+D*t)))=X by rw [←mul_assoc,←sq,hr,one_mul];ring] at he
  exact he

include hle
include hr in
theorem side_contrast (X : ℝ) (hX : 0 ≤ r*(X-(c+D*t))) :
    |sideZ (t:=t) hq D B z α c r i X - sideZ (t:=t) hp D B z α c r i X| ≤
      |α| *thin t*excursion a p q := by
  rw [side_obs hp ht D B z α c r hr i,side_obs hq ht D B z α c r hr i,markerZ,markerZ]
  have hj : |r|=1 := by simpa [hr] using (sqrt_sq_eq_abs r).symm
  rw [←sub_mul,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_mul,abs_mul,hj,one_mul,
    abs_of_pos (thin_pos t)]
  rw [mul_right_comm |α|]
  exact mul_le_mul_of_nonneg_left (excursion_bound hp hq hle ht hX)
    (mul_nonneg (abs_nonneg _) (thin_pos _).le)

theorem tile_contrast (X : ℝ) :
    |tileZ (t:=t) hq D B z α c i X-tileZ (t:=t) hp D B z α c i X| ≤
      |α| *thin t*excursion a p q := by
  unfold tileZ tileSample
  split
  · exact side_contrast hp hq hle ht D B z α c (-1) (by norm_num) i X (by linarith)
  exact side_contrast hp hq hle ht D B z α c 1 (by norm_num) i X (by linarith)

end Kasumi.Fan
#print axioms Kasumi.Fan.side_obs
#print axioms Kasumi.Fan.side_contrast
#print axioms Kasumi.Fan.tile_contrast
