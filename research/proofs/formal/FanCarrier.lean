import FanExcursion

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

def markerZ (z α r t μ : ℝ) := (z+r*α*μ)*thin t

include hp
theorem material_inlet (x : ℝ) :
    (Buried.inlet hp α r).v t (r*x) = r*α*(upstream p*travel a t x) := by
  have he := travel_shock hp 0
  unfold travel at he ⊢
  simp only [Buried.inlet,Buried.quiet]
  linear_combination α*r*he

omit hp in
theorem material_guard (a : Range) (t x : ℝ) :
    (Buried.buffer a α r).v t (r*x) = r*α*sideLoad a t x := by
  simp only [Buried.buffer,Buried.quiet,sideLoad,outer]
  ring

include ht
theorem branch_velocity (x : ℝ) :
    (value D B z (branches hp α r t x) t (r*x) i).v 2 =
      markerZ z α r t (marker a p t x) := by
  change (z+(branches hp α r t x).base.v t (r*x))*thin t=_
  simp only [branches,splitAt,BuriedWeak.movingEdge,BuriedWeak.contact,BuriedWeak.shock,marker,markerZ]
  split
  · split
    · rename_i hc
      split
      · rename_i hs
        rw [marker_core hp ht hs]
        simp only [middle,lift,Buried.middle,Buried.quiet]
        ring
      rename_i hs
      rw [marker_inlet hp (le_of_not_ge hs) hc]
      exact congrArg (fun d => (z+d)*thin t) (material_inlet hp α r x)
    rename_i hc
    rw [marker_guard hp (le_of_not_ge hc)]
    exact congrArg (fun d => (z+d)*thin t) (material_guard α r a t x)
  simp [outerLayer,lift,Buried.ambient]

include hr
theorem side_velocity (x : ℝ) :
    let Q := sideSample hp D α c r t (c+D*t+r*x)
    (value D B z Q.1 t Q.2 i).v 2 = markerZ z α r t (marker a p t x) := by
  simp only [sideSample,add_sub_cancel_left,show r*(r*x)=x by rw [←mul_assoc,←sq,hr,one_mul]]
  exact branch_velocity hp ht D B z α r i x

theorem tile_velocity {x : ℝ} (hx : 0 < x) :
    let Q := tileSample hp D α c t (c+D*t+r*x)
    (value D B z Q.1 t Q.2 i).v 2 = markerZ z α r t (marker a p t x) := by
  have hs := side_velocity hp ht D B z α c r hr i x
  rcases sq_eq_one_iff.mp hr with h|h
  · subst r
    rw [tileSample,if_neg (by linarith : ¬ c+D*t+1*x ≤ c+D*t)]
    exact hs
  subst r
  rw [tileSample,if_pos (by linarith : c+D*t+(-1)*x ≤ c+D*t)]
  exact hs

end Kasumi.Fan
#print axioms Kasumi.Fan.material_inlet
#print axioms Kasumi.Fan.material_guard
#print axioms Kasumi.Fan.branch_velocity
#print axioms Kasumi.Fan.side_velocity
#print axioms Kasumi.Fan.tile_velocity
