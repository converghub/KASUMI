import BuriedField
import BuriedGeometry

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def quiet {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (u c m : ℝ) : Field where
  ρ := fun _ => ρ
  p := p
  density := fun _ => hρ
  pressure := hp
  u := fun _ _ => u
  v := fun t x => c+m*(x-u*t)
  a := fun _ => 0
  ux := fun _ _ => 0
  vx := fun _ _ => m
  da := fun _ => 0

theorem uniform {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (u c m t x : ℝ) :
    Local (quiet hρ hp u c m) t x := by
  constructor <;> simp only [quiet,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · convert ((((hasDerivAt_id' t).const_mul u).const_sub x).const_mul m).const_add c using 1
    ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa using (((hasDerivAt_id' x).sub_const (u*t)).const_mul m).const_add c

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

def middle (α : ℝ) := quiet (rho_post (strong h)) (positive h) 0 0 (α*compressed p)
def inlet (α r : ℝ) := quiet (rho_pre (strong h)) zero_lt_one (-r)
  (α*r*(compressed p-upstream p)*core a p 0) (α*upstream p)
def buffer (a : Range) (α r : ℝ) := quiet (guard_pos a) zero_lt_one (-r)
  (α*r*(load a-guard a)) (α*guard a)

theorem center (α t : ℝ) : (middle h α).v t 0 = 0 := by simp [middle,quiet]

theorem shear_match (α r t : ℝ) :
    (inlet h α r).v t (r*core a p t) = (middle h α).v t (r*core a p t) := by
  simp only [middle,inlet,quiet]
  rw [expansion a p t]
  linear_combination α*r*t*(mass_jump h).1 - α*r*t*(mass_jump h).2

theorem buffer_match (α r t : ℝ) :
    (inlet h α r).v t (r*meet a p t) = (buffer a α r).v t (r*meet a p t) := by
  simp only [inlet,buffer,quiet,meet]
  linear_combination α*r*width_balance h

end Kasumi.Buried
#print axioms Kasumi.Buried.uniform
#print axioms Kasumi.Buried.center
#print axioms Kasumi.Buried.shear_match
#print axioms Kasumi.Buried.buffer_match
