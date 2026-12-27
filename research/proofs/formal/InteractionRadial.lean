import InteractionLift

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable (P : FlowData) (z : ℝ) (i : I) (m : Kind) (φ : Test)
  (h : Admits a p) (c r : ℝ) (t₀ t₁ : ℝ)

def radialSum :=
  let S := strip P.D c r φ t₀ t₁
  let Q := current P.D P.B z P.L P.hL i m
  S (BuriedWeak.fixed 0) (BuriedWeak.shock a p) (Q (rear h P.α r)) +
  S (BuriedWeak.shock a p) (contact a p) (Q (fore h P.α r)) +
  S (contact a p) movingEdge (Q (mid a p P.α r)) +
  S movingEdge (BuriedWeak.fixed 2) (Q (outerLayer r))

def originFlux :=
  ∫ t in t₀..t₁, stream (ray P.D) (g P.L P.hL i) (value P.D P.B z (rear h P.α 1) t 0 i) m *
    φ.val t (c+P.D*t)

def external (ξ : ℝ) :=
  ∫ t in t₀..t₁, stream (ray P.D) (g P.L P.hL i)
    (value P.D P.B z (outerLayer 1) t (1*2) i) m * φ.val t (ξ+P.D*t)

theorem zero_surface (Q : Flow) :
    surface P.D c r φ t₀ t₁ (BuriedWeak.fixed 0) Q =
      r*(∫ t in t₀..t₁, Q.F t 0 * φ.val t (c+P.D*t)) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [normalRate,BuriedWeak.fixed,lab,mul_zero,zero_mul,sub_zero,add_zero,mul_assoc]

theorem center_value :
    surface P.D c r φ t₀ t₁ (BuriedWeak.fixed 0)
      (current P.D P.B z P.L P.hL i m (rear h P.α r)) =
      r*originFlux P z i m φ h c t₀ t₁ := by
  rw [zero_surface,originFlux]
  apply congrArg (r * ·)
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (· * φ.val t (c+P.D*t)) (rear_contact P z i m h r t)

theorem end_value :
    surface P.D c r φ t₀ t₁ (BuriedWeak.fixed 2)
      (current P.D P.B z P.L P.hL i m (outerLayer r)) =
      r*external P z i m φ t₀ t₁ (c+r*2) := by
  rw [external,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hh := glue P.D P.B z r P.L P.hL t 1
  have he := contact_transfer m (n:=ray P.D) (hh.front i).1 rfl
  simp only [normalRate,BuriedWeak.fixed,current,lab,he,zero_mul,sub_zero,mul_assoc]
  rw [add_right_comm]

variable {t₀ t₁}
theorem radial_balance (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a) :
    radialSum P z i m φ h c r t₀ t₁ + pulse P.D c r P.L i m φ t₀ t₁ a p =
      r*external P z i m φ t₀ t₁ (c+r*2) - r*originFlux P z i m φ h c t₀ t₁ := by
  have hb := fun {w : Fan.Field} => region (w:=w) P.D P.B z P.L P.hL i m c r φ hr ht hj
  have he := jump_surface P.D P.B z P.α P.L P.hL i m h c r φ hr ht hj
  simp only [radialSum]
  rw [hb _ _ (regular_rear h P.α r hr),hb _ _ (regular_fore h P.α r hr),
    hb _ _ (regular_mid h P.α r hr),hb _ _ (regular_far r hr a),
    first_contact P.D P.B z P.α P.L P.hL i m h c r φ hr ht hj,
    second_contact (a:=a) (p:=p) P.D P.B z P.α P.L P.hL i m c r φ hr ht hj,
    center_value,end_value]
  linear_combination -he

end Kasumi.Interaction
#print axioms Kasumi.Interaction.zero_surface
#print axioms Kasumi.Interaction.center_value
#print axioms Kasumi.Interaction.end_value
#print axioms Kasumi.Interaction.radial_balance
