import BuriedWeakTraces

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

structure Setup where
  D : ℝ
  b : ℝ → ℝ
  α : ℝ
  L : I → ℝ
  hL : ∀ i, 0 ≤ L i

variable (P : Setup) (z : ℝ) (i : I) (m : Kind) (φ : Test)
  (h : Admits a p) (c r : ℝ) (t₀ t₁ : ℝ)

def radialSum :=
  let S := strip P.D c r φ t₀ t₁
  let Q := flow P.D P.b z P.L P.hL i m
  S (fixed 0) (shock a p) (Q (middle h P.α)) +
  S (shock a p) (contact a p) (Q (inlet h P.α r)) +
  S (contact a p) movingEdge (Q (buffer a P.α r)) +
  S movingEdge (fixed 2) (Q (ambient r))

def originFlux :=
  ∫ t in t₀..t₁, stream (ray P.D) (g P.L P.hL i) (value P.D P.b z (middle h P.α) t 0 i) m *
    φ.val t (c+P.D*t)

def external (ξ : ℝ) :=
  ∫ t in t₀..t₁, stream (ray P.D) (g P.L P.hL i)
    (state (thin_pos t) zero_lt_one P.D (P.b z) (amp t) i) m * φ.val t (ξ+P.D*t)

theorem center_value :
    surface P.D c r φ t₀ t₁ (fixed 0)
      (flow P.D P.b z P.L P.hL i m (middle h P.α)) =
      r*originFlux P z i m φ h c t₀ t₁ := by
  rw [originFlux,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp [normalRate,fixed,flow,lab,mul_assoc]

theorem end_value :
    surface P.D c r φ t₀ t₁ (fixed 2)
      (flow P.D P.b z P.L P.hL i m (ambient r)) =
      r*external P z i m φ t₀ t₁ (c+r*2) := by
  rw [external,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [normalRate,fixed,flow,lab,exterior,zero_mul,sub_zero,mul_assoc]
  rw [add_right_comm]

variable {t₀ t₁}
theorem radial_balance (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a) :
    radialSum P z i m φ h c r t₀ t₁ + pulse P.D c r P.L i m φ t₀ t₁ a p =
      r*external P z i m φ t₀ t₁ (c+r*2) - r*originFlux P z i m φ h c t₀ t₁ := by
  have hb := fun {w : Buried.Field} => region (w:=w) P.D P.b z P.L P.hL i m c r φ hr ht hj
  have he := jump_surface P.D P.b z P.α P.L P.hL i m h c r φ hr ht hj
  simp only [radialSum]
  rw [hb _ _ (middle_ready h P.α),hb _ _ (inlet_ready h P.α r),
    hb _ _ (buffer_ready (a:=a) P.α r),hb _ _ (exterior_ready a r),
    first_contact P.D P.b z P.α P.L P.hL i m h c r φ hr ht,
    second_contact (a:=a) P.D P.b z P.α P.L P.hL i m c r φ hr ht hj,
    center_value,end_value]
  linear_combination -he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.center_value
#print axioms Kasumi.BuriedWeak.end_value
#print axioms Kasumi.BuriedWeak.radial_balance
