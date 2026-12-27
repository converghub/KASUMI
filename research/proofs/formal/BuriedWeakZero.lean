import BuriedWeakSource

/-! Boundary-free tests include all C¹ functions supported in the open tube. Only the trace, not the derivatives, has to vanish. -/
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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

def InSection (B : Rect) (u : Cross) := u.1 ∈ Icc B.y₀ B.y₁ ∧ u.2 ∈ Icc B.z₀ B.z₁
def InSpan (t X : ℝ) := X ∈ Icc (ξ+P.D*t) (finish T ξ+P.D*t)

structure ZeroTrace (t₀ t₁ : ℝ) : Prop where
  time : ∀ t, (t = t₀ ∨ t = t₁) → ∀ X, InSpan P T ξ t X →
    ∀ u, InSection B u → φ.val ((t,X),u) = 0
  ends : ∀ t ∈ Icc t₀ t₁, ∀ u, InSection B u →
    φ.val ((t,ξ+P.D*t),u) = 0 ∧ φ.val ((t,finish T ξ+P.D*t),u) = 0
  y : ∀ t ∈ Icc t₀ t₁, ∀ X, InSpan P T ξ t X → ∀ z ∈ Icc B.z₀ B.z₁,
    φ.val ((t,X),(B.y₀,z)) = 0 ∧ φ.val ((t,X),(B.y₁,z)) = 0
  z : ∀ t ∈ Icc t₀ t₁, ∀ X, InSpan P T ξ t X → ∀ y ∈ Icc B.y₀ B.y₁,
    φ.val ((t,X),(y,B.z₀)) = 0 ∧ φ.val ((t,X),(y,B.z₁)) = 0

theorem integral_zero_on {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b)
    (hz : ∀ t ∈ Icc a b, f t = 0) : (∫ t in a..b, f t) = 0 := by
  rw [←intervalIntegral.integral_zero (a:=a) (b:=b)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact hz

theorem across_zero_on {f : Cross → ℝ} (hz : ∀ u, InSection B u → f u = 0) :
    BuriedWeak.across B f = 0 :=
  integral_zero_on B.hy fun y hy => integral_zero_on B.hz fun z hz₁ => hz (y,z) ⟨hy,hz₁⟩

variable {P T ξ φ B} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hz : ZeroTrace P T ξ φ B t₀ t₁)
include hz

theorem caps_zero (h : t=t₀ ∨ t=t₁) : stock P T ξ i m φ B t = 0 := by
  rw [stock_3D]
  apply integral_zero_on (width_nonnegative P T ξ t)
  intro X hX
  apply across_zero_on
  intro u hu
  rw [hz.time t h X hX u hu,mul_zero]

include ht
theorem ends_zero : throughEnds P i m φ B T ξ t₀ t₁ = 0 := by
  suffices h :
      ∀ d, (d=ξ ∨ d=finish T ξ) → endFlux P i m φ B t₀ t₁ d = 0 by
    rw [throughEnds,h _ (.inr rfl),h _ (.inl rfl),sub_self]
  intro d hd
  apply integral_zero_on ht
  intro t h
  apply across_zero_on
  intro u hu
  rcases hd with rfl|rfl
  · rw [(hz.ends t h u hu).1,mul_zero]
  rw [(hz.ends t h u hu).2,mul_zero]

theorem sides_zero : sides P T ξ i m φ B t₀ t₁ = 0 := by
  rw [sides_3D]
  apply integral_zero_on ht
  intro t h
  apply integral_zero_on (width_nonnegative P T ξ t)
  intro X hX
  have hy (Y : ℝ → ℝ) : yJump B φ t X Y = 0 := by
    apply integral_zero_on B.hz
    intro z zh
    rw [(hz.y t h X hX z zh).2,(hz.y t h X hX z zh).1,sub_self,mul_zero]
  have hv (Z : ℝ) : zJump B φ t X Z = 0 := by
    apply integral_zero_on B.hy
    intro y yh
    rw [(hz.z t h X hX y yh).2,(hz.z t h X hX y yh).1,sub_self,mul_zero]
  rw [hy,hv,add_zero]

theorem interior_balance (hc : Continuous P.b) (hj : Icc t₀ t₁ ⊆ times a) :
    tested P T ξ i m φ B t₀ t₁ + pulses P i m φ B T ξ t₀ t₁ = 0 := by
  have h := weak_balance T ξ i m φ B hc ht hj
  simpa only [caps_zero i m hz (.inl rfl),caps_zero i m hz (.inr rfl),
    ends_zero i m ht hz,sides_zero i m ht hz,add_zero] using h

theorem weak_euler (hc : Continuous P.b) (hj : Icc t₀ t₁ ⊆ times a)
    (hm : conservative m) : tested P T ξ i m φ B t₀ t₁ = 0 := by
  simpa only [without_atoms P T ξ i m φ B hm,add_zero] using interior_balance i m ht hz hc hj

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.integral_zero_on
#print axioms Kasumi.BuriedWeak.across_zero_on
#print axioms Kasumi.BuriedWeak.caps_zero
#print axioms Kasumi.BuriedWeak.ends_zero
#print axioms Kasumi.BuriedWeak.sides_zero
#print axioms Kasumi.BuriedWeak.interior_balance
#print axioms Kasumi.BuriedWeak.weak_euler
