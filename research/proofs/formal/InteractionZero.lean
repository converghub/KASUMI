import InteractionPositive
import InteractionBulk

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

open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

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
  have hv (Z : ℝ → ℝ) : zBoundary B φ t X Z = 0 := by
    apply integral_zero_on B.hy
    intro y yh
    rw [(hz.z t h X hX y yh).2,(hz.z t h X hX y yh).1,mul_zero,mul_zero,sub_self]
  rw [hy,hv,add_zero]

theorem interior_balance (hj : Icc t₀ t₁ ⊆ times a) :
    tested P T ξ i m φ B t₀ t₁ + pulses P i m φ B T ξ t₀ t₁ = 0 := by
  have h := weak_balance P T ξ i m φ B ht hj
  simpa only [caps_zero i m hz (.inl rfl),caps_zero i m hz (.inr rfl),
    ends_zero i m ht hz,sides_zero i m ht hz,add_zero] using h

theorem weak_euler (hj : Icc t₀ t₁ ⊆ times a)
    (hm : conservative m) : tested P T ξ i m φ B t₀ t₁ = 0 := by
  simpa only [without_atoms P T ξ i m φ B hm,add_zero] using interior_balance i m ht hz hj

end Kasumi.Interaction
#print axioms Kasumi.Interaction.caps_zero
#print axioms Kasumi.Interaction.ends_zero
#print axioms Kasumi.Interaction.sides_zero
#print axioms Kasumi.Interaction.interior_balance
#print axioms Kasumi.Interaction.weak_euler
