import BuriedWeakTime

/-! One laboratory-frame balance on the full train for any C¹ test. Three-dimensional state, two time faces, all six space faces, smooth sources and singular sheet terms. -/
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

def stock (t : ℝ) := spatial P T ξ (inventory P i m φ B) t
def tested (t₀ t₁ : ℝ) := spacetime P T ξ (production P i m φ B) t₀ t₁
def sides (t₀ t₁ : ℝ) := spacetime P T ξ (faces4 P i m φ B) t₀ t₁

def labExpression (t X : ℝ) (u : Cross) :=
  let q := stateAt P T ξ t X u.2
  let curr := fun n => stream n (g P.L P.hL i) (q i) m
  let e : Event := ((t,X),u)
  curr (EulerRay.time V)*partialAt φ τ e +
  curr (ray 0)*partialAt φ ex e +
  source (g P.L P.hL) q (gradientAt P T ξ t X) i m * φ.val e +
  curr yAxis*partialAt φ ey e + curr zAxis*partialAt φ ez e

theorem tested_3D (t₀ t₁ : ℝ) :
    tested P T ξ i m φ B t₀ t₁ =
      ∫ t in t₀..t₁, ∫ X in ξ+P.D*t..finish T ξ+P.D*t,
        BuriedWeak.across B (labExpression P T ξ i m φ t X) := rfl

theorem stock_3D (t : ℝ) :
    stock P T ξ i m φ B t =
      ∫ X in ξ+P.D*t..finish T ξ+P.D*t, BuriedWeak.across B (fun u =>
        stream (EulerRay.time V) (g P.L P.hL i) (stateAt P T ξ t X u.2 i) m *
          φ.val ((t,X),u)) := rfl

theorem sides_3D (t₀ t₁ : ℝ) :
    sides P T ξ i m φ B t₀ t₁ =
      ∫ t in t₀..t₁, ∫ X in ξ+P.D*t..finish T ξ+P.D*t,
      yJump B φ t X (fun z => stream yAxis (g P.L P.hL i) (stateAt P T ξ t X z i) m) +
      zJump B φ t X (stream zAxis (g P.L P.hL i) (stateAt P T ξ t X B.z₀ i) m) := by
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro X _
  unfold kernelAt evaluate faces4
  rw [←flux_z P i m B.z₀]
  rfl

theorem without_atoms (hm : conservative m) (t₀ t₁ : ℝ) :
    pulses P i m φ B T ξ t₀ t₁ = 0 := by
  simp [pulses,singular,no_atom hm]

theorem energy_split (t₀ t₁ : ℝ) :
    pulses P i .internal φ B T ξ t₀ t₁ =
    singular P φ B T ξ t₀ t₁ (reversible P.L i) +
      singular P φ B T ξ t₀ t₁ (irreversible i) := by
  simp [pulses,singular,atom,add_mul,Finset.sum_add_distrib]

variable {P} {t₀ t₁ : ℝ} (hc : Continuous P.b) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include hc ht hj

theorem weak_balance :
    tested P T ξ i m φ B t₀ t₁ + stock P T ξ i m φ B t₀ +
      pulses P i m φ B T ξ t₀ t₁ =
    stock P T ξ i m φ B t₁ + throughEnds P i m φ B T ξ t₀ t₁ +
      sides P T ξ i m φ B t₀ t₁ := by
  have h := box_balance i m φ B T ξ hc ht hj
  rw [window_eq P T ξ ht hj (net_regular hc i m φ B) (inventory_regular hc i m φ B)] at h
  unfold net at h
  rw [spacetime_sub P T ξ ht hj (production_regular hc i m φ B)
    (faces_regular hc i m φ B)] at h
  unfold tested stock sides
  linear_combination h

theorem weak_conservation (hm : conservative m) :
    tested P T ξ i m φ B t₀ t₁ + stock P T ξ i m φ B t₀ =
    stock P T ξ i m φ B t₁ + throughEnds P i m φ B T ξ t₀ t₁ +
      sides P T ξ i m φ B t₀ t₁ := by
  simpa only [without_atoms P T ξ i m φ B hm,add_zero] using weak_balance T ξ i m φ B hc ht hj

theorem weak_internal :
    tested P T ξ i .internal φ B t₀ t₁ + stock P T ξ i .internal φ B t₀ +
      (singular P φ B T ξ t₀ t₁ (reversible P.L i) +
       singular P φ B T ξ t₀ t₁ (irreversible i)) =
    stock P T ξ i .internal φ B t₁ + throughEnds P i .internal φ B T ξ t₀ t₁ +
      sides P T ξ i .internal φ B t₀ t₁ := by
  rw [←energy_split]
  exact weak_balance T ξ i .internal φ B hc ht hj

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.tested_3D
#print axioms Kasumi.BuriedWeak.stock_3D
#print axioms Kasumi.BuriedWeak.sides_3D
#print axioms Kasumi.BuriedWeak.without_atoms
#print axioms Kasumi.BuriedWeak.energy_split
#print axioms Kasumi.BuriedWeak.weak_balance
#print axioms Kasumi.BuriedWeak.weak_conservation
#print axioms Kasumi.BuriedWeak.weak_internal
