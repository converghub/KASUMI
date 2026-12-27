import InteractionBox
import InteractionTime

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

def stock (t : ℝ) := spatial P T ξ (inventory P i m φ B) t
def tested (t₀ t₁ : ℝ) := spacetime P T ξ (production P i m φ B) t₀ t₁
def sides (t₀ t₁ : ℝ) := spacetime P T ξ (faces4 P i m φ B) t₀ t₁

def labExpression (t X : ℝ) (u : Cross) :=
  let q := stateAt P T ξ t X u.2
  let curr := fun n => stream n (g P.L P.hL i) (q i) m
  let e : Event := ((t,X),u)
  curr (EulerRay.time V)*partialAt φ τ e +
  curr (ray 0)*partialAt φ ex e +
  rhs (g P.L P.hL) q (gradientAt P T ξ t X) i m * φ.val e +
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
      zBoundary B φ t X (fun z => stream zAxis (g P.L P.hL i) (stateAt P T ξ t X z i) m) := rfl

theorem without_atoms (hm : conservative m) (t₀ t₁ : ℝ) :
    pulses P i m φ B T ξ t₀ t₁ = 0 := by
  simp [pulses,singular,pairTrack,track,no_atom hm]

theorem energy_split (t₀ t₁ : ℝ) :
    pulses P i .internal φ B T ξ t₀ t₁ =
    singular P φ B T ξ t₀ t₁ (reversible P.L i) +
      singular P φ B T ξ t₀ t₁ (irreversible i) := by
  have hh := continuous_thin
  have hf (p : ℝ) : Continuous (reversible P.L i p) := by
    unfold reversible irreversible
    fun_prop
  have hk (p : ℝ) : Continuous (irreversible i p) := by unfold irreversible; fun_prop
  simp only [pulses,singular,atom,pairTrack,track_add P φ B t₀ t₁ _ _ _ _ (hf _) (hk _),
    Finset.sum_add_distrib]
  ring

variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem weak_balance :
    tested P T ξ i m φ B t₀ t₁ + stock P T ξ i m φ B t₀ +
      pulses P i m φ B T ξ t₀ t₁ =
    stock P T ξ i m φ B t₁ + throughEnds P i m φ B T ξ t₀ t₁ +
      sides P T ξ i m φ B t₀ t₁ := by
  have h := box_balance P i m φ B T ξ ht hj
  rw [window_eq P T ξ ht hj (net_regular P i m φ B) (inventory_regular P i m φ B)] at h
  unfold net at h
  rw [spacetime_sub P T ξ ht hj (production_regular P i m φ B)
    (faces_regular P i m φ B)] at h
  unfold tested stock sides
  linear_combination h

theorem weak_conservation (hm : conservative m) :
    tested P T ξ i m φ B t₀ t₁ + stock P T ξ i m φ B t₀ =
    stock P T ξ i m φ B t₁ + throughEnds P i m φ B T ξ t₀ t₁ +
      sides P T ξ i m φ B t₀ t₁ := by
  simpa only [without_atoms P T ξ i m φ B hm,add_zero] using weak_balance P T ξ i m φ B ht hj

theorem weak_internal :
    tested P T ξ i .internal φ B t₀ t₁ + stock P T ξ i .internal φ B t₀ +
      (singular P φ B T ξ t₀ t₁ (reversible P.L i) +
       singular P φ B T ξ t₀ t₁ (irreversible i)) =
    stock P T ξ i .internal φ B t₁ + throughEnds P i .internal φ B T ξ t₀ t₁ +
      sides P T ξ i .internal φ B t₀ t₁ := by
  rw [←energy_split]
  exact weak_balance P T ξ i .internal φ B ht hj

end Kasumi.Interaction
#print axioms Kasumi.Interaction.tested_3D
#print axioms Kasumi.Interaction.stock_3D
#print axioms Kasumi.Interaction.sides_3D
#print axioms Kasumi.Interaction.without_atoms
#print axioms Kasumi.Interaction.energy_split
#print axioms Kasumi.Interaction.weak_balance
#print axioms Kasumi.Interaction.weak_conservation
#print axioms Kasumi.Interaction.weak_internal
