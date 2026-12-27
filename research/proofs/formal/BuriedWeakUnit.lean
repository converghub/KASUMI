import BuriedWeakFirstLaw

/-! The unit test yields extensive quantities. In particular, the stock of the Eulerian field integrates to the independently defined tile energy record. -/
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

variable (i : I) (B : Rect) (t₀ t₁ : ℝ)

def oneTest : Test4 := ⟨fun _ => 1,contDiff_const⟩
def area (B : Rect) := (B.y₁-B.y₀)*(B.z₁-B.z₀)

theorem constant_section (d : ℝ) :
    BuriedWeak.across B (fun _ => d) = area B*d := by
  simp only [BuriedWeak.across,intervalIntegral.integral_const,smul_eq_mul,area,mul_assoc]

theorem constant_weight (t X : ℝ) : sectionWeight oneTest B t X = area B := by
  simp only [sectionWeight,oneTest,constant_section,mul_one]

theorem constant_direction (v e : Event) : partialAt oneTest v e = 0 := by
  simp [partialAt,oneTest]

theorem constant_end (m : Kind) : throughEnds P i m oneTest B T ξ t₀ t₁ = 0 := by
  simp only [throughEnds,endFlux,oneTest,sub_self]

theorem constant_sides (m : Kind) : sides P T ξ i m oneTest B t₀ t₁ = 0 := by
  rw [sides_3D]
  simp [yJump,zJump,oneTest]

theorem constant_transport (m : Kind) (hc : Continuous P.b) :
    transported4 P T ξ i m oneTest B t₀ t₁ = 0 := by
  rw [transport_formula T ξ i m oneTest B hc]
  unfold currentTerm
  simp [constant_direction,across_zero]

theorem constant_value (t X : ℝ) (w : Buried.Field) (x : ℝ) :
    inventory P i .internal oneTest B t X w x = area B*(j i*w.p+P.L i) := by
  unfold inventory density4 flux
  simp only [trace_time,oneTest,mul_one]
  norm_num [FrontHeat.U,g,value,state,constant_section]

theorem constant_track (a : Range) (p c r : ℝ) :
    track P oneTest B t₀ t₁ a p c r = (t₁-t₀)*area B := by
  simp only [track,oneTest,constant_section,mul_one,intervalIntegral.integral_const,smul_eq_mul]

theorem constant_singular (κ : ℝ → ℝ) :
    singular P oneTest B T ξ t₀ t₁ κ =
      2*(t₁-t₀)*area B * ∑ k : Index T, κ (T.points.get k) := by
  unfold singular pairTrack
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [constant_track,constant_track]
  ring

theorem constant_stock_tile (h : Admits a p) (c t z : ℝ) :
    foldPair P h c (block P.D (inventory P i .internal oneTest B) t) =
    area B * energyStore h P.D P.b z P.α P.L P.hL i t := by
  rw [stored]
  simp only [foldPair,foldHalf,block,constant_value,intervalIntegral.integral_const,
    smul_eq_mul,middle,inlet,buffer,ambient,quiet,shock,contact,movingEdge,fixed]
  have he := (inside h t).2
  linear_combination 2*area B*j i*he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.constant_section
#print axioms Kasumi.BuriedWeak.constant_weight
#print axioms Kasumi.BuriedWeak.constant_direction
#print axioms Kasumi.BuriedWeak.constant_end
#print axioms Kasumi.BuriedWeak.constant_sides
#print axioms Kasumi.BuriedWeak.constant_transport
#print axioms Kasumi.BuriedWeak.constant_value
#print axioms Kasumi.BuriedWeak.constant_track
#print axioms Kasumi.BuriedWeak.constant_singular
#print axioms Kasumi.BuriedWeak.constant_stock_tile
