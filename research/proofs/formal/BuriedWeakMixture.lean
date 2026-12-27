import BuriedWeakDensity

/-! The independently defined mixture records equal the unit-test contributions of the actual three-dimensional weak balance, multiplied by the cross-sectional area. -/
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

def totalStock (t : ℝ) := ∑ i, stock P T ξ i .internal oneTest B t
def totalShock := ∑ i, singular P oneTest B T ξ t₀ t₁ (irreversible i)
def totalDrag := ∑ i, bulkDrag P T ξ i oneTest B t₀ t₁
def totalRev := ∑ i, (bulkWork P T ξ i oneTest B t₀ t₁ +
  singular P oneTest B T ξ t₀ t₁ (reversible P.L i))

theorem includes (ht : t ∈ times a) : Icc 0 t ⊆ times a :=
  fun _ h => ⟨h.1,h.2.trans ht.2⟩

theorem unit_shock_tile (p : ℝ) : (∑ i, irreversible i p) = 2*rate p := by
  norm_num [irreversible,j,Fin.sum_univ_three]
  ring

theorem unit_rev_tile (p : ℝ) :
    (∑ i, reversible P.L i p) = 2*(p+1)-(∑ i, P.L i)-2*rate p := by
  norm_num [reversible,irreversible,j,Fin.sum_univ_three]
  ring

theorem phase_sum (κ : I → ℝ → ℝ) :
    (∑ i, singular P oneTest B T ξ t₀ t₁ (κ i)) =
      2*(t₁-t₀)*area B*∑ k : Index T, ∑ i, κ i (T.points.get k) := by
  simp only [constant_singular,←Finset.mul_sum]
  rw [Finset.sum_comm]

variable (ht : t ∈ times a) (z : ℝ)
include ht

theorem record_stock (hc : Continuous P.b) :
    totalStock P T ξ B t =
      area B*∑ i, readEnergy P.D P.b z P.α P.L P.hL i T t := by
  simp only [totalStock,unit_stock P T ξ _ B ht hc z,Finset.mul_sum]

theorem record_heat : totalShock P T ξ B 0 t =
    area B*readShock P.D P.b z P.α P.L P.hL T t := by
  rw [totalShock,phase_sum,shock_sum _ _ _ _ _ _ _ _ ht,←flat_sum]
  simp only [unit_shock_tile,←Finset.mul_sum]
  ring

theorem record_drag : totalDrag P T ξ B 0 t = area B*readDrag P.D P.b z P.α T t := by
  rw [drag_sum _ _ _ _ _ _ ht]
  simp only [totalDrag,unit_drag P T ξ _ B ht.1 (includes ht)]
  norm_num [Fin.sum_univ_three,j]
  ring

theorem record_work : totalRev P T ξ B 0 t =
    area B*readWork P.D P.b z P.α P.L P.hL T t := by
  rw [totalRev,Finset.sum_add_distrib,phase_sum,work_sum _ _ _ _ _ _ _ _ ht,←flat_sum,
    ←flat_sum]
  simp only [unit_work P T ξ _ B ht.1 (includes ht),unit_rev_tile,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Index,Fintype.card_fin,nsmul_eq_mul,one_mul]
  norm_num [Fin.sum_univ_three,j]
  ring

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.includes
#print axioms Kasumi.BuriedWeak.unit_shock_tile
#print axioms Kasumi.BuriedWeak.unit_rev_tile
#print axioms Kasumi.BuriedWeak.phase_sum
#print axioms Kasumi.BuriedWeak.record_stock
#print axioms Kasumi.BuriedWeak.record_heat
#print axioms Kasumi.BuriedWeak.record_drag
#print axioms Kasumi.BuriedWeak.record_work
