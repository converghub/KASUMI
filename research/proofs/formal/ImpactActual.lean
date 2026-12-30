import ImpactEight
import ImpactLimit
import ImpactReleaseLaw
import ImpactSecond
import ImpactField

/-! The same Eulerian state feeds local dynamics, measured currents,
the five physical heating measures and the entropy law. The field is
selected by the computed solution of the second Riemann problem. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

def field := if S.water.delta S.load < 0 then Release.field d w else Film.field d w
def pair := if S.water.delta S.load < 0 then Release.fieldPair d w else Film.fieldPair d w

theorem field_phase : (pair d w b z).phase i = field d w b i z := by
  unfold pair field
  split
  · exact Release.field_phase d w b i z
  exact Film.field_phase d w b i z

theorem observation : sample (record d w) b i z = mask (field d w b i z) := by
  simp only [sample,record,terminalRow,field,erase_point]
  split_ifs <;> simp_all only [Release.field,Film.field,erase_point,ite_true,ite_false,
    if_neg,if_pos]

theorem all_currents (j : Channel) :
    j.flow (sample (record d w) b i z) = j.flow (field d w b i z) := by
  rw [observation,channel_mask]

theorem local_solution (h : S.Oriented) (hz : z ∈ w.box) :
    System (pair d w b z) z ∧ 0 < (field d w b i z).ρ z := by
  rw [←field_phase]
  suffices hs : System (pair d w b z) z from ⟨hs,(hs.eqs i).density⟩
  unfold pair
  split
  · exact Release.field_system d w b z h (by assumption) hz
  exact Film.field_system d w b z h (le_of_not_gt (by assumption)) hz

variable (φ : Bool → Scalar)

def pairing (j : Channel) : Scalar :=
  fun p => four fun r l => work (φ r) (fun k y => j.flow (field d w r l y) k y) p

def entropy : Scalar :=
  fun p => four fun r l => work (φ r)
    (fun k y => (Second.value d S r (S.material y) (field d w r l y) k y).1) p

def tested (F : Mixture Bool → Scalar) : Scalar :=
  fun p => both fun r => φ r p * F (pair d w r p) p

def compression : Scalar :=
  fun p => four fun r l => φ r p * reversible (field d w r l p) p

def surface := if S.water.delta S.load < 0 then
  Release.frontWork d w φ else Film.frontWork d w φ

def slip := if S.water.delta S.load < 0 then
  Release.throughout w (fun a e => slipLoss d a e φ)
    else timeline w (fun a e => slipLoss d a e φ)

def heating : Fin 5 → ℝ :=
  ![2 * both (fun r => w.heat (φ r)),
    ∫ p in w.box, tested d w φ drag p,
    ∫ p in w.box, tested d w φ (fun m => loss m false) p,
    ∫ p in w.box, tested d w φ (fun m => loss m true) p,
    slip d w φ]

def production := if S.water.delta S.load < 0 then
  Release.Second.entries d w φ else Second.entries d w φ

theorem heating_eq :
    heating d w φ = if S.water.delta S.load < 0 then
      Release.fieldHeats d w φ else Film.fieldHeats d w φ := by
  unfold heating tested slip pair
  split <;> rfl

theorem totals (h : S.Oriented) : heating d w ones = Balance.heats (ledger d w) := by
  rw [heating_eq,ledger]
  split
  · exact Release.field_totals d w h (by assumption)
  exact Film.field_totals d w h (le_of_not_gt (by assumption))

theorem balance (h : S.Oriented) (j : Channel)
    (hp : ∀ r, ContDiff ℝ 1 (φ r)) (hc : Joined φ) (hs : OuterZero w φ) :
    IntegrableOn (pairing d w φ j) w.box volume ∧
    (∫ p in w.box, pairing d w φ j p) +
      j.weight * ((∫ p in w.box, compression d w φ p) + surface d w φ +
        ∑ l, heating d w φ l) = 0 := by
  rw [heating_eq]
  unfold surface compression pairing field
  split
  · rename_i hn
    exact ⟨(Release.pairing_integral d w j φ h hn hp).1,
      Release.measured_balance d w j φ h hn hp hc hs⟩
  rename_i hn
  exact ⟨(Film.pairing_integral d w j φ h (le_of_not_gt hn) hp).1,
    Film.measured_balance d w j φ h (le_of_not_gt hn) hp hc hs⟩

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.field_phase
#print axioms Kasumi.Impact.Solution.observation
#print axioms Kasumi.Impact.Solution.all_currents
#print axioms Kasumi.Impact.Solution.local_solution
#print axioms Kasumi.Impact.Solution.heating_eq
#print axioms Kasumi.Impact.Solution.totals
#print axioms Kasumi.Impact.Solution.balance
