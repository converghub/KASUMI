import ImpactSources
import ImpactLip

/-! The whole transverse cross section. Only exposed faces occur in
the boundary term. Equal test traces at y = 0 suffice. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

def both (f : Bool → ℝ) := f false + f true
def four (f : Bool → Bool → ℝ) := both fun b => both (f b)

variable (d : Setup) (a e : ℝ) (j : Channel) (φ : Bool → Scalar) (T : Ribbon)

def sectionAt (t : ℝ) := four fun b i => (sheet d b i T).sectionAt j (φ b) t
def outside := four fun b i => exterior a e j (φ b) b (sheet d b i T)
def weak := four fun b i => (sheet d b i T).weak a e j (φ b)
def compression := four fun b i => (sheet d b i T).reversible a e (φ b)
def shock := four fun b i => (sheet d b i T).heat a e (φ b)
def dragLoss := 2 * both fun b => distributed a e T (fun z => φ b z * drift d (z 0)^2)
def liquidLoss := 2 * both fun b => distributed a e T (φ b) * fluidRate d
def solidLoss := 2 * both fun b => structural a e T (φ b) * solidRate d
def slipLoss := 4 * jointRate d * water (seamArea a e φ) T
def generated := shock d a e φ T + dragLoss d a e φ T + liquidLoss d a e φ T +
    solidLoss d a e φ T + slipLoss d a e φ T

variable {d a e φ T}

theorem exterior_identity (b i : Bool) :
    surplus a e j (φ b) (sheet d b i T) =
      (sheet d b i T).sectionAt j (φ b) e - (sheet d b i T).sectionAt j (φ b) a +
      exterior a e j (φ b) b (sheet d b i T) -
      sign b * inner a e j (φ b) b (sheet d b i T) - (sheet d b i T).weak a e j (φ b) -
      j.weight * ((sheet d b i T).reversible a e (φ b) + (sheet d b i T).heat a e (φ b)) := by
  rw [surplus,net,split_outward,waves]
  ring

theorem section_balance (h : Valid d a e T) (ha : a < e)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    weak d a e j φ T + j.weight * (compression d a e φ T + generated d a e φ T) =
      sectionAt d j φ T e - sectionAt d j φ T a + outside d a e j φ T := by
  have l := combined h ha false j (hp false)
  have r := combined h ha true j (hp true)
  have hf := inner_jump h false j hp hc
  have ht := inner_jump h true j hp hc
  rw [exterior_identity (φ := φ) j false false,exterior_identity (φ := φ) j false true] at l
  rw [exterior_identity (φ := φ) j true false,exterior_identity (φ := φ) j true true] at r
  simp only [sign,if_false,if_true,Bool.false_eq_true,dissipation] at l r
  unfold weak compression generated sectionAt outside shock dragLoss liquidLoss solidLoss slipLoss
  simp only [four,both]
  linear_combination -l - r - hf - ht

theorem constant_test (d : Setup) (a e : ℝ) (T : Ribbon) :
    weak d a e j (fun _ => 1) T = 0 := by
  simp [weak,four,both,Row.constant]

theorem sector_budget (h : Valid d a e T) (ha : a < e) :
    sectionAt d .caloric (fun _ => 1) T e - sectionAt d .caloric (fun _ => 1) T a +
      outside d a e .caloric (fun _ => 1) T - compression d a e (fun _ => 1) T =
      generated d a e (fun _ => 1) T := by
  have eqn := section_balance .caloric h ha (φ := fun _ => 1)
    (fun _ => contDiff_const) (fun _ => rfl)
  rw [constant_test,zero_add,Channel.weight,one_mul] at eqn
  linear_combination -eqn

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.exterior_identity
#print axioms Kasumi.Impact.Film.section_balance
#print axioms Kasumi.Impact.Film.constant_test
#print axioms Kasumi.Impact.Film.sector_budget
