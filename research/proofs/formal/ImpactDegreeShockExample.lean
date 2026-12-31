import ImpactDegreeExact
import ImpactCaseDouble

/-! A rational three-row experiment attains all eight bounds simultaneously. The imported certificate fixes the data and proves the exact window and the jump law. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

open Case9c0b0095c3065cb00e18

def lower := 81/2 + (-3)*Real.sqrt 2
def higher := 781/20 + (1/4)*Real.sqrt 185
def m := (1/4)*Real.sqrt 6

theorem m_eq : flux A l r = m := by
  change Real.sqrt ((Receipt.value 5 35 - Receipt.value 5 5) /
    (Receipt.value 5 85 - Receipt.value 5 5)) = _
  have he : (Receipt.value 5 35 - Receipt.value 5 5) /
    (Receipt.value 5 85 - Receipt.value 5 5) = 6/16 := by norm_num [Receipt.value]
  rw [he,m,Real.sqrt_div (by norm_num),show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]]
  ring

theorem lower_eq : (A r).U - Surd.energy hi = lower := by
  change Receipt.value 5 320 - (47+6*Real.sqrt (2:ℕ))/2 = _
  norm_num [Receipt.value,lower]
  ring

theorem higher_eq : (A r).U - Surd.energy lo = higher := by
  rw [show (A r).U = Receipt.value 5 320 by rfl]
  norm_num [Receipt.value,higher,Surd.energy,lo,Radical.lift]
  ring

theorem exact_degrees : Exact lower higher 2 4 ∧ Exact (m*lower) (m*higher) 4 8 := by
  have h1 : (-3:ℝ) ∈ base := by simpa using rat_mem base (-3)
  have h2 : (1/4:ℝ) ∈ base := by simpa using rat_mem base (1/4)
  have h3 : (81/2:ℝ) ∈ base := by simpa using rat_mem base (81/2)
  have h4 : (781/20:ℝ) ∈ base := by simpa using rat_mem base (781/20)
  have hs := independent_scale three h1 h2 h2 (by norm_num) (by norm_num) (by norm_num)
  exact realized h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs

theorem both_sharp :
    Sharp (Heat A l r eligible) lower higher ∧ Sharp (Rate A l r eligible) (m*lower) (m*higher) := by
  rw [←lower_eq,←higher_eq,←m_eq]
  exact ⟨sharp_heat exactWindow, sharp_rate shock exactWindow⟩

theorem best_mass (x y : ℝ) (hy : y ≤ Rad lower higher) :
    FitsRisk (Heat A l r eligible) x y ↔
      x = Mid lower higher ∧ y = Rad lower higher ∧ degree x = 4 ∧ degree y = 4 := by
  rw [unique_optimal both_sharp.1 hy]
  exact ⟨fun ⟨hx,he⟩ => ⟨hx,he,hx.symm ▸ exact_degrees.1.mid,he.symm ▸ exact_degrees.1.rad⟩,
    fun h => ⟨h.1,h.2.1⟩⟩

theorem best_area (x y : ℝ) (hy : y ≤ Rad (m*lower) (m*higher)) :
    FitsRisk (Rate A l r eligible) x y ↔
      x = Mid (m*lower) (m*higher) ∧ y = Rad (m*lower) (m*higher) ∧
      degree x = 8 ∧ degree y = 8 := by
  rw [unique_optimal both_sharp.2 hy]
  exact ⟨fun ⟨hx,he⟩ => ⟨hx,he,hx.symm ▸ exact_degrees.2.mid,he.symm ▸ exact_degrees.2.rad⟩,
    fun h => ⟨h.1,h.2.1⟩⟩

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.m_eq
#print axioms Kasumi.Impact.Envelope.Degree.lower_eq
#print axioms Kasumi.Impact.Envelope.Degree.higher_eq
#print axioms Kasumi.Impact.Envelope.Degree.exact_degrees
#print axioms Kasumi.Impact.Envelope.Degree.both_sharp
#print axioms Kasumi.Impact.Envelope.Degree.best_mass
#print axioms Kasumi.Impact.Envelope.Degree.best_area
