import PressureWorkPeak

/-! Every threshold certificate supported by a single bounded line or two opposing lines is valid. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {I : Type*} (s : Finset I) (a m : Vec I) (T : ℝ)
def cutsCover := ∀ y ∈ Domain, ∃ i ∈ s, a i+m i*y ≤ T
def singleCap (i : I) := max (a i) (a i+m i)
def pairCap (i j : I) := (m i*a j-m j*a i)/(m i-m j)
def crossing (i : I) := (T-a i)/m i
def fromOne := ∃ i ∈ s, singleCap a m i ≤ T
def fromPair := ∃ i ∈ s, ∃ j ∈ s, 0 < m i ∧ m j < 0 ∧ pairCap a m i j ≤ T

variable {s a m T}

theorem single_cover (h : fromOne s a m T) : cutsCover s a m T := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hc
  intro y hy
  refine ⟨i,hi,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_left h₁ hy.1]

theorem pair_cover (h : fromPair s a m T) : cutsCover s a m T := by
  obtain ⟨i,hi,j,hj,hp,hn,hc⟩ := h
  rw [pairCap,div_le_iff₀ (sub_pos.mpr (hn.trans hp))] at hc
  intro y _
  rcases le_or_gt (a i+m i*y) T with he|he
  · exact ⟨i,hi,he⟩
  refine ⟨j,hj,?_⟩
  have hh := mul_le_mul_of_nonpos_left he.le hn.le
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,hc]

theorem hits_right (a m : Vec I) (T : ℝ) {i : I} (hp : 0 < m i) (y : ℝ) :
    a i+m i*y ≤ T ↔ y ≤ crossing a m T i := by
  rw [crossing,le_div_iff₀ hp,mul_comm y]
  exact (le_sub_iff_add_le').symm

theorem hits_left (a m : Vec I) (T : ℝ) {i : I} (hn : m i < 0) (y : ℝ) :
    a i+m i*y ≤ T ↔ crossing a m T i ≤ y := by
  rw [crossing,div_le_iff_of_neg hn,mul_comm y]
  exact (le_sub_iff_add_le').symm

theorem pair_at_crossing (a m : Vec I) (T : ℝ) {i j : I} (hp : 0 < m i) (hn : m j < 0)
    (he : crossing a m T j ≤ crossing a m T i) : pairCap a m i j ≤ T := by
  have hh := (hits_left a m T hn _).mpr he
  have ht : m i*crossing a m T i=T-a i := mul_div_cancel₀ _ hp.ne'
  rw [pairCap,div_le_iff₀ (sub_pos.mpr (hn.trans hp))]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,congrArg (fun q => m j*q) ht]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.single_cover
#print axioms Kasumi.PressureWork.pair_cover
#print axioms Kasumi.PressureWork.hits_right
#print axioms Kasumi.PressureWork.hits_left
#print axioms Kasumi.PressureWork.pair_at_crossing
