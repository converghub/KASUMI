import material_measurements
import material_attain

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open MeasureTheory

/-- The two signed half-cell samples have the recorded mean energy
and a smaller squared error than the worst compatible field. -/
theorem sample_pair :
    testEnergy (1/8) = 14609281/18432 ∧ testEnergy (-1/8) = 14609281/18432 ∧
    (1/4:ℝ)^2 + 80/3*(1/8)^2 = 23/48 ∧
    (8833/18432:ℝ) - 23/48 = 1/18432 := by
  norm_num [test_energy]

def SameData (c : Cell) : Prop :=
  IsProbabilityMeasure c.μ ∧ c.ρ = 2 ∧ c.k = 2/3 ∧ c.p = 1 ∧
  c.F = testGradient ∧ c.j = 2 ∧ c.v = 0 ∧ CellDomain c ∧
  CellMoment c.μ (cellEnergy c) (14609281/18432) ∧
  (∀ i, CellMoment c.μ (fun x => c.w x i) 0) ∧
  (∀ i l, CellMoment c.μ (fun x => c.G x i l) (testGradient i l)) ∧
  CellMoment c.μ (fun x => (c.r x)^3) 8

theorem indistinguishable {μ : Measure Vec} [IsProbabilityMeasure μ] {s : Set Vec}
    (hs : MeasurableSet s) (hm : μ.real s = 1/2) :
    ∃ c : Cell, c.μ = μ ∧ SameData c ∧ CellMoment c.μ (cellError c) (8833/18432) := by
  obtain ⟨ha,hb⟩ := half_sign hs hm
  have hj : (2:ℝ)^3 = jac testGradient := by norm_num [testGradient,axial_jac]
  have he : quartic (2/3) 1 testGradient 2 + 8833/18432 = 14609281/18432 := by
    norm_num [quartic,excess,testGradient,axial_norm]
  obtain ⟨h,he',hw,hG,hJ,_,hc⟩ :=
    cell_attainment (by norm_num) hj (by norm_num : (0:ℝ) ≤ 2/3)
      zero_le_one (by norm_num : (0:ℝ) ≤ 8833/18432) ha hb
  rw [he] at he'
  rw [show (2:ℝ)^3 = 8 by norm_num] at hJ
  exact ⟨_,rfl,⟨inferInstanceAs (IsProbabilityMeasure μ),rfl,rfl,rfl,rfl,rfl,rfl,
    h,he',hw,hG,hJ⟩,hc⟩

theorem observed_bound {c : Cell} (h : SameData c) :
    (∫ x, cellError c x ∂c.μ) ≤ 8833/18432 := by
  obtain ⟨hm,hd,hk,hp,hf,hj,hv,ha,he,hw,hG,hJ⟩ := h
  have hzero : (0:Vec) = ![0,0,0] := by funext i; fin_cases i <;> rfl
  rw [hzero] at hv
  refine measured_0 (by simp) hd hk hp hf hj hv ha he.1 he.2.le ?_ hG hJ
  intro i
  rw [← hzero]
  exact hw i

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.sample_pair
#print axioms Kasumi.FreeBoundary.Material.indistinguishable
#print axioms Kasumi.FreeBoundary.Material.observed_bound
