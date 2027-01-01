import material_budget
import material_layer

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open MeasureTheory

/-- Measurements from a unit cell. Either sign of the unresolved
fluctuation gives the same integrated energy. -/
def testGradient := axial 8 1 0
def testEnergy (s : ℝ) := (2*s)^2 + quartic (2/3) 1 (axial 8 1 s) 2

theorem test_energy (s : ℝ) :
    testEnergy s = 6337/8 + (2*s)^2 + 80/3*s^2 + 2/9*s^4 := by
  unfold testEnergy quartic excess
  rw [axial_norm]
  ring

theorem test_coefficients {c : Cell} (hm : c.μ.real univ = 1) (hd : c.ρ = 2)
    (hk : c.k = 2/3) (hp : c.p = 1) (hf : c.F = testGradient) (hj : c.j = 2)
    (hv : c.v = 0) :
    cellObservation c 0 testGradient 8 = 6337/8 ∧
    (c.k*(2*contract c.F c.F/3 - c.j^2)) = 80/3 := by
  unfold cellObservation cellBase quarticLinear quartic excess
  rw [hm,hd,hk,hp,hf,hj,hv,testGradient,axial_norm]
  norm_num [rowPair,contract]

theorem moment_example {c : Cell} [IsFiniteMeasure c.μ]
    (hm : c.μ.real univ = 1) (hd : c.ρ = 2) (hk : c.k = 2/3) (hp : c.p = 1)
    (hf : c.F = testGradient) (hj : c.j = 2) (hv : c.v = 0)
    (h : CellDomain c) (he : Integrable (cellEnergy c) c.μ)
    (hu : (∫ x, cellEnergy c x ∂c.μ) ≤ testEnergy (1/8))
    (hw : ∀ i, CellMoment c.μ (fun x => c.w x i) 0)
    (hG : ∀ i l, CellMoment c.μ (fun x => c.G x i l) (testGradient i l))
    (hJ : CellMoment c.μ (fun x => (c.r x)^3) 8) :
    (∫ x, cellError c x ∂c.μ) ≤ 8833/18432 := by
  have hb := cell_bound_from_moments (W := 0) (A := testGradient) h he hu hw hG hJ
  rw [(test_coefficients hm hd hk hp hf hj hv).1,test_energy] at hb
  exact hb.trans_eq (by norm_num)

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.test_energy
#print axioms Kasumi.FreeBoundary.Material.test_coefficients
#print axioms Kasumi.FreeBoundary.Material.moment_example
