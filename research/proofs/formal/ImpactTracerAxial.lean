import ImpactTracerProduct

/-! The density and dynamic viscosity on every selected branch
depend only on the normal coordinate and time. No analogous
uniformity of the temperature or tangential velocity is assumed. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def UniformRates : Row → Prop
  | .cell _ _ B => AxialDensity B.ρ ∧ AxialDensity B.μ
  | .join L R _ _ => UniformRates L ∧ UniformRates R

theorem axial_point {R : Row} (h : UniformRates R) (z p : X)
    (ht : z 0 = p 0) (hx : z 1 = p 1) :
    (R.atPoint z).ρ z = (R.atPoint p).ρ p ∧ (R.atPoint z).μ z = (R.atPoint p).μ p := by
  induction R with
  | cell => exact ⟨h.1 _ _ ht hx,h.2 _ _ ht hx⟩
  | join L R c q hl hr =>
    simp only [Row.atPoint,ht,hx]
    split
    · exact hl h.1
    exact hr h.2

theorem axial_fan (a : Fluid) (u x t : ℝ) :
    AxialDensity (fun z => Fan.rho a u (Fan.xi x t z)) := by
  intro z p ht hx
  simp only [Fan.xi,ht,hx]

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem uniform_gas : UniformRates w.gas := by
  unfold Window.gas Incident.track
  split
  · exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  refine ⟨⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,?_⟩,
    ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  unfold Incident.middle
  split
  · exact ⟨axial_fan _ _ _ _,fun _ _ _ _ => rfl⟩
  exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem uniform_waiting : UniformRates (sheet d b i (waiting w)) := by
  exact ⟨⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩,
    ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩⟩

theorem uniform_crossing : UniformRates (sheet d b i (crossing w)) := by
  exact ⟨⟨uniform_gas w,
    ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩⟩,
    ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩

theorem uniform_last : UniformRates (lastRow d w b i) := by
  have hm : UniformRates (sheet d b i (moving w)) :=
    ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  rw [lastRow]
  split
  · exact ⟨⟨⟨uniform_gas w,⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩,
      ⟨axial_fan _ _ _ _,fun _ _ _ _ => rfl⟩⟩,
      ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,hm⟩⟩
  refine ⟨⟨uniform_gas w,?_⟩,hm⟩
  rw [returnFlow]
  split
  · exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  exact ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩⟩

theorem uniform_field (z p : X) (ht : z 0 = p 0) (hx : z 1 = p 1) :
    (field d w b i z).ρ z = (field d w b i p).ρ p ∧
    (field d w b i z).μ z = (field d w b i p).μ p := by
  have he (y : X) : field d w b i y = if y 0 ≤ S.arrive then
      if y 0 ≤ 0 then (sheet d b i (waiting w)).atPoint y else (sheet d b i (crossing w)).atPoint y
      else (lastRow d w b i).atPoint y := by
    unfold field lastRow
    split <;> rfl
  simp only [he,ht]
  split
  · split
    · exact axial_point (uniform_waiting d w b i) z p ht hx
    exact axial_point (uniform_crossing d w b i) z p ht hx
  exact axial_point (uniform_last d w b i) z p ht hx

theorem uniform_mass (m : Matter) : AxialDensity (materialMass d w b i m 0) := by
  intro z p ht hx
  simp only [materialMass,mass,Fin.cases_zero,Stack.material,ht,hx,(uniform_field d w b i z p ht hx).1]

theorem uniform_shear : AxialDensity (shearingMass d w b i) := by
  intro z p ht hx
  rw [shearingMass,shearingMass,(uniform_field d w b i z p ht hx).2,
    uniform_mass d w b i _ z p ht hx]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.axial_point
#print axioms Kasumi.Impact.Solution.axial_fan
#print axioms Kasumi.Impact.Solution.uniform_gas
#print axioms Kasumi.Impact.Solution.uniform_waiting
#print axioms Kasumi.Impact.Solution.uniform_crossing
#print axioms Kasumi.Impact.Solution.uniform_last
#print axioms Kasumi.Impact.Solution.uniform_field
#print axioms Kasumi.Impact.Solution.uniform_mass
#print axioms Kasumi.Impact.Solution.uniform_shear
