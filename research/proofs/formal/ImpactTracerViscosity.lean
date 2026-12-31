import ImpactTracerConstituents

/-! Local identification of the two viscous heating densities from
the actual constituents. The solid bears its compressed density.
The liquid experiences shear heating only outside the release fan. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def viscousHeating (M : Mixture Bool) (i s : Bool) (z : X) :=
  if (M.phase i).solid = s then viscosity (M.phase i) z else 0

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

theorem reference_viscosity (h : S.Oriented) (hz : z ∈ w.box) :
    viscosity (w.field z) z = 0 := by
  obtain ⟨_,_,hl,hr,ha,hb⟩ := Window.ends w
  rw [Window.field]
  split
  · rename_i ht
    split
    · simp only [Window.before,Row.atPoint]
      split
      · split
        · exact ((S.gas.before_smooth S.gasSignal 0 0 S.gas_signal).interior z).loss
        exact ((S.gas.incoming_smooth S.f 0 0 S.smooth_f).interior z).loss
      split
      · exact ((S.water.incoming_smooth S.g 0 0 S.smooth_g).interior z).loss
      exact ((solid_smooth S.solid S.solid.speed).interior z).loss
    rename_i hp
    refine (row_interior w.during_valid (not_le.mp hp) ?_).loss
    rw [hl,hr]
    exact ⟨⟨(not_le.mp hp).le,ht⟩,hz.2⟩
  rename_i ht
  refine (row_interior (w.after_valid h) (not_le.mp ht) ?_).loss
  rw [ha,hb]
  exact ⟨⟨(not_le.mp ht).le,hz.1.2⟩,hz.2⟩

theorem phase_viscosity_mass (h : S.Oriented) (hz : z ∈ w.box) :
    viscousHeating (pair d w b z) i false z = shearingMass d w b i z * fluidRate d ∧
    viscousHeating (pair d w b z) i true z = materialMass d w b i .solid 0 z * solidRate d := by
  have hk := classification d w b i z hz
  simp only [viscousHeating,field_phase,shearingMass,materialMass]
  cases hm : S.material z with
  | gas =>
    rw [kind,hm] at hk
    simp [hk,reference_viscosity w z h hz]
  | solid =>
    rw [body d w b i z hz hm]
    simp only [plate_loss]
    simp [plate,mass]
  | liquid =>
    rw [kind,hm] at hk
    rcases hk with ⟨a,u,_,he⟩|⟨he,_,_⟩
    · rw [he,wet_loss]
      simp [wet,mass,(mul_pos d.viscosity a.density).ne']
    rw [he,Release.viscous]
    simp [Release.branch,Fan.body]

theorem heat_per_stream (h : S.Oriented) (hz : z ∈ w.box) :
    phaseHeating (pair d w b z) i z = materialMass d w b i .liquid 0 z * relative d w b z ^ 2 ∧
    viscousHeating (pair d w b z) i false z = shearingMass d w b i z * fluidRate d ∧
    viscousHeating (pair d w b z) i true z = materialMass d w b i .solid 0 z * solidRate d :=
  ⟨phase_drag_mass d w b i z hz, phase_viscosity_mass d w b i z h hz⟩

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.reference_viscosity
#print axioms Kasumi.Impact.Solution.phase_viscosity_mass
#print axioms Kasumi.Impact.Solution.heat_per_stream
