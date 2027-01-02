import medium_wave_volume

/-! Transmission of a shear profile at a constant-speed plane.
U and r are constant on spacetime in this construction. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material MeasureTheory Set
open NormalTrace (j u localState)

structure Transmission (U r : ℝ) (hr : 0 < r) (F : Profile) : Prop where
  incident : ∀ k, ClassicalBalance (incidentField U r F) k
  transmitted : ∀ k, ClassicalBalance (transmittedField U r hr F) k
  interface : Interface (U-mach r) r (incidentField U r F) (transmittedField U r hr F)
  weak : ∀ k, WeakSection (U-mach r) (incidentField U r F) (transmittedField U r hr F) k
    (source k (U-mach r) (incidentField U r F) (transmittedField U r hr F))
  volume : ∀ k, WeakVolume (U-mach r) (incidentField U r F) (transmittedField U r hr F) k
    (source k (U-mach r) (incidentField U r F) (transmittedField U r hr F))
  transverseL : ∀ k, WeakTransverse (incidentField U r F) k
  transverseR : ∀ k, WeakTransverse (transmittedField U r hr F) k
  ratio : 1 < compression r ∧ compression r < 3
  curl : ∀ t y z,
    let x := (U-mach r)*t
    vorticityZ (incidentField U r F) t x y z =
      deriv (fun ξ => F (ξ,z)) (-(mach r*t)) ∧
    vorticityZ (transmittedField U r hr F) t x y z =
      compression r * vorticityZ (incidentField U r F) t x y z

theorem transmission (U : ℝ) {r : ℝ} (hr : 0 < r) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Transmission U r hr F where
  incident k := classical _ k (inlet_flux U 0 0 r) hF
  transmitted k := classical _ k (receiver_flux U 0 0 hr.le) hF
  interface := face_balance U hr F
  weak := weak_balance U hr hF
  volume k := spacetime_balance k U hr hF
  transverseL k := transverse _ k _ _ _
  transverseR k := transverse _ k _ _ _
  ratio := compression_range hr
  curl := vorticity_jump U hr hF

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.transmission
