import ImpactReinforcedSpectrum

/-! The chosen volume response commutes with an independent change
of caloric chart that fixes the local germs. The assigned shock heat
may depend on that chart. The same response formulas and stability
certificates hold without reference to its values between the traces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Interface (Caloric)
open Interface.Germ (Agrees rankEnergy)

theorem shifted_germ {u v : Caloric} {τ s : ℝ} (h : Agrees u v τ s) (f : ℝ → ℝ) :
    Agrees (correctedChart u f) (correctedChart v f) τ s := by
  filter_upwards [h] with p hp
  exact congrArg (· + f p.1) hp

variable {r : Rig} {S : Material} {f : ℝ → ℝ} {Q : Bool → ℝ} {m : ℝ}
  {j i : Bool} {x : X} {u : Caloric}

theorem compatible_reading (S : Material) (f : ℝ → ℝ) (hx : x ∈ Rail.domain r.d)
    (hu : Agrees (referenceAt r j i x hx) u (site r j) (label r i x j))
    (a b : Vec) (c : ℝ) :
    secondVariation (twinBody r S j i) x r.o.ρ (correctedChart u f) (label r i x j) a b c =
      reading r j i S f x hx a b c := by
  have he : r.o.ρ⁻¹ * jac ((twinBody r S j i).F x) = site r j := by
    change r.o.ρ⁻¹ * jac (Rail.tilt (Rail.stretchJ r j) (Rail.angle r.d x)) = _
    rw [Rail.tilt_jac,point_site]
  rw [←he] at hu
  exact Interface.Germ.rank_second (shifted_germ hu f) _ a b c

theorem compatible_data (ha : AxialData r S f Q m) (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2)
    (hu : Agrees (referenceAt r j i x hx) u (site r j) (label r i x j)) :
    let B := twinBody r S j i
    let s := label r i x j
    Elliptic B x r.o.ρ (correctedChart u f) s m ∧
      secondVariation B x r.o.ρ (correctedChart u f) s (axial 1) (axial 1) 0 = Q j := by
  refine ⟨fun a b c => ?_,(compatible_reading _ _ hx hu _ _ _).trans (ha.readings j i x hx hy)⟩
  exact (ha.stable j i x hx hy a b c).trans_eq (compatible_reading S f hx hu a b c).symm

theorem compatible_original {w : ℝ} (h : Twin r w S) (hx : x ∈ Rail.domain r.d)
    (hy : 1 ≤ x 2) (hu : Agrees (referenceAt r j i x hx) u (site r j) (label r i x j)) :
    Elliptic (twinBody r S j i) x r.o.ρ u (label r i x j) (mixedMargin r) :=
  twin_elliptic h hx hy j i hu

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.shifted_germ
#print axioms Kasumi.Impact.Atlas.Reinforced.compatible_reading
#print axioms Kasumi.Impact.Atlas.Reinforced.compatible_data
#print axioms Kasumi.Impact.Atlas.Reinforced.compatible_original
