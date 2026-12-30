import ImpactRailRig
import ImpactInterfaceSlide

/-! With a common normal pointing into the solid the entropy supply is
the right minus the left heat flux divided by the respective temperatures.
Mechanical balance fixes only the difference of the heat fluxes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled PhaseAffine

variable {qL qR θL θR s : ℝ}

theorem flux_entropy_iff (hl : 0 < θL) (hr : 0 < θR) (hs : qR - qL = s) :
    0 ≤ qR / θR - qL / θL ↔ qL * (θR - θL) ≤ s * θL := by
  rw [sub_nonneg,div_le_div_iff₀ hl hr,←hs]
  constructor <;> intro h <;> linarith only [h]

theorem flux_entropy_strict (hl : 0 < θL) (hr : 0 < θR) (hs : qR - qL = s) :
    0 < qR / θR - qL / θL ↔ qL * (θR - θL) < s * θL := by
  rw [sub_pos,div_lt_div_iff₀ hl hr,←hs]
  constructor <;> intro h <;> linarith only [h]

/-- At perfect thermal contact the through flux can have either sign. -/
theorem perfect_contact (hl : 0 < θL) (he : θR = θL) (hs : qR - qL = s) (hp : 0 < s) :
    qR / θR - qL / θL = s / θL ∧ 0 < qR / θR - qL / θL := by
  rw [he,←sub_div,hs]
  exact ⟨rfl,div_pos hp hl⟩

theorem contact_entropy_iff {L R : Body} {x : X} {F : Contact.Face}
    (h : Contact.Law F) (l : Seam.state L x = F.L) (r : Seam.state R x = F.R)
    (hl : 0 < L.θ x) (hr : 0 < R.θ x) :
    0 ≤ Interface.entropyFlux R x F.n - Interface.entropyFlux L x F.n ↔
      dot F.n (L.q x) * (R.θ x - L.θ x) ≤ Contact.slip F * L.θ x := by
  have hs := (Contact.balance h).1
  rw [Contact.source,←l,←r] at hs
  exact flux_entropy_iff hl hr hs

variable (r : Rig) (i j : Bool) (x : X)

def slipEntropy :=
  Interface.entropyFlux ((layers r true j).phase i) x transverse -
    Interface.entropyFlux ((layers r false j).phase i) x transverse

theorem slip_heat_jump (hy : x 2 = 1) :
    ((layers r true j).phase i).q x 1 - ((layers r false j).phase i).q x 1 =
      frictionHeat r j := by
  change (phase r true j).ρ * exported r.d true i x - _ = _
  rw [phase_density,←phase_density r false,←lip_heat r false]
  exact slip_jump r.d (phase r false j) (speed r j) (stretchJ r j) i x hy

theorem slip_contact (hy : x 2 = 1) (γ : ℝ) (hγ : 0 ≤ γ) :
    Contact.Law (seam ((layers r false j).phase i) ((layers r true j).phase i) x
      (friction r.d (phase r false j)) γ) := by
  have ht := transverse_force r.d (phase r true j) (speed r j) (stretchJ r j) true i x
  rw [stressYZ,phase_density,←phase_density r false,phase_pressure,←phase_pressure r false] at ht
  have hv : ((layers r true j).phase i).v x 2 - ((layers r false j).phase i).v x 2 =
      r.d.V := slip_velocity r.d (phase r false j) (speed r j) (stretchJ r j) i x
  refine contact (friction_pos r.d (phase r false j)).le hγ (phase r false j).density
    (phase r true j).density rfl rfl
    (transverse_force r.d (phase r false j) (speed r j) (stretchJ r j) false i x)
    ht ?_ ?_ ?_
  · simp [layers,pair,body,axial]
  · rw [hv,friction,div_mul_cancel₀ _ r.d.slip.ne',stressYZ,rate,hy,mul_one]
  rw [hv,slip_heat_jump r i j x hy,←lip_heat r false,stressYZ,rate,hy,mul_one]
  rfl

theorem slip_warm (b : Bool) (hy : x 2 = 1) : 0 < ((layers r b j).phase i).θ x :=
  regular_temperature r.d (phase r b j) (speed r j) (stretchJ r j) b i x
    (hy.trans_lt one_lt_two)

theorem slip_entropy_iff (hy : x 2 = 1) :
    let L := (layers r false j).phase i
    let R := (layers r true j).phase i
    0 ≤ slipEntropy r i j x ↔ L.q x 1 * (R.θ x - L.θ x) ≤ frictionHeat r j * L.θ x := by
  simp only [slipEntropy,Interface.entropyFlux,component]
  exact flux_entropy_iff (slip_warm r i j x false hy) (slip_warm r i j x true hy)
    (slip_heat_jump r i j x hy)

theorem slip_entropy_strict (hy : x 2 = 1) :
    let L := (layers r false j).phase i
    let R := (layers r true j).phase i
    0 < slipEntropy r i j x ↔ L.q x 1 * (R.θ x - L.θ x) < frictionHeat r j * L.θ x := by
  simp only [slipEntropy,Interface.entropyFlux,component]
  exact flux_entropy_strict (slip_warm r i j x false hy) (slip_warm r i j x true hy)
    (slip_heat_jump r i j x hy)

theorem slip_entropy_equal (hy : x 2 = 1)
    (he : temperature (phase r true j) = temperature (phase r false j)) :
    slipEntropy r i j x = frictionHeat r j / ((layers r false j).phase i).θ x ∧
      0 < slipEntropy r i j x := by
  have ht : ((layers r true j).phase i).θ x = ((layers r false j).phase i).θ x :=
    congrArg (fun t => t * factor i x) he
  simp only [slipEntropy,Interface.entropyFlux,component]
  exact perfect_contact (slip_warm r i j x false hy) ht (slip_heat_jump r i j x hy)
    (friction_pos_layer r j)

theorem upstream_slip_entropy (hy : x 2 = 1) : 0 < slipEntropy r i false x :=
  (slip_entropy_equal r i false x hy ((r.fits true).warm.trans (r.fits false).warm.symm)).2

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.flux_entropy_iff
#print axioms Kasumi.Impact.Atlas.Rail.flux_entropy_strict
#print axioms Kasumi.Impact.Atlas.Rail.perfect_contact
#print axioms Kasumi.Impact.Atlas.Rail.contact_entropy_iff
#print axioms Kasumi.Impact.Atlas.Rail.slip_heat_jump
#print axioms Kasumi.Impact.Atlas.Rail.slip_contact
#print axioms Kasumi.Impact.Atlas.Rail.slip_warm
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_iff
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_strict
#print axioms Kasumi.Impact.Atlas.Rail.slip_entropy_equal
#print axioms Kasumi.Impact.Atlas.Rail.upstream_slip_entropy
