import ImpactReinforcedProfile

/-! A second probe changes the normal stretch. The fixed-entropy
reading exceeds the volume stiffness after entropy relaxation by a
known, strictly positive amount. Both are independent of the stream,
position, shear, and elastic weight. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase tilt angle entropy stretchJ factor thermalEOS thermalSquare volumeModulus)
open Rail.Armour (form)
open CrystalStability (jacRate)
open Interface.Germ (rankEnergy)

variable (r : Rig) (j i : Bool)

def relaxed (z : ℝ) :=
  volumeModulus (phase r true j) (stretchJ r j) + z * (r.o.ρ⁻¹)^2

def relaxationGap := ((phase r true j).g.γ - 1) *
  volumeModulus (phase r true j) (stretchJ r j)

theorem gap_pos : 0 < relaxationGap r j :=
  mul_pos (sub_pos.mpr (phase r true j).g.exponent)
    (div_pos (mul_pos (phase r true j).P_pos (inv_pos.mpr (phase r true j).density))
      (sq_pos_of_pos (Rail.stretch_pos r j)))

def referenceAt (x : X) (hx : x ∈ Rail.domain r.d) :=
  thermalEOS (phase r true j).g (Rail.factor_pos i x hx.2.2)

def reading (S : Material) (f : ℝ → ℝ) (x : X) (hx : x ∈ Rail.domain r.d)
    (a b : Vec) (c : ℝ) :=
  let t := referenceAt r j i x hx
  secondVariation (twinBody r S j i) x r.o.ρ (correctedChart t f) (label r i x j) a b c

variable {r} {S : Material} {w z : ℝ} {f : ℝ → ℝ} {x : X}

theorem rank_formula (h : Twin r w S) (hf : SecondAt f (site r j) z)
    (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (a b : Vec) (c : ℝ) :
    let J := stretchJ r j
    let G := angle r.d x
    reading r j i S f x hx a b c =
      form w r.d.k (relaxed r j z) J G a b +
        thermalSquare (phase r true j) (factor i x) (jacRate (tilt J G) a b / J) c := by
  let t := reference r x hx hy j i
  have he : recordedVolume t = site r j := point_site r j
  have hi := corrected_trace h t (he.symm ▸ hf) a b c
  have hg := Rail.factor_pos i x hx.2.2
  have hr : secondVariation (twinBody r S j i) x r.o.ρ (referenceAt r j i x hx)
      (label r i x j) a b c =
      form w r.d.k (volumeModulus (phase r true j) (stretchJ r j)) (stretchJ r j)
        (angle r.d x) a b + thermalSquare (phase r true j) (factor i x)
          (jacRate (tilt (stretchJ r j) (angle r.d x)) a b / stretchJ r j) c := by
    rw [twin_response h hx hy]
    have hρ := phase_mass r j
    rw [(r.fits true).density] at hρ
    have eq : rankEnergy ((layers r w j).phase i).W r.o.ρ⁻¹ (referenceAt r j i x hx)
        (((layers r w j).phase i).F x) (label r i x j) a b c =
        Rail.Armour.rankLine w (phase r true j) hg r.d.k (stretchJ r j)
          (angle r.d x) r.o.ρ a b c := by
      funext s
      rw [rankEnergy,Rail.Armour.rankLine,div_eq_mul_inv,mul_comm r.o.ρ⁻¹]
      rfl
    rw [secondVariation,eq]
    exact (Rail.Armour.rank_second w (phase r true j) hg _ _ (Rail.stretch_pos r j) hρ a b c).deriv
  intro J G
  apply hi.trans
  change secondVariation (twinBody r S j i) x r.o.ρ (referenceAt r j i x hx)
    (label r i x j) a b c + z*(r.o.ρ⁻¹ * jacRate (tilt J G) a b)^2 = _
  rw [hr]
  unfold relaxed form Rail.Armour.bare J G
  ring

theorem axial_form (w k K J G : ℝ) :
    form w k K J G (axial 1) (axial 1) = K := by
  have h : (fun t => Rail.Armour.energy w k
      (CrystalStability.variation (tilt J G) (axial 1) (axial 1) t)) = fun _ => k/2 * G^2 := by
    funext t
    simp [axial_motion,Rail.Armour.energy_tilt,Rail.store,Rail.tilt_gram]
  have he := (Rail.Armour.energy_second w k J G (axial 1) (axial 1)).deriv
  rw [h] at he
  have hz : form w k 0 J G (axial 1) (axial 1) = 0 := by
    rw [←he]
    simp [deriv_const]
  unfold form Rail.Armour.bare at hz ⊢
  simp only [Rail.Armour.volume_rate,axial] at hz ⊢
  simp at hz ⊢
  linarith only [hz]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.gap_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.rank_formula
#print axioms Kasumi.Impact.Atlas.Reinforced.axial_form
