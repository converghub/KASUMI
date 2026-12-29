import ImpactParticleGas

/-! The two contacts are material sheets. Equal incoming labels on the
solid and liquid have a tangential separation growing linearly in time.
Relative motion remains differentiable even at a shock crossing. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set
open Crossing (Profile)

variable (r : Rig) (f : Profile) (b i j : Bool) (t : ℝ) (Y : Vec)

theorem particle_slide :
    particle r true i t Y - particle r false i t Y = axial 0 (r.d.V * t) := by
  funext k
  fin_cases k <;> simp [particle_formula,axial,shearShift,offset]

theorem particle_slide_rate :
    HasDerivAt (fun s => particle r true i s Y - particle r false i s Y) (axial 0 r.d.V) t := by
  simp only [particle_slide]
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r.d.V)

theorem particle_drift :
    particle r b true t Y - particle r b false t Y =
      axial 0 (2 * r.d.W * (1 - Real.exp (-t))) := by
  funext k
  fin_cases k <;> simp [particle_formula,axial,shearShift,Film.sign]
  ring

theorem particle_drift_rate :
    HasDerivAt (fun s => particle r b true s Y - particle r b false s Y)
      (axial 0 (2 * drift r.d t)) t := by
  simp only [particle_drift]
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  change HasDerivAt (fun s => 2 * r.d.W * (1 - Real.exp (-s))) (2 * drift r.d t) t
  convert (((hasDerivAt_id' t).neg.exp.const_sub 1).const_mul (2 * r.d.W)) using 1
  unfold drift
  ring

theorem slip_sheet :
    particle r b i t '' {Z : Vec | Z 1 = 1} = {x : Vec | x 1 = 1} :=
  track_image (layerData r b i) t {1}

theorem slip_labels (hy : Y 1 = 1) :
    let x := particle r false i t Y
    x 1 = 1 ∧ (particle r true i t Y) 1 = 1 ∧
    particle r true i t (Y - axial 0 (r.d.V * t)) = x ∧
    ∀ Z, particle r true i t Z = x → Z = Y - axial 0 (r.d.V * t) := by
  have he : particle r true i t (Y - axial 0 (r.d.V * t)) = particle r false i t Y := by
    have h₀ : (Y - axial 0 (r.d.V * t)) 0 = Y 0 := sub_zero _
    have h₁ : (Y - axial 0 (r.d.V * t)) 1 = Y 1 := sub_zero _
    have h₂ : (Y - axial 0 (r.d.V * t)) 2 = Y 2 - r.d.V * t := rfl
    simp only [particle_formula,h₀,h₁,h₂]
    have hz : Y 2 - r.d.V * t + shearShift r.d true i t (Y 1) =
        Y 2 + shearShift r.d false i t (Y 1) := by
      simp [shearShift,offset]
      ring
    rw [hz]
  exact ⟨hy,hy,he,fun _ hZ => (particle_bijective r true i t).1.1 (hZ.trans he.symm)⟩

theorem slip_material_contact (hy : Y 1 = 1) :
    let x := particleAt r false i t Y
    let L := (layers r false j).phase i
    let R := (layers r true j).phase i
    Flow.carrier (plane 1) x L = 0 ∧ Flow.carrier (plane 1) x R = 0 ∧
    R.v x 2 - L.v x 2 = r.d.V ∧
    R.q x 1 - L.q x 1 = frictionHeat r j ∧ 0 < frictionHeat r j ∧
    Adjoins (plane 1) x (layers r false j) (layers r true j) (slipRate r j) := by
  let x := particleAt r false i t Y
  refine ⟨carrier_free _ _ _ rfl,carrier_free _ _ _ rfl,
    slip_velocity r.d (phase r false j) (speed r j) (stretchJ r j) i x,
    ?_,friction_pos_layer r j,slip_join r j x hy⟩
  have hs := slip_jump r.d (phase r false j) (speed r j) (stretchJ r j) i x hy
  rw [lip_heat] at hs
  change (phase r true j).ρ * exported r.d true i x -
      (phase r false j).ρ * exported r.d false i x = _
  rw [phase_density r true,← phase_density r false]
  exact hs

theorem free_sheet :
    gasParticle r f t '' {Z : Vec | Z 1 = 0} = {x : Vec | x 1 = 0} ∧
    particle r false i t '' {Z : Vec | Z 1 = 0} = {x : Vec | x 1 = 0} :=
  ⟨track_image (gasData r f) t {0},track_image (layerData r false i) t {0}⟩

theorem free_material_contact (hy : Y 1 = 0) :
    let x := gasPoint r f t Y
    let L := (air r j f).phase i
    let R := (layers r false j).phase i
    Flow.carrier (plane 0) x L = 0 ∧ Flow.carrier (plane 0) x R = 0 ∧
    Adjoins (plane 0) x (air r j f) (layers r false j) Flow.silent := by
  refine ⟨carrier_free _ _ _ ?_,carrier_free _ _ _ rfl,free_join r f j _ hy⟩
  exact mul_zero _

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.particle_slide
#print axioms Kasumi.Impact.Atlas.Rail.particle_slide_rate
#print axioms Kasumi.Impact.Atlas.Rail.particle_drift
#print axioms Kasumi.Impact.Atlas.Rail.particle_drift_rate
#print axioms Kasumi.Impact.Atlas.Rail.slip_sheet
#print axioms Kasumi.Impact.Atlas.Rail.slip_labels
#print axioms Kasumi.Impact.Atlas.Rail.slip_material_contact
#print axioms Kasumi.Impact.Atlas.Rail.free_sheet
#print axioms Kasumi.Impact.Atlas.Rail.free_material_contact
