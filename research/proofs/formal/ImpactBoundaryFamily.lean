import ImpactBoundaryRecover

/-! A continuum of film parameters with the same exterior observations.
All axial states, drifts and solid rates are fixed. The individual liquid
viscous and slip energies can vary over all strictly positive splits of
their fixed sum. The measured normal flux at the seam resolves this. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film Set MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

theorem plateau_mass (b i : Bool) (z : X)
    (he : Solution.field d w b i z = Second.state d w b i z) :
    let m := if S.material z = .liquid then (Second.liquidZone S z).1.ρ else 0
    Solution.materialMass d w b i .liquid 0 z = m ∧ Solution.shearingMass d w b i z = m := by
  rw [Solution.shear_complement,Solution.active_plateau d w b i he,sub_zero]
  simp only [and_self,Solution.materialMass,he]
  split
  · rw [(Second.zones d w b i z).1 (by assumption)]
    change _ * (1:ℝ) = _
    rw [mul_one]
    rfl
  rfl

theorem same_mass (d' : Setup) (b i : Bool) (z : X) (hz : z ∈ w.box) :
    Solution.materialMass d' w b i .liquid 0 z = Solution.materialMass d w b i .liquid 0 z ∧
    Solution.shearingMass d' w b i z = Solution.shearingMass d w b i z := by
  by_cases hu : S.water.delta S.load < 0 ∧ Release.Second.inFan S z
  · obtain ⟨hn,hf⟩ := hu
    obtain ⟨hm,ha⟩ := Solution.dilating_fan d w b i hn hz hf
    obtain ⟨hm',ha'⟩ := Solution.dilating_fan d' w b i hn hz hf
    rw [Solution.shear_complement,Solution.shear_complement,hm,hm',ha,ha']
    exact ⟨rfl,rfl⟩
  have hp (e : Setup) : Solution.field e w b i z = Second.state e w b i z := by
    rw [Solution.field]
    split
    · rename_i hn
      rw [Release.Second.state_selection e w b i hn hz,if_neg (fun hf => hu ⟨hn,hf⟩)]
    rfl
  obtain ⟨hm,ha⟩ := plateau_mass d w b i z (hp d)
  obtain ⟨hm',ha'⟩ := plateau_mass d' w b i z (hp d')
  exact ⟨hm'.trans hm.symm,ha'.trans ha.symm⟩

def resplit (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : Setup where
  start := d.start
  α := p * (d.α + d.V)
  V := (1-p) * (d.α + d.V)
  W := d.W
  ν := d.ν * d.α / (p * (d.α + d.V))
  rate := d.rate
  coeff := d.coeff
  shear := mul_pos hp.1 (add_pos d.shear d.slip)
  slip := mul_pos (sub_pos.mpr hp.2) (add_pos d.shear d.slip)
  drift := d.drift
  viscosity := div_pos (mul_pos d.viscosity d.shear) (mul_pos hp.1 (add_pos d.shear d.slip))
  strain := d.strain
  damping := d.damping

variable {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)

theorem resplit_rates :
    let e := resplit d p hp
    fluidRate e = p * (fluidRate d + jointRate d) ∧
    jointRate e = (1-p) * (fluidRate d + jointRate d) := by
  have ht : 0 < p * (d.α + d.V) := mul_pos hp.1 (add_pos d.shear d.slip)
  have he : (resplit d p hp).ν * (resplit d p hp).α = d.ν * d.α :=
    div_mul_cancel₀ _ ht.ne'
  dsimp only
  rw [fluidRate,jointRate,fluidRate,jointRate,sq,←mul_assoc,he]
  simp only [resplit]
  constructor <;> ring

theorem exterior_same (b i : Bool) (z : X) (hz : z ∈ w.box) :
    normalFlux (resplit d p hp) w b i 1 z = normalFlux d w b i 1 z := by
  obtain ⟨hm,ha⟩ := same_mass d w (resplit d p hp) b i z hz
  obtain ⟨hf,hj⟩ := resplit_rates d hp
  rw [normal_law _ _ _ _ _ _ hz,normal_law _ _ _ _ _ _ hz,hm,ha,hf,hj,
    show drift (resplit d p hp) (z 0) = drift d (z 0) from rfl]
  ring

theorem exterior_tests (h : S.Oriented) {φ : Bool → Scalar}
    (hc : ∀ r, Continuous (φ r)) (hz : ∀ r, Solution.EndPeriodic (φ r)) :
    fluxTotal (resplit d p hp) w φ = fluxTotal d w φ := by
  rw [flux_total _ _ h hc,flux_total _ _ h hc]
  apply congrArg four
  funext b i
  rw [stream_periodic _ _ _ _ h (hc b) (hz b),stream_periodic _ _ _ _ h (hc b) (hz b)]
  rw [add_right_inj]
  apply integral_congr_ae
  filter_upwards [Second.box_ae w] with z hm
  rw [exterior_same d w hp b i z hm]

theorem same_budget (h : S.Oriented) :
    let a := Solution.ledger d w
    let e := Solution.ledger (resplit d p hp) w
    e.first = a.first ∧ e.last = a.last ∧ e.exterior = a.exterior ∧ e.work = a.work ∧
    e.front = a.front ∧ e.drag = a.drag ∧ e.solid = a.solid := by
  have he : (Solution.ledger (resplit d p hp) w).exterior = (Solution.ledger d w).exterior := by
    rw [ledger_exterior _ _ h,ledger_exterior _ _ h,←actual_exterior _ _ h,←actual_exterior _ _ h]
    exact exterior_tests d w hp h (fun _ => continuous_const) (fun _ _ _ _ => rfl)
  dsimp only
  rw [he,ledger_matches _ _ h,ledger_matches _ _ h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resplit_heating (h : S.Oriented) :
    let a := Solution.heating d w ones
    let e := Solution.heating (resplit d p hp) w ones
    e 2 = p * (a 2 + a 4) ∧ e 4 = (1-p) * (a 2 + a 4) := by
  obtain ⟨hf,hj⟩ := resplit_rates d hp
  simp only [Solution.totals _ _ h,Solution.entries _ _ h]
  change Solution.liquidTotal (resplit d p hp) w =
      p * (Solution.liquidTotal d w + Solution.slipTotal d w) ∧
    Solution.slipTotal (resplit d p hp) w =
      (1-p) * (Solution.liquidTotal d w + Solution.slipTotal d w)
  simp only [Solution.liquidTotal,Solution.slipTotal,hf,hj]
  constructor <;> ring

theorem same_reading (h : S.Oriented) {A B f g : ℝ} {N : ℕ} (hn : 0 < N)
    (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))
    (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    Hybrid.reading (resplit d p hp) w A B f g N = Hybrid.reading d w A B f g N := by
  have he := (same_budget d w hp h).2.2.1
  rw [ledger_exterior _ _ h,ledger_exterior _ _ h,exterior_eq,exterior_eq] at he
  rw [reading_eq _ _ h hn ha hb hf hg 1,reading_eq _ _ h hn ha hb hf hg 1,reading,reading,he]
  rfl

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.plateau_mass
#print axioms Kasumi.Impact.Boundary.same_mass
#print axioms Kasumi.Impact.Boundary.resplit_rates
#print axioms Kasumi.Impact.Boundary.exterior_same
#print axioms Kasumi.Impact.Boundary.exterior_tests
#print axioms Kasumi.Impact.Boundary.same_budget
#print axioms Kasumi.Impact.Boundary.resplit_heating
#print axioms Kasumi.Impact.Boundary.same_reading
