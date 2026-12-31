import ImpactReinforcedShift

/-! These are the actual material traces on the solid portion of the
shock. A single smooth volume correction is used at every position and
in both streams. The original power and heating rates appear explicitly. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase entropy factor thermalEOS)
open Interface (SolidFront heating isentropic volume)

variable (r : Rig) (i : Bool) (x : X) (hy : x 2 < 2)

def site (j : Bool) := (phase r true j).ρ⁻¹
def sites := range (site r)
def label (j : Bool) := entropy (phase r true j) (factor i x)

theorem sites_finite : (sites r).Finite := finite_range _

theorem distinct_sites : site r true < site r false := by
  rw [site,site,Rail.phase_density,Rail.phase_density]
  exact (inv_lt_inv₀ (Rail.density_pos r true) (Rail.density_pos r false)).mpr
    (lt_mul_of_one_lt_right (Rail.density_pos r false) r.o.r_gt)

theorem point_site (j : Bool) : r.o.ρ⁻¹ * Rail.stretchJ r j = site r j := phase_reference _ _

theorem physical_front :
    SolidFront ((Rail.layers r true false).phase i) ((Rail.layers r true true).phase i)
      x axis r.D (thermalEOS (r.material true).g (Rail.factor_pos i x hy))
        (label r i x false) (label r i x true) := by
  have h := Rail.solid_front r.d (r.material true) (Rail.initial r) i x r.o.rise hy
  rw [Rail.plane_speed,Rail.branch_speed,(r.fits true).r] at h
  exact h

theorem physical_rates :
    let L := (Rail.layers r true false).phase i
    let R := (Rail.layers r true true).phase i
    let u := thermalEOS (r.material true).g (Rail.factor_pos i x hy)
    let a := label r i x false
    let b := label r i x true
    heating L R x axis r.D u a b = r.o.loss (r.material true).g.γ ∧
      isentropic L R x axis r.D u a b = Rail.stressRise r - r.o.loss (r.material true).g.γ := by
  intro L R u a b
  have hp : Interface.rate L x axis r.D = (r.material true).Z r.o.d := by
    rw [←Rail.plane_speed r true]
    apply Rail.pre_flux
  have hz := (r.material true).Z_pos r.o.rise.le
  rw [←Rail.work_split r true,←(r.fits true).heat]
  simp only [heating,isentropic,hp,if_pos hz.le]
  exact ⟨Rail.thermal_jump _ (Rail.factor_pos i x hy) r.o.rise.le,
    Rail.reversible_jump _ (Rail.factor_pos i x hy) r.o.rise.le⟩

def FrontReadings (S : Material) (f : ℝ → ℝ) :=
  ∀ i (x : X) (hy : x 2 < 2),
    let L := twinBody r S false i
    let R := twinBody r S true i
    let u := correctedChart (thermalEOS (r.material true).g (Rail.factor_pos i x hy)) f
    let a := label r i x false
    let b := label r i x true
    SolidFront L R x axis r.D u a b ∧
    heating L R x axis r.D u a b = r.o.loss (r.material true).g.γ ∧
      isentropic L R x axis r.D u a b = Rail.stressRise r - r.o.loss (r.material true).g.γ

variable {r} {f : ℝ → ℝ} {W : ℝ → ℝ} {S : Material} {w : ℝ}

theorem all_fronts (h : Twin r w S) (hf : ∀ τ ∈ sites r, AtVolume f τ (W τ)) :
    FrontReadings r S f := by
  intro i x hy
  have hl : AtVolume f (volume ((Rail.layers r true false).phase i) x) (W (site r false)) :=
    hf _ ⟨false,rfl⟩
  have hr : AtVolume f (volume ((Rail.layers r true true).phase i) x) (W (site r true)) :=
    hf _ ⟨true,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := both_fronts (physical_front r i x hy) hl hr
    (twin_fits h true false i) (twin_fits h true true i)
  obtain ⟨h₄,h₅⟩ := physical_rates r i x hy
  exact ⟨h₁,h₂.trans h₄,h₃.trans h₅⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.sites_finite
#print axioms Kasumi.Impact.Atlas.Reinforced.distinct_sites
#print axioms Kasumi.Impact.Atlas.Reinforced.point_site
#print axioms Kasumi.Impact.Atlas.Reinforced.physical_front
#print axioms Kasumi.Impact.Atlas.Reinforced.physical_rates
#print axioms Kasumi.Impact.Atlas.Reinforced.all_fronts
