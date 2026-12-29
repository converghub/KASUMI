import ImpactCylinderRimTwins

/-! Two constant chambers and two matched masks. The shape constants
depend only on the chosen width budget, not on the flow or material. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def ruler (p : ℝ) := 1 + 2/p

variable {p w η : ℝ} (hp : 0 < p) (hw : 1 ≤ w) (he : η ∈ Icc (0:ℝ) 1)

theorem ruler_bound (hp : 0 < p) : 1 ≤ ruler p := le_add_of_nonneg_right (by positivity)

def quartetLens (p : ℝ) (hp : 0 < p) : Fin 4 → Lens :=
  ![compactLens p hp 0,compactLens p hp 1,
    twinLens p (ruler p) 0 hp (ruler_bound hp) ⟨le_rfl,zero_le_one⟩,
    twinLens p (ruler p) 1 hp (ruler_bound hp) ⟨zero_le_one,le_rfl⟩]

theorem quartet_cap (k : Fin 4) (y : ℝ) :
    (quartetLens p hp k).span y ∈ Icc (1:ℝ) (1+p) := by
  fin_cases k
  · exact global_cap hp 0 y
  · exact global_cap hp 1 y
  · exact twin_cap hp (ruler_bound hp) ⟨le_rfl,zero_le_one⟩ y
  exact twin_cap hp (ruler_bound hp) ⟨zero_le_one,le_rfl⟩ y

theorem twin_row (m : Balance.Ledger) :
    matrixRead (twinLens p w η hp hw he) c m =
      Control.total m + p*((leftDrag w + η*rightDrag w)*m.drag +
        attenuation w*(m.fluid + η*m.solid)) := by
  have hc := (twinLens p w η hp hw he).smooth.continuous
  have h₀ := twin_lower hp hw he 0
  have h₁ := twin_upper hp hw he 0
  have h₂ := twin_lower hp hw he 2
  have h₃ := twin_upper hp hw he 2
  rw [left_moment hw] at h₂
  rw [right_moment hw] at h₃
  norm_num [polynomial_integral] at h₀ h₁ h₂ h₃
  rw [matrixRead,zeroth_band,lower_band,upper_band,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2),h₀,h₁,h₂,h₃]
  simp only [twinLens,twinMask,lower_off hw (le_rfl : (1:ℝ) ≤ 1),upper_off hw le_rfl,
    leftDrag,rightDrag,Control.total]
  ring

def quartetMatrix (p : ℝ) (x : Channels) : Fin 4 → ℝ :=
  let t := rawTotal x
  let w := ruler p
  ![t,t+p*(x 1+x 2+x 3+x 4),t+p*(leftDrag w*x 1+attenuation w*x 2),
    t+p*((leftDrag w+rightDrag w)*x 1+attenuation w*(x 2+x 3))]

theorem quartet_row (m : Balance.Ledger) (k : Fin 4) :
    matrixRead (quartetLens p hp k) c m = quartetMatrix p (physicalChannels m) k := by
  fin_cases k <;> simp [quartetLens,compact_row,compactMatrix,twin_row,Control.total,
    physicalChannels,quartetMatrix,rawTotal]

variable {r c} {T a b : ℝ}

theorem quartet_read (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    (fun k => thermalRead (quartetLens p hp k) r f c v T a b) =
      quartetMatrix p (physicalChannels (report r f c v T a b)) := by
  funext k
  rw [shape_response f v _ hD hb hT ht,quartet_row]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.ruler_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.quartet_cap
#print axioms Kasumi.Impact.Atlas.Cylinder.twin_row
#print axioms Kasumi.Impact.Atlas.Cylinder.quartet_row
#print axioms Kasumi.Impact.Atlas.Cylinder.quartet_read
