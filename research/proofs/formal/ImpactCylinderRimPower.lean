import ImpactCylinderRimWitness

/-! Target any prescribed point of the physical arc with nonzero power.
There is such a point precisely for a nonzero transverse speed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def powerDensity (z : ℝ) := Rim.gap c * (v 1 - z / Real.sqrt (c.R^2 - z^2) * v 2)
def active : Prop := v 1 ≠ 0 ∨ v 2 ≠ 0
def chamber (T : ℝ) := Boost.pull v ⁻¹' Rim.span r c T
def capillaryWork := pairing (moving c.R c.radius v)
  (energyFlow (isotropic (moving c.R c.radius v) c.σ))
def liftWork := pairing (moving c.R c.radius v)
  (momentumFlow (isotropic (moving c.R c.radius v) c.σ) 1)

theorem surface_power (t z : ℝ) (hz : |z| < c.R/2) :
    Surface.power (isotropic (moving c.R c.radius v) c.σ) (surfacePoint r v t z) =
      powerDensity c v z := by
  let y := surfacePoint r v t z
  have he : y 2 - v 2 * y 0 = z := congrFun
    (Boost.chart_neg v 2 (![t,r.D*t,z] : Vec)) 2
  have hs : |y 2 - v 2 * y 0| < c.R / 2 := by rw [he]; exact hz
  rw [moving_power_eq _ _ v y _ hs,he]
  rfl

theorem active_iff :
    active v ↔ ∃ z, |z| < c.R/2 ∧ powerDensity c v z ≠ 0 := by
  constructor
  · intro h
    by_cases hv : v 1 = 0
    · have hz : |c.R/4| < c.R/2 := by rw [abs_of_pos (by linarith [c.radius])]; linarith [c.radius]
      refine ⟨c.R/4,hz,mul_ne_zero (Rim.gap_pos c).ne' ?_⟩
      rw [hv,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (by linarith [c.radius])
        (Real.sqrt_pos.mpr (core_pos _ c.radius _ hz)).ne') (h.resolve_left (not_not.mpr hv)))
    refine ⟨0,by rw [abs_zero]; exact half_pos c.radius,?_⟩
    simp [powerDensity,(Rim.gap_pos c).ne',hv]
  rintro ⟨z,_,h⟩
  by_contra hn
  simp only [active,not_or,ne_eq,not_not] at hn
  exact h (by simp [powerDensity,hn.1,hn.2])

theorem open_chamber (T : ℝ) : IsOpen (chamber r c v T) :=
  (Control.cell_open _).preimage (Boost.pull_smooth v).continuous

theorem crossing_in {T z : ℝ} (hT : 0 < T) (hz : |z| < c.R / 2) :
    cross r c v (T/2) z ∈ chamber r c v T := by
  rw [chamber,mem_preimage,cross,Boost.pull_neg]
  exact Rim.arc_inside hT hz

theorem target_test {T z : ℝ} (hT : 0 < T)
    (hz : |z| < c.R / 2) (hp : powerDensity c v z ≠ 0) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ chamber r c v T ∧
      1 ≤ φ (cross r c v (T/2) z) ∧ 1 ≤ φ (seam r v (T/2) 0) ∧
      (∀ Y ∈ Icc (-3/2-c.R) 1, 1 ≤ φ (Boost.pull (-v) (Rail.station r T Y))) ∧
      0 < powerDensity c v z * capillaryWork c v φ := by
  obtain ⟨ψ,hψ,hn,hs,h₁⟩ := Rim.spanning r c hT
  have hk : tsupport (ψ ∘ Boost.pull v) ⊆ chamber r c v T := by
    rw [Boost.probe_tsupport]
    exact preimage_mono hs
  obtain ⟨φ,hφ,hl,hm,ha,h₂,h₃⟩ :=
    simultaneous_probe (isotropic (moving c.R c.radius v) c.σ) (open_chamber r c v T)
      (Boost.probe_test v hψ) (fun x => hn (Boost.pull v x)) hk (surfacePoint r v (T/2) z)
      (by rw [face_cross]; exact crossing_in _ _ _ hT hz)
      ((surface_power r c v _ _ hz).symm ▸ hp)
  rw [face_cross] at h₂
  rw [surface_power r c v _ _ hz] at h₃
  have he (Y : ℝ) (hY : Y ∈ Icc (-3/2-c.R) 1) : 1 ≤ φ (Boost.pull (-v) (Rail.station r T Y)) := by
    refine le_trans ?_ (hl _)
    rw [Function.comp_apply,Boost.pull_neg,h₁ _ hY]
  exact ⟨φ,hφ,hm,ha,h₂,he 1 ⟨by linarith [c.radius],le_rfl⟩,he,h₃⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.surface_power
#print axioms Kasumi.Impact.Atlas.Cylinder.active_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.open_chamber
#print axioms Kasumi.Impact.Atlas.Cylinder.crossing_in
#print axioms Kasumi.Impact.Atlas.Cylinder.target_test
