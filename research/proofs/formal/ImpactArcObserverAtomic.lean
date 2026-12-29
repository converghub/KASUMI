import ImpactArcObserverScene

/-! Pushforward of a window whose positive-weight samples have a common thermodynamic site. The map can take arbitrary values on zero-weight faces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

theorem point_mass {d : Vec → ℝ} {m : Vec → Plane} {p : Plane}
    (hi : Integrable d) (hd : Measurable d) (hp : ∀ y, 0 ≤ d y)
    (hm : Measurable m) (hc : ∀ y, d y ≠ 0 → m y = p) :
    transport d m = ENNReal.ofReal (∫ y, d y) • Measure.dirac p := by
  haveI := Calorimetry.finite hi m
  apply Measure.ext
  intro A hA
  have ht := (transport_eq hd hp hm
    ((integrable_const (μ := transport d m) (1:ℝ)).indicator hA)).2
  have he : (fun y => d y * A.indicator (fun _ => (1:ℝ)) (m y)) =
      fun y => d y * A.indicator (fun _ => (1:ℝ)) p := by
    funext y
    by_cases h : d y = 0
    · simp [h]
    rw [hc y h]
  rw [he,integral_mul_const] at ht
  rw [←ENNReal.ofReal_toReal (measure_ne_top (transport d m) A),←Measure.real_def,
    ←integral_indicator_one hA,Measure.smul_apply,smul_eq_mul]
  erw [←ht]
  by_cases ha : p ∈ A
  · rw [indicator_of_mem ha,Measure.dirac_apply_of_mem ha,mul_one,mul_one]
  simp [ha]

theorem zero_transport (m : Vec → Plane) : transport 0 m = 0 := by
  simp [Calorimetry.transport]

theorem unmarked {g : Graph} (hg : g.n ≠ 1) (r : Rig) (l z : Flow.Mesh Bool) (φ : Scalar) :
    captured (mark r) g l z φ = 0 := by
  have hz (i) : carrierMass (mark r) g l z φ i = 0 := by
    funext y
    simp [carrierMass,mark,solidWave,meet,hg,inactive]
  simp only [captured,hz,zero_transport,Finset.sum_const_zero]

theorem empty (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) (j : Bool) (φ : Scalar) :
    population (mark r) (Reinforced.mesh S (Rim.stack r f c j)) φ = 0 := by
  have hg : (Rim.graph c).n ≠ 1 := by exact (by decide : (2 : Slot) ≠ 1)
  have hn (a : ℝ) : (Rail.plane a).n ≠ 1 := by exact (by decide : (2 : Slot) ≠ 1)
  simp only [Rim.stack,Rim.lower,Rail.top,Reinforced.mesh,population,unmarked hg,
    unmarked (hn _),add_zero]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.point_mass
#print axioms Kasumi.Impact.Atlas.ArcObserver.zero_transport
#print axioms Kasumi.Impact.Atlas.ArcObserver.unmarked
#print axioms Kasumi.Impact.Atlas.ArcObserver.empty
