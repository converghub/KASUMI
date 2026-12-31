import ImpactCurvedSystem

/-! The only dissipative contribution is the shock. We retain reversible
compression as its own signed term throughout the surface integration. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def mode (a : ℝ) (F : Flow.Face Unit → ℝ) :=
  (∀ (u : Profile) (y : Vec), F (waveEdge u p D y) = a * u.u (y 1)) ∧
  (∀ y, F (wallEdge H f g p D y) = 0)

theorem pressure_mode : mode H f g p D (Crossing.reversibleFactor p)
    (Flow.pressure (loads p D)) := by
  constructor
  · intro u y
    simp [Flow.pressure,wave_load,waveRate,Flow.physical,Crossing.work_formula,shock_face]
  intro y
  simp [Flow.pressure,wall_load,Flow.silent]

theorem shock_mode : mode H f g p D (Crossing.heatFactor p) (Flow.front (loads p D)) := by
  constructor
  · intro u y
    simp [Flow.front,wave_load,waveRate,Flow.physical,Crossing.heat_formula,shock_face]
  intro y
  simp [Flow.front,wall_load,Flow.silent]

theorem no_sliding : Flow.sliding (loads p D) = 0 := by
  funext e
  by_cases h : e.g.n = 1 <;> simp [Flow.sliding,loads,Flow.physical,Flow.silent,h]

theorem mode_regular {a : ℝ} {F : Flow.Face Unit → ℝ} (h : mode H f g p D a F) :
    RegularFaces F (mesh H f g p D) := by
  have w (u : Profile) : RegularFaces F (wave u p D) := by
    refine ⟨trivial,trivial,?_⟩
    change Nice (fun y => F (waveEdge u p D y))
    simp only [h.1]
    exact nice (continuous_const.mul (u.smooth.continuous.comp (continuous_apply _)))
  refine ⟨w f,w g,?_⟩
  change Nice (fun y => F (wallEdge H f g p D y))
  simp only [h.2]
  exact nice continuous_const

theorem no_volume {V : Flow.State Unit → Scalar}
    (h : ∀ u s, V (region u p s D) = 0) :
    Every (fun m => Nice (V m)) (mesh H f g p D) ∧
      ∀ φ, Flow.component (mesh H f g p D) V φ = 0 := by
  refine ⟨regions H f g p D (fun u s => by rw [h]; exact nice continuous_const),fun φ => ?_⟩
  have he : Every (fun m => V m = 0) (mesh H f g p D) := regions H f g p D h
  have hz (x : X) : bulk (mesh H f g p D) V x = 0 := by
    rw [bulk,show V (select (mesh H f g p D) x) = 0 from every_select he x]
    rfl
  simp [Flow.component,volumeTerm,hz]

theorem measurable_heat : Flow.MeasurableHeat (mesh H f g p D) (loads p D) := by
  refine ⟨(no_volume H f g p D (V := compression) (fun u s => compression_zero u p s D)).1,
    (no_volume H f g p D (V := drag) (fun u s => drag_zero u p s D)).1,
    (no_volume H f g p D (V := Flow.fluid) (fun u s => loss_zero u p s D false)).1,
    (no_volume H f g p D (V := Flow.solid) (fun u s => loss_zero u p s D true)).1,
    mode_regular H f g p D (pressure_mode H f g p D),
    mode_regular H f g p D (shock_mode H f g p D),?_⟩
  rw [no_sliding]
  exact mode_regular H f g p D (a := 0) ⟨fun _ _ => (zero_mul _).symm,fun _ => rfl⟩

theorem five {φ : Scalar} (hφ : Test φ) :
    Flow.observed (mesh H f g p D) φ - Flow.work (mesh H f g p D) (loads p D) φ =
      ∑ i, Flow.heats (mesh H f g p D) (loads p D) φ i :=
  Flow.five (smooth H f g p D) (law H f g p D) (measurable_heat H f g p D)
    hφ (subset_univ _)

theorem budget_zero {φ : Scalar} (hφ : Test φ) (hn : 0 ≤ φ) :
    Flow.budget (mesh H f g p D) (loads p D) φ = 0 :=
  (Flow.vanishes isOpen_univ (smooth H f g p D) (measurable_heat H f g p D)).mpr
    (Flow.data_heat (law H f g p D)) φ hφ hn (subset_univ _)

theorem five_values (φ : Scalar) :
    Flow.heats (mesh H f g p D) (loads p D) φ =
      ![surface (mesh H f g p D) (Flow.front (loads p D)) φ,0,0,0,0] := by
  rw [Flow.heats,no_sliding,surface_zero,
    (no_volume H f g p D (V := drag) (fun u s => drag_zero u p s D)).2,
    (no_volume H f g p D (V := Flow.fluid) (fun u s => loss_zero u p s D false)).2,
    (no_volume H f g p D (V := Flow.solid) (fun u s => loss_zero u p s D true)).2]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.pressure_mode
#print axioms Kasumi.Impact.Atlas.Curved.shock_mode
#print axioms Kasumi.Impact.Atlas.Curved.no_sliding
#print axioms Kasumi.Impact.Atlas.Curved.mode_regular
#print axioms Kasumi.Impact.Atlas.Curved.no_volume
#print axioms Kasumi.Impact.Atlas.Curved.measurable_heat
#print axioms Kasumi.Impact.Atlas.Curved.five
#print axioms Kasumi.Impact.Atlas.Curved.budget_zero
#print axioms Kasumi.Impact.Atlas.Curved.five_values
