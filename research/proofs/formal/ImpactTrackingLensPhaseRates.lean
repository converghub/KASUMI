import ImpactTrackingLensShockEntropy

/-! Phase-resolved observation of the actual reinforced shock face. The four disjoint traces are gas, lower offset liquid, conducting liquid and deformable solid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


open Rail.Stability (curved)
open Reinforced (Material)
variable (S : Material) (q : ℝ)

def tracePhase (c : Arc) (x : X) : Fin 4 :=
  if x 2 ≤ 0 then if level (Rim.graph c) x ≤ 0 then 1 else 0
  else if x 2 ≤ 1 then 2 else 3

def pairedRate (r : Rig) (f : Profile) (c : Arc) (S : Material) (q : ℝ)
    (w u : Fin 4 → ℝ) (y : Vec) :=
  let e := Rail.Window.boundary r f c S y
  let J := curved r f c q
  let k := tracePhase c (point e)
  w k * Flow.front J e + u k * Flow.pressure J e

def gasFactor (r : Rig) (w u : Fin 4 → ℝ) :=
  w 0 * Crossing.heatFactor r.p + u 0 * Crossing.reversibleFactor r.p

def lowerFactor (r : Rig) (c : Arc) (w u : Fin 4 → ℝ) :=
  w 1 * Crossing.heatFactor r.p + u 1 * Offset.workFactor (Rim.gap c) r.p

def liquidFactor (r : Rig) (w u : Fin 4 → ℝ) :=
  let e := r.o.loss (r.material false).g.γ
  w 2 * e + u 2 * (Rail.stressRise r - e)

def solidFactor (r : Rig) (q : ℝ) (w u : Fin 4 → ℝ) :=
  w 3 * q + u 3 * (Rail.stressRise r - q)

theorem actual_phase (y : Vec) :
    point (Rail.Window.boundary r f c S y) = face (shock r.D) y := rfl

theorem paired_rate (w u : Fin 4 → ℝ) (y : Vec) :
    pairedRate r f c S q w u y =
      stackValue c (fun a => 2*gasFactor r w u*f.u a)
        (fun a => 2*lowerFactor r c w u*f.u a)
        (fun _ => 2*liquidFactor r w u) (fun _ => 2*solidFactor r q w u) (y 2,y 1) := by
  have hr := Rail.Window.preserves f c r S q
  have he : Rail.Window.boundary r f c S y =
      Reinforced.edge S (Rim.longitudinalFace r f c y) := Reinforced.meet_mesh _ _ _ _ _
  have hw : Rail.Stability.solidWave (Rim.longitudinalFace r f c y) ↔ 1 < y 1 :=
    ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  simp only [pairedRate,actual_phase]
  rw [he,Reinforced.front hr,Reinforced.pressure hr,
    Rail.Stability.curved_shock,Rail.Stability.curved_work]
  simp only [Rail.Stability.delta,
    Flow.front,Flow.pressure,Fintype.sum_bool,Rim.front_load,hw,tracePhase,Rim.wave,Rail.wave,
    Rim.level_eq,sub_nonpos,stackValue,Curved.shock_face,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val]
  by_cases h₀ : y 1 ≤ 0
  · have h₁ := h₀.trans zero_le_one
    by_cases h : y 1 ≤ height c.R (y 2) <;>
      simp only [h₀,h₁,h,not_lt.mpr h₁,if_true,if_false,Offset.wave_heat,Offset.wave_work,
        Offset.work_formula,Curved.waveRate,Flow.physical,Crossing.heat_formula,
        Crossing.work_formula,Matrix.cons_val,gasFactor,lowerFactor] <;> ring
  have hl : ¬ y 1 ≤ height c.R (y 2) := by linarith [height_lt c.R c.radius (y 2)]
  by_cases h₁ : y 1 ≤ 1
  · simp only [h₀,h₁,hl,not_lt.mpr h₁,if_true,if_false,Rail.frontRate,Flow.physical,liquidFactor]
    ring
  simp only [h₀,h₁,hl,lt_of_not_ge h₁,if_true,if_false,Rail.frontRate,Flow.physical,solidFactor,
    Rail.Stability.reference]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.actual_phase
#print axioms Kasumi.Impact.Atlas.TrackingLens.paired_rate
