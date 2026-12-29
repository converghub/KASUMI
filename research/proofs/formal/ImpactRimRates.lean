import ImpactRimSystem
import ImpactRailObserve

/-! The offset changes reversible work at the longitudinal shock.
On the cylindrical contact there is mechanical traction but no heating. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

def surfaceRate (h : Flow.Rates → ℝ) (e : Flow.Face Bool) :=
  ∑ n, h (loads r f c e n)

theorem wave_nice (h : Flow.Rates → ℝ)
    (ho : Continuous (fun z => h (Offset.waveRate (gap c) f r.p r.D z)))
    (hg : Continuous (fun z => h (Curved.waveRate f r.p r.D z))) :
    Nice (fun z => h (wave r f c z)) := by
  have hm := (isClosed_le (level_smooth (graph c)).continuous
    (continuous_const (y := (0:ℝ)))).measurableSet
  simp only [wave,apply_ite h]
  exact Nice.choose hm (nice ho) (Rail.wave_nice r f h hg)

theorem regular_faces (h : Flow.Rates → ℝ)
    (hz : ∀ z, h (cap c z) = 0)
    (ho : Continuous (fun z => h (Offset.waveRate (gap c) f r.p r.D z)))
    (hg : Continuous (fun z => h (Curved.waveRate f r.p r.D z))) :
    RegularFaces (surfaceRate r f c h) (mesh r f c) := by
  have hs (n : Bool) : RegularFaces (surfaceRate r f c h) (stack r f c n) := by
    refine ⟨⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩,?_⟩
    · change Nice (fun z => surfaceRate r f c h (arcFace r f c n z))
      simp only [surfaceRate,arc_load,hz]
      exact nice continuous_const
    · change Nice (fun z => surfaceRate r f c h (slipFace r n z))
      simp only [surfaceRate,slip_load]
      exact nice continuous_const
    change Nice (fun z => surfaceRate r f c h (freeFace r f c n z))
    simp only [surfaceRate,free_load]
    exact nice continuous_const
  refine ⟨hs _,hs _,?_⟩
  change Nice (fun z => surfaceRate r f c h (longitudinalFace r f c z))
  simp only [surfaceRate,front_load,Fintype.sum_bool]
  exact (Nice.add (wave_nice r f c h ho hg) (wave_nice r f c h ho hg)).comp (face_cont _)

theorem measurable : Flow.MeasurableHeat (mesh r f c) (loads r f c) := by
  have hm := Rail.measurable r f
  refine ⟨extend r f c hm.compression (fun _ => Offset.work_nice _ _ _ _ _),
    extend r f c hm.drag (fun _ => Offset.drag_nice _ _ _ _ _),
    extend r f c hm.fluid (fun _ => Offset.loss_nice _ _ _ _ _ false),
    extend r f c hm.solid (fun _ => Offset.loss_nice _ _ _ _ _ true),
    regular_faces r f c Flow.Rates.work (fun _ => mul_zero _) ?_ ?_,
    regular_faces r f c Flow.Rates.shock (fun _ => mul_zero _) ?_ ?_,
    regular_faces r f c Flow.Rates.slip (fun _ => mul_zero _) ?_ ?_⟩
  · simp only [Offset.wave_work]
    exact Offset.work_continuous _ _ _ _
  · simp only [Curved.waveRate,Flow.physical,Crossing.work_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))
  · simp only [Offset.wave_heat,Crossing.heat_formula]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))
  · simp only [Curved.waveRate,Flow.physical,Crossing.heat_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))
  · exact continuous_const
  exact continuous_const

def reading := Flow.observed (mesh r f c)
def work := Flow.work (mesh r f c) (loads r f c)
def heats := Flow.heats (mesh r f c) (loads r f c)

theorem five {φ : Scalar} (hp : Test φ) (hs : Function.support φ ⊆ domain r c) :
    reading r f c φ - work r f c φ = ∑ l, heats r f c φ l :=
  Flow.five (smooth r f c) (law r f c) (measurable r f c) hp hs

theorem nonnegative {φ : Scalar} (hp : 0 ≤ φ) (hs : Function.support φ ⊆ domain r c) :
    ∀ l, 0 ≤ heats r f c φ l :=
  Flow.five_nonneg (law r f c) hs hp

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.wave_nice
#print axioms Kasumi.Impact.Atlas.Rim.regular_faces
#print axioms Kasumi.Impact.Atlas.Rim.measurable
#print axioms Kasumi.Impact.Atlas.Rim.five
#print axioms Kasumi.Impact.Atlas.Rim.nonnegative
