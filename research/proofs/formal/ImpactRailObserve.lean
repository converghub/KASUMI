import ImpactRailRates

/-! The singular heat densities can have finite jumps on each intersection
line. Their integrals against compact bounded measurements are well defined. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

def surfaceRate (h : Flow.Rates → ℝ) (e : Flow.Face Bool) :=
  ∑ n, h (loads r f e n)

theorem wave_nice (h : Flow.Rates → ℝ) (hh : Continuous (fun z => h (Curved.waveRate f r.p r.D z))) :
    Nice (fun z => h (wave r f z)) := by
  have hm (a : ℝ) : MeasurableSet {z : X | z 2 ≤ a} :=
    (isClosed_le (continuous_apply _) continuous_const).measurableSet
  simp only [wave,apply_ite h]
  exact Nice.choose (A := {z : X | z 2 ≤ 0}) (hm 0) (nice hh)
    (Nice.choose (A := {z : X | z 2 ≤ 1}) (hm 1) (nice continuous_const) (nice continuous_const))

theorem regular_faces (h : Flow.Rates → ℝ)
    (hh : Continuous (fun z => h (Curved.waveRate f r.p r.D z))) :
    RegularFaces (surfaceRate r f h) (mesh r f) := by
  have hs (n : Bool) : RegularFaces (surfaceRate r f h) (stack r f n) := by
    refine ⟨trivial,⟨trivial,trivial,?_⟩,?_⟩
    · change Nice (fun y => surfaceRate r f h (slipFace r n y))
      simp only [surfaceRate,slip_load]
      exact nice continuous_const
    change Nice (fun y => surfaceRate r f h (freeFace r f n y))
    simp only [surfaceRate,free_load]
    exact nice continuous_const
  refine ⟨hs _,hs _,?_⟩
  change Nice (fun y => surfaceRate r f h (longitudinalFace r f y))
  simp only [surfaceRate,front_load,Fintype.sum_bool]
  exact (Nice.add (wave_nice r f h hh) (wave_nice r f h hh)).comp (face_cont _)

theorem measurable : Flow.MeasurableHeat (mesh r f) (loads r f) := by
  refine ⟨work_nice _ _,drag_nice _ _,loss_nice _ _ _,loss_nice _ _ _,
    regular_faces r f Flow.Rates.work ?_,regular_faces r f Flow.Rates.shock ?_,
    regular_faces r f Flow.Rates.slip ?_⟩
  · simp only [Curved.waveRate,Flow.physical,Crossing.work_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))
  · simp only [Curved.waveRate,Flow.physical,Crossing.heat_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))
  exact continuous_const

def reading := Flow.observed (mesh r f)
def work := Flow.work (mesh r f) (loads r f)
def heats := Flow.heats (mesh r f) (loads r f)

theorem five {φ : Scalar} (hp : Test φ) (hs : Function.support φ ⊆ domain r.d) :
    reading r f φ - work r f φ = ∑ l, heats r f φ l :=
  Flow.five (smooth r f) (law r f) (measurable r f) hp hs

theorem nonnegative {φ : Scalar} (hp : 0 ≤ φ) (hs : Function.support φ ⊆ domain r.d) :
    ∀ l, 0 ≤ heats r f φ l :=
  Flow.five_nonneg (law r f) hs hp

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.wave_nice
#print axioms Kasumi.Impact.Atlas.Rail.regular_faces
#print axioms Kasumi.Impact.Atlas.Rail.measurable
#print axioms Kasumi.Impact.Atlas.Rail.five
#print axioms Kasumi.Impact.Atlas.Rail.nonnegative
