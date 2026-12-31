import ImpactDiffuseFrontShearRelocation
import ImpactDiffuseFrontShearRank

/-!
A campaign may change shock strength, laboratory velocity, both waves and the signed detector
at each launch. Only the material is fixed. An inspection returns the whole constitutive germ
at a chosen material point. The finite path used for the cost is the one realized by the
nominal material.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

def nominal (w : Medium) (p : Plane) := 4*w.c^2*(p 0)⁻¹ + w.B*Real.exp (p 1)

structure Trial (w : Medium) where
  regime : Regime
  material : regime.toMedium = w
  waves : Waves
  sensor : Gauge (experiment regime waves)

inductive Campaign (w : Medium) where
  | stop
  | inspect (p : Plane) (next : GermAt p → Campaign w)
  | launch (run : Trial w) (next : ℝ → Campaign w)

variable {w : Medium}

def value (R : Trial w) (G : Plane → ℝ) := display R.sensor G

def result : Campaign w → Transcript
  | .stop, _ => []
  | .inspect p k, G => Sum.inr ⟨p,G⟩ :: result (k G) G
  | .launch R k, G => Sum.inl (value R G) :: result (k (value R G)) G

def trials : Campaign w → List (Trial w)
  | .stop => []
  | .inspect _ k => trials (k (nominal w))
  | .launch R k => R :: trials (k (value R (nominal w)))

def sites : Campaign w → List Plane
  | .stop => []
  | .inspect p k => p :: sites (k (nominal w))
  | .launch R k => sites (k (value R (nominal w)))

def focuses (D : Regime) (L : List (Trial w)) :=
  (L.filter (fun R => decide (D.mach = R.regime.mach))).length

def focus (D : Regime) : Campaign w → Protocol (DiffuseFront.experiment D)
  | .stop => .stop
  | .inspect p k => .inspect p (fun a => focus D (k a))
  | .launch R k =>
    if D.mach = R.regime.mach then
      .measure (translate D R.regime R.waves R.sensor) (fun a => focus D (k a))
    else focus D (k (value R (nominal w)))

variable (D : Regime) (T : Campaign w) (hw : D.toMedium = w)

theorem nominal_eq (h : D.toMedium = w) : energy D = nominal w := by
  rw [←h]
  rfl

theorem focus_value (R : Trial w) (h : D.toMedium = w) (hm : D.mach = R.regime.mach) :
    display (translate D R.regime R.waves R.sensor) (DiffuseFront.experiment D).F =
      value R (nominal w) := by
  change display _ (energy D) = _
  rw [nominal_eq D h]
  exact translate_display D _ _ _ (h.trans R.material.symm) hm _

include hw in
theorem focus_count : (windows (focus D T)).length = focuses D (trials T) := by
  have he : (DiffuseFront.experiment D).F = nominal w := nominal_eq D hw
  induction T with
  | stop => rfl
  | inspect p k ih => rw [focus,windows,he,ih,trials]
  | launch R k ih =>
    rw [focus,trials]
    by_cases hm : D.mach = R.regime.mach
    · rw [if_pos hm,windows,focus_value D R hw hm,List.length_cons,ih]
      simp [focuses,hm]
    rw [if_neg hm,ih]
    simp [focuses,hm]

include hw in
theorem focus_sites : probes (focus D T) = sites T := by
  have he : (DiffuseFront.experiment D).F = nominal w := nominal_eq D hw
  induction T with
  | stop => rfl
  | inspect p k ih => rw [focus,probes,he,ih,sites]
  | launch R k ih =>
    rw [focus,sites]
    split
    · rename_i hm
      rw [probes,focus_value D R hw hm,ih]
    exact ih _

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.nominal_eq
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.focus_value
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.focus_count
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.focus_sites
