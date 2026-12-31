import ImpactTrackingLensApp
import ImpactDesignFive

/-! A moving solid-gas-liquid slab and the stopped comparison use the same power release, integrated mass and shear. Both reinforcement choices are covered. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}

def amp (e : Legal z) := Real.sqrt (amount e) * z.drift

def load (e : Legal z) := amount e * (z.alpha:ℝ)^2

def book (e : Legal z) (q : ℝ) (d : Grid) :=
  run (Rail.AppMaterial.read e q) (amp e) (mesh d.m (load e)) z.nu z.stiffness
    z.duration (meshStep z.duration d.n) d.n d.j

def series (e : Legal z) (d : Grid) :=
  numerical (amp e) (mesh d.m (load e)) z.nu z.stiffness z.duration (meshStep z.duration d.n)
    (approx (amp e) (meshStep z.duration d.n) d.j)

def output (e : Legal z) (d : Grid) := CompareFV.increment (series e d) d.n

def heaters (e : Legal z) (q : ℝ) := sectionHeat (Rail.AppMaterial.read e q)

theorem amp_pos : 0 < amp e :=
  mul_pos (Real.sqrt_pos.mpr (amount_pos e)) (by exact_mod_cast e.2.2.1.2.2.2.2.1)

theorem load_pos : 0 < load e :=
  mul_pos (amount_pos e) (pow_pos (by exact_mod_cast e.2.2.1.1 : 0 < (z.alpha:ℝ)) _)

theorem mesh_pos (d : Grid) : 0 < mesh d.m (load e) :=
  div_pos (load_pos e) (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr d.layers) _))

theorem aligned (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) :
    Matched (Rail.AppMaterial.read e q) (amp e) (load e) z.nu z.stiffness z.duration := by
  obtain ⟨hd,hf,hs,_⟩ := TrackingLens.app_shear e q
  refine ⟨TrackingLens.app_closed e hq,TrackingLens.app_storage e q,?_,hf,hs⟩
  rw [release,square_decay,amp,mul_pow,Real.sq_sqrt (amount_pos e).le,hd]
  ring

theorem as_eight (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid) :
    book e q d = lift (meshStep z.duration d.n) d.m d.n d.j (heaters e q) :=
  factorization (aligned e hq) (amp_pos e) (load_pos e) (rig e).d.viscosity.le
    (rig e).d.stiffness.le (div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps))
    d.layers d.steps (last_step d.steps) d.j

theorem actual (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid) :
    output e d = sumError (book e q d) :=
  (increment_sum (aligned e hq) (amp_pos e) (mesh_pos e d).le (rig e).d.viscosity.le
    (rig e).d.stiffness.le (div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps))
    d.steps (last_step d.steps) d.j).symm

theorem sums (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid) :
    (∑ i, book e q d i) = Balance.reading (series e d) d.n (Rail.AppMaterial.read e q) :=
  (signed (aligned e hq) (amp_pos e) (mesh_pos e d).le (rig e).d.viscosity.le
    (rig e).d.stiffness.le (div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps))
    d.steps (last_step d.steps) d.j).1

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.amp_pos
#print axioms Kasumi.Impact.Port.SurveyApp.load_pos
#print axioms Kasumi.Impact.Port.SurveyApp.mesh_pos
#print axioms Kasumi.Impact.Port.SurveyApp.aligned
#print axioms Kasumi.Impact.Port.SurveyApp.as_eight
#print axioms Kasumi.Impact.Port.SurveyApp.actual
#print axioms Kasumi.Impact.Port.SurveyApp.sums
