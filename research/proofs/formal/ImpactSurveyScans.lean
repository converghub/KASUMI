import ImpactSurveyLedger
import ImpactOpticsBroad

/-! Two alternatives for the same translating experiment. The thermal-only design uses five exterior heat flux integrals with work removed. The mixed one uses the first two and three comparison outputs. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}

open LensExact
def scans (e : Legal z) (q : ℝ) (hp : 0 < p) (i : Fin 5) :=
  TrackingLens.signal e q (layout (shape broad_legal) hp i)

def streams (e : Legal z) (q : ℝ) (hp : 0 < p) : Design.Channel → ℝ
  | .flat => scans e q hp 0
  | .wide => scans e q hp 1
  | .output d => output e d

def readings (e : Legal z) (q : ℝ) (hp : 0 < p) : Heat :=
  streams e q hp ∘ Design.plan z.duration

theorem calibrated (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (hp : 0 < p) :
    scans e q hp = simulate (embed (geometry broad)) p (heaters e q) := by
  rw [←shape_modes broad_legal,←forward _ hp (vessel e.2.2.2)]
  funext i
  rw [scans,app_response e hq]
  rfl

theorem response (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (hp : 0 < p) :
    streams e q hp = Design.response z.duration p (heaters e q) := by
  funext i
  cases i with
  | flat =>
    rw [streams,calibrated e hq,Design.response]
    let x := heaters e q
    change x 0+x 1+x 2+x 3+x 4 = x 0+Design.distribution x
    unfold Design.distribution
    ring
  | wide =>
    rw [streams,calibrated e hq,Design.response]
    let x := heaters e q
    change x 0+x 1+x 2+x 3+x 4+p*(x 1+x 2+x 3+x 4) = x 0+(1+p)*Design.distribution x
    unfold Design.distribution
    ring
  | output d =>
    rw [streams,actual e hq,as_eight e hq,total]
    rfl

theorem thermal (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) :
    Optics.recoverHeat (Optics.castRows broadRows) 3
      (scans e q (by norm_num : (0:ℝ) < 3)) = heaters e q := by
  rw [calibrated e hq,Optics.undo_broad]

theorem thermal_bound (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) {y : Heat}
    (hy : ∀ i, |y i-scans e q (by norm_num : (0:ℝ) < 3) i| ≤ t)
    (d : Grid) (i : Fin 8) :
    |lift (meshStep z.duration d.n) d.m d.n d.j
      (Optics.recoverHeat (Optics.castRows broadRows) 3 y) i-book e q d i| ≤ 5/3*t := by
  rw [as_eight e hq]
  rw [calibrated e hq] at hy
  exact Optics.all_broad (duration_pos e) hy d i

theorem combined (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (hp : 0 < p) :
    Design.result z.duration p (readings e q hp) = book e q := by
  rw [readings,response e hq hp]
  funext d
  rw [as_eight e hq]
  exact congrArg (lift _ _ _ _) (Design.solve_system (duration_pos e) hp _)

theorem combined_bound (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (hp : 0 < p)
    (ht : 0 ≤ t) (hr : 0 ≤ r) {y : Heat}
    (hy : ∀ i, |y i-readings e q hp i| ≤ Design.charge t r (Design.plan z.duration i))
    (d : Grid) (i : Fin 8) :
    |Design.result z.duration p y d i-book e q d i| ≤ Design.ceiling p t r := by
  rw [as_eight e hq]
  unfold readings at hy
  rw [response e hq hp] at hy
  exact Design.any_grid (duration_pos e) hp ht hr hy d i

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.calibrated
#print axioms Kasumi.Impact.Port.SurveyApp.response
#print axioms Kasumi.Impact.Port.SurveyApp.thermal
#print axioms Kasumi.Impact.Port.SurveyApp.thermal_bound
#print axioms Kasumi.Impact.Port.SurveyApp.combined
#print axioms Kasumi.Impact.Port.SurveyApp.combined_bound
