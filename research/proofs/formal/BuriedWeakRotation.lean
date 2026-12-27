import BuriedWeakVorticity

/-! Independent identification from the two signed third components of the regular vorticity traces. The shear amplitude cancels. The calibration is specific to this solution family. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def rotationRatio (p : ℝ) := (3*p+1)/(p+3)
def pressureFromRatio (R : ℝ) := (3*R-1)/(3-R)
def heatFromRatio (i : I) (R : ℝ) := j i*(R-1)^2/(3-R)

theorem ratio_interval (h : Admits a p) : 1 < rotationRatio p ∧ rotationRatio p < 3 := by
  have hd : 0 < p+3 := by linarith only [strong h]
  rw [rotationRatio,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> linarith only [strong h]

theorem ratio_model (h : Admits a p) (ha : P.α ≠ 0) :
    (P.α*compressed p)/(P.α*upstream p) = rotationRatio p := by
  have hp := positive h
  have hd := sub_pos.mpr (strong h)
  unfold rotationRatio compressed upstream
  field_simp
  ring

theorem ratio_pressure (h : Admits a p) : pressureFromRatio (rotationRatio p) = p := by
  have hd := sub_pos.mpr (ratio_interval h).2
  rw [pressureFromRatio,div_eq_iff hd.ne']
  have hp := positive h
  unfold rotationRatio
  field_simp
  ring

theorem ratio_heat (h : Admits a p) (i : I) :
    heatFromRatio i (rotationRatio p) = irreversible i p := by
  have hd := sub_pos.mpr (ratio_interval h).2
  rw [heatFromRatio,div_eq_iff hd.ne']
  have hp := positive h
  unfold rotationRatio irreversible rate
  field_simp
  ring

def SpinTrace (i : I) (σ m : ℝ) :=
  Tendsto (fun e => curlAt (eventState P T ξ) i e 2)
    (approach P (site ξ k.val) r (shock a (T.points.get k)) t u σ) (𝓝 m)

theorem transverse_limit (i : I) {σ m : ℝ} (h : CurlLimit P T ξ k r t u i σ m) :
    SpinTrace P T ξ k r t u i σ m :=
  ((continuous_apply (2:V)).tendsto _).comp h.2.1

theorem spin_unique (i : I) {σ m m' : ℝ} (h : CurlLimit P T ξ k r t u i σ m)
    (h' : SpinTrace P T ξ k r t u i σ m') : m'=m := by
  haveI := h.1
  exact tendsto_nhds_unique h' (transverse_limit P T ξ k r t u i h)

theorem spin_calibration (i : I) {l q : ℝ}
    (h : Amplified P T ξ k r t u i) (ha : P.α ≠ 0)
    (hl : SpinTrace P T ξ k r t u i 1 l)
    (hq : SpinTrace P T ξ k r t u i (-1) q) :
    l ≠ 0 ∧ 1 < q/l ∧ q/l < 3 ∧
    pressureFromRatio (q/l) = T.points.get k ∧
    heatFromRatio i (q/l) = irreversible i (T.points.get k) := by
  rw [spin_unique P T ξ k r t u i h.1 hl,spin_unique P T ξ k r t u i h.2.1 hq,
    ratio_model P (ok T k) ha]
  have he := ratio_interval (ok T k)
  exact ⟨mul_ne_zero ha (rho_pre (strong (ok T k))).ne',he.1,he.2,
    ratio_pressure (ok T k),ratio_heat (ok T k) i⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.ratio_interval
#print axioms Kasumi.BuriedWeak.ratio_model
#print axioms Kasumi.BuriedWeak.ratio_pressure
#print axioms Kasumi.BuriedWeak.ratio_heat
#print axioms Kasumi.BuriedWeak.transverse_limit
#print axioms Kasumi.BuriedWeak.spin_unique
#print axioms Kasumi.BuriedWeak.spin_calibration
