import ImpactArcObserverTriangle

/-! A physically informative signed gauge with a bounded nonzero realized error. Its closed interval cuts one end of the open material interval. Both signs of the aperture are allowed. -/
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

variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S)
variable (m : Models r) (s : Gauge (scene f c h m)) (a : ℝ)

def bias := aperture f c h m s * (-(3/8) * width r a)
def tolerance := |aperture f c h m s| * (7/8 * width r a)
def shifted : Report (scene f c h m) := (s,display s m.F + bias f c h m s a)
def clipped (m : Models r) (a : ℝ) :=
  Ioc (Rail.Stability.heat m - width r a) (Rail.Stability.heat m + width r a / 2)

def runThree : Protocol (scene f c h m) :=
  .inspect (probeAt (hidden r) a .A) fun _ =>
  .inspect (probeAt (hidden r) a .B) fun _ =>
  .inspect (probeAt (hidden r) a .C) fun _ =>
  .measure s fun _ => .stop

def perturbation : Stream := fun _ => bias f c h m s a

theorem calibrated (ha : 0 < a) (hg : gain f c h m s ≠ 0) :
    0 < tolerance f c h m s a ∧
    (∀ i, |perturbation f c h m s a i| < tolerance f c h m s a) ∧
    strip f c h m (tolerance f c h m s a) (shifted f c h m s a) =
      Icc (Rail.Stability.heat m - 5/4 * width r a)
        (Rail.Stability.heat m + width r a / 2) := by
  have hn : aperture f c h m s ≠ 0 := (aperture_zero f c h m s).not.mp hg
  have hw := width_pos r ha
  have hp := abs_pos.mpr hn
  refine ⟨mul_pos hp (by positivity),fun _ => ?_,?_⟩
  · rw [perturbation,bias,tolerance,abs_mul,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 3/8),abs_of_pos hw]
    exact mul_lt_mul_of_pos_left (by linarith) hp
  have hz : shifted f c h m s a ∈ active f c h m {shifted f c h m s a} := ⟨rfl,hn⟩
  rw [strip_interval f c h m hz]
  have hc : midpoint f c h m (shifted f c h m s a) =
      Rail.Stability.heat m - 3/8 * width r a := by
    simp only [midpoint,shifted,bias,scalar]
    rw [div_eq_iff hn]
    ring
  rw [low,high,hc]
  simp only [tolerance,shifted,mul_div_cancel_left₀ _ hp.ne']
  ring_nf

theorem ran_three (ha : 0 < a) :
    scanned f c h m (runThree f c h m s a) (perturbation f c h m s a) =
      triangle (hidden r) a ∧
    received f c h m (runThree f c h m s a) (perturbation f c h m s a) =
      {shifted f c h m s a} := by
  constructor
  · exact three_settings _ ha
  ext z
  simp [received,reports,runThree,perturbation,shifted]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.calibrated
#print axioms Kasumi.Impact.Atlas.ArcObserver.ran_three
