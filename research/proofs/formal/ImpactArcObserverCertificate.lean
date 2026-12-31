import ImpactArcObserverLimits

/-! A finite certificate for all control volumes after a single adaptive noisy run. Equality holds for the actual attainable sets. The numerical endpoints used to compute all sharp bounds come from the same four measurements. -/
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

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

variable (e : Stream) {ε q : ℝ} {A B : Set Plane}
variable {Z Y : Set (Report (scene f c h v))}

def numerical (T : Set Plane) [Fintype T] (Y : Set (Report (scene f c h v))) [Fintype Y]
    (ε : ℝ) :=
  let R := jets v T
  let C := values f c h v Y
  let W := feasibleRates f c h v P e ε
  T.ncard + Y.ncard ≤ 4 ∧ tests T ≤ 584 ∧
  W = tested r R C ε ∧ (sInf W,sSup W) = limits r R C ε ∧
  archives f c h v P e ε T Y

theorem certificate (he : bounded ε e) (hs : scanned f c h v P e ⊆ positive) :
    ∃ T ⊆ scanned f c h v P e, ∃ Y ⊆ received f c h v P e,
      ∃ _inst : Fintype T, ∃ _meas : Fintype Y, numerical f c h v P e T Y ε := by
  obtain ⟨T,hT,Y,hY,h₄,hf,ha,inst,ht,hw⟩ := finite_data f c h v P e he hs
  letI := hf.fintype
  refine ⟨T,hT,Y,hY,inst,inferInstance,h₄,ht,hw,?_,ha⟩
  rw [hw]
  apply finite_limits
  · rw [←hw]
    exact ⟨_,nominal f c h v P e he⟩
  rw [←hw]
  exact contained_rates f c h v P e

theorem rate_maximum (he : bounded ε e) (hs : scanned f c h v P e ⊆ positive) (x d : ℝ) :
    let W := feasibleRates f c h v P e ε
    (∀ q ∈ W, |x-q| ≤ d) ↔ |x - (sInf W + sSup W)/2| + (sSup W - sInf W)/2 ≤ d := by
  intro W
  obtain ⟨ho,hc⟩ := closed_rates f c h v P e he hs
  constructor
  · intro hh
    have hx : W ⊆ {q | |x-q| ≤ d} := fun q hq => hh q hq
    have hu := closure_minimal hx (isClosed_le (by fun_prop) continuous_const)
    have hb : Icc (sInf W) (sSup W) ⊆ {q | |x-q| ≤ d} := hc ▸ hu
    have hl := abs_le.mp (show |x-sInf W| ≤ d from hb (left_mem_Icc.mpr ho))
    have hr := abs_le.mp (show |x-sSup W| ≤ d from hb (right_mem_Icc.mpr ho))
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [hl.2,hr.1]
  intro hh q hq
  have hb : q ∈ Icc (sInf W) (sSup W) := hc ▸ (show q ∈ closure W from subset_closure hq)
  rw [←le_sub_iff_add_le,abs_le] at hh
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,hb.1,hb.2]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.certificate
#print axioms Kasumi.Impact.Atlas.ArcObserver.rate_maximum
