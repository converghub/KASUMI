import ImpactStableTag
import ImpactGermMixed
import ImpactMeasureHistory
import ImpactAtlasFive

/-! A variable-speed, variable-strength tagged solid shock contributes one weighted evaluation at its mixed state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {F G : Plane → ℝ} {S : Set Plane} {t : ℝ}
variable {x : X} {l r : Body} {g : Graph} {ν : Vec} {a b c h D : ℝ}

structure Site where
  mass : ℝ
  state : Plane

def inactive : Site := ⟨0,Envelope.pair 1 0⟩

def sample (l r : Body) (x : X) (ν : Vec) (D c h a b : ℝ) : Site :=
  ⟨c * |Interface.rate l x ν D|, encode h (Interface.Germ.mixed l r x ν D a b)⟩

def split (l r : Body) (x : X) (ν : Vec) (D c a b : ℝ) (u : Interface.Caloric) :=
  physical c (Interface.isentropic l r x ν D u a b) (Interface.heating l r x ν D u a b) 0 0 0

def move (q : Rates) (d : ℝ) : Rates := {q with work := q.work + d, shock := q.shock - d}

theorem positive_sample (hf : Envelope.Stable F) (hh : 0 < h) (hc : 0 < c)
    (hs : Interface.SolidFront l r x ν D (tagged hf hh) a b) :
    0 < (sample l r x ν D c h a b).mass ∧
      (sample l r x ν D c h a b).state ∈ positive :=
  ⟨mul_pos hc (abs_pos.mpr hs.crossing),Interface.Germ.mixed_positive hs⟩

theorem tagged_match (hf : Envelope.Stable F) (hg : CompatibleLaw t cone positive S F G)
    (hh : 0 < h) {τ s : ℝ} (hs : encode h (τ,s) ∈ S) :
    Interface.Germ.Agrees (tagged hf hh) (tagged (fun p hp => (hg.stable p hp).1) hh) τ s :=
  (hg.traces _ hs).comp_tendsto (smooth_encode h).continuous.continuousAt

theorem gain (hf : Envelope.Stable F) (hg : Envelope.Stable G) (hh : 0 < h)
    (hs : Interface.SolidFront l r x ν D (tagged hf hh) a b)
    (hs' : Interface.SolidFront l r x ν D (tagged hg hh) a b) :
    split l r x ν D c a b (tagged hg hh) =
      move (split l r x ν D c a b (tagged hf hh))
        ((sample l r x ν D c h a b).mass * (G-F) (sample l r x ν D c h a b).state) := by
  have hq := (Interface.solid_thermal hs).symm.trans (Interface.solid_thermal hs')
  rw [Interface.Germ.mixed_heat hs,Interface.Germ.mixed_heat hs'] at hq
  rw [split,split,Interface.Germ.mixed_heat hs,Interface.Germ.mixed_heat hs']
  simp only [physical,move,sample,tagged,Pi.sub_apply,Rates.mk.injEq,true_and,and_true] at hq ⊢
  constructor
  · linear_combination -c * hq
  ring

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.positive_sample
#print axioms Kasumi.Impact.Atlas.Calorimetry.tagged_match
#print axioms Kasumi.Impact.Atlas.Calorimetry.gain
