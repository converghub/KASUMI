import ImpactCylinderRimSafety

/-! Each transverse speed has an exact scalar confidence set, including
large speeds. No linearization of the unknown denominator is used. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def driftIndex (k : Bool) : Four := if k then 0 else 1
def gainIndex (k : Bool) : Four := if k then 2 else 3
def driftAxis (k : Bool) : Axis := if k then 1 else 2

theorem drift_ne_gain (k : Bool) : driftIndex k ≠ gainIndex k := by
  cases k <;> decide

theorem gain_positive (k : Bool) {h T : ℝ} (hh : 0 < h) (hs : h ≤ c.R/2) (hT : 0 < T) :
    0 < packet c v T h (gainIndex k) := by
  obtain ⟨hl,hu⟩ := aperture_gains hh hs hT
  cases k
  · exact hl
  exact hl.trans hu

theorem drift_identity (k : Bool) (h T : ℝ) :
    packet c v T h (driftIndex k) = packet c v T h (gainIndex k) * v (driftAxis k) := by
  cases k <;> rfl

theorem dual_bound {x y ε : ℝ} (h : |x| + |y| ≤ ε) (a : ℝ) :
    |x - y*a| ≤ ε * max 1 |a| := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hz := le_max_left 1 |a|
  calc
    _ ≤ |x| * max 1 |a| + |y| * max 1 |a| := add_le_add
      (le_mul_of_one_le_right (abs_nonneg _) hz) (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h (zero_le_one.trans hz)

variable {r c v} {d : Arc} {T h L ε : ℝ} {s : Quartet}

theorem drift_diamond (k : Bool) (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (he : fitsReadings r f c d v T h ε s) :
    let j := gainIndex k
    let w := packet c v T h j
    |demix s (driftIndex k) - w * v (driftAxis k)| + |demix s j - w| ≤ ε := by
  have hb := transverse_diamonds (s - meter r f c d v T h ∘ bipolar) he
  rw [demix_sub,exact_packet f v hh hs hd hT ht] at hb
  dsimp only
  rw [← drift_identity]
  cases k
  · exact hb.2
  exact hb.1

theorem attain_axis (k : Bool) (u : ℝ) (hh : 0 < h)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hs : InteriorData d T h L ε s)
    (j : Four) (t : ℝ) (he : |t| ≤ ε)
    (hq : adjust (demix s) j t (driftIndex k) = adjust (demix s) j t (gainIndex k) * u) :
    ∃ g w, Aperture g d h L ∧ fitsReadings r f g d w T h ε s ∧ w (driftAxis k) = u := by
  obtain ⟨g,w,hg,hw⟩ := aperture_of_data hh hT (adjust_inside hh hs j he)
  have hz : h ≤ g.R/2 := by linarith [hg.lower]
  refine ⟨g,w,hg,fun i => ?_,?_⟩
  · change |s i - (meter r f g d w T h ∘ bipolar) i| ≤ ε
    rw [meter_eq f _ hh hz hg.upper.le hT ht,bipolar_rows,hw,adjust_signal]
    exact he
  rw [← hw,drift_identity] at hq
  exact mul_left_cancel₀ (gain_positive g w k hh hz hT).ne' hq

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.drift_ne_gain
#print axioms Kasumi.Impact.Atlas.Cylinder.gain_positive
#print axioms Kasumi.Impact.Atlas.Cylinder.drift_identity
#print axioms Kasumi.Impact.Atlas.Cylinder.dual_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.drift_diamond
#print axioms Kasumi.Impact.Atlas.Cylinder.attain_axis
