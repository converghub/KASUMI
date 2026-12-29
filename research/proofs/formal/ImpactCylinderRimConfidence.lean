import ImpactCylinderRimVelocity

/-! A necessary and sufficient data test for each prescribed speed,
and finite error bars evaluated only from the measured quartet. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

variable {r c} {d : Arc} {T h L ε : ℝ} {s : Quartet}

theorem compatible_speed (k : Bool) (u : ℝ) (hh : 0 < h) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hs : InteriorData d T h L ε s) :
    (∃ g w, Aperture g d h L ∧ fitsReadings r f g d w T h ε s ∧ w (driftAxis k) = u) ↔
    |demix s (driftIndex k) - demix s (gainIndex k) * u| ≤ ε * max 1 |u| := by
  let x := demix s (driftIndex k)
  let a := demix s (gainIndex k)
  constructor
  · rintro ⟨g,w,hg,hw,rfl⟩
    have he := drift_diamond f k hh (by linarith [hg.lower]) hg.upper.le hT ht hw
    have hd := dual_bound he (w (driftAxis k))
    rwa [sub_mul,sub_sub_sub_cancel_right] at hd
  intro hu
  by_cases hx : |u| ≤ 1
  · rw [max_eq_left hx,mul_one] at hu
    have he : |a*u-x| ≤ ε := by rw [abs_sub_comm]; exact hu
    apply attain_axis f k u hh hT ht hs (driftIndex k) _ he
    simp [adjust,Pi.single_apply,(drift_ne_gain k).symm,x,a]
  have ht' : 0 < |u| := zero_lt_one.trans (lt_of_not_ge hx)
  rw [max_eq_right (le_of_not_ge hx)] at hu
  have hu' : u ≠ 0 := abs_pos.mp ht'
  have he : |x/u-a| ≤ ε := by
    rw [div_sub' hu',abs_div,div_le_iff₀ ht',mul_comm u a]
    exact hu
  apply attain_axis f k u hh hT ht hs (gainIndex k) _ he
  simp [adjust,Pi.single_apply,drift_ne_gain,x,a,div_mul_cancel₀ _ hu']

def speedError (s : Quartet) (k : Bool) (ε : ℝ) :=
  let a := demix s (gainIndex k)
  let u := demix s (driftIndex k) / a
  ε * max 1 |u| / (a-ε)

theorem reported_speed (k : Bool) (hh : 0 < h) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hc : Aperture c d h L) (he : fitsReadings r f c d v T h ε s)
    (ha : ε < demix s (gainIndex k)) :
    |recoveredDrift (demix s) (driftAxis k) - v (driftAxis k)| ≤ speedError s k ε := by
  let a := demix s (gainIndex k)
  let b := packet c v T h (gainIndex k)
  let x := demix s (driftIndex k)
  let u := v (driftAxis k)
  have hl : h ≤ c.R/2 := by linarith [hc.lower]
  have hd : |x-b*u| + |a-b| ≤ ε := drift_diamond f k hh hl hc.upper.le hT ht he
  have hb : 0 < b := gain_positive c v k hh hl hT
  have hm : |a-b| ≤ ε := (le_add_of_nonneg_left (abs_nonneg _)).trans hd
  have hp : 0 < a := (abs_nonneg _).trans_lt (hm.trans_lt ha)
  have he' := dual_bound hd (x/a)
  have hz : x-b*u - (a-b)*(x/a) = b*(x/a-u) := by field_simp; ring
  rw [hz,abs_mul,abs_of_pos hb] at he'
  have hv : recoveredDrift (demix s) (driftAxis k) = x/a := by cases k <;> rfl
  rw [hv]
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right
    (show a-ε ≤ b by linarith [abs_le.mp hm]) (abs_nonneg _)) he'

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.compatible_speed
#print axioms Kasumi.Impact.Atlas.Cylinder.reported_speed
