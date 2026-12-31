import ImpactArcObserverNear

/-! The mixed-state jet has free derivative. Undoing the tilt does not require the residual derivative to obey the thermodynamic sign condition. Only the true derivative at positive specific volume has to obey it. -/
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

variable {p : Plane} {F G : Plane → ℝ} {A V : Set Plane} {a u P T : ℝ}

def value (b : Sample) (a u : ℝ) := b.u + a^2 * (u - mid)
def trial (i : Four.Site) := central (Four.trial i).U (Four.trial i).P (Four.trial i).T

theorem at_center (b : Sample) (a u P T : ℝ) :
    scaled b a (central u P T) =
      ⟨b.x,value b a u,b.d + a • (slope P T - base)⟩ := by
  simp [scaled,central,position,value]

theorem increasing_value (b : Sample) (ha : 0 < a) : StrictMono (value b a) := by
  intro _ _ h
  exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (sq_pos_of_pos ha)) _

theorem unscale (b : Sample) (ha : 0 < a) (j : Sample) (he : j.x = b.x) :
    ∃ u P T, scaled b a (central u P T) = j := by
  let L := base + a⁻¹ • (j.d - b.d)
  refine ⟨mid + (j.u - b.u) / a^2,-L (pair 1 0),L (pair 0 1),?_⟩
  have hv : value b a (mid + (j.u - b.u) / a^2) = j.u := by
    rw [value,add_sub_cancel_left,mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'),add_sub_cancel]
  have hd : b.d + a • (L - base) = j.d := by
    rw [show L = base + _ from rfl,add_sub_cancel_left,smul_inv_smul₀ ha.ne',add_sub_cancel]
  rw [at_center,←slope_full L,hv,hd,←he]

theorem middle (b : Sample) (a : ℝ)
    (hl : allowed F A V (scaled b a (central (30 - 4/5) 10 2)))
    (hr : allowed F A V (scaled b a (central 30 10 2))) (hu : u ∈ Ioo (30 - 4/5) 30) :
    allowed F A V (scaled b a (central u 10 2)) := by
  rw [at_center] at hl hr ⊢
  refine ⟨hl.1,hl.2.1,hl.2.2.1,fun y hy => ?_⟩
  have hm : Monotone (value b a) := fun _ _ ht =>
    add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (sq_nonneg a)) _
  have h₁ := (hl.2.2.2 y hy).1
  have h₂ := (hr.2.2.2 y hy).2
  simp only [linked,gap,sub_pos] at h₁ h₂ ⊢
  exact ⟨h₁.trans_le (hm hu.1.le),(add_le_add_right (hm hu.2.le) _).trans_lt h₂⟩

structure Ready (F : Plane → ℝ) (p : Plane) (A V : Set Plane) (a : ℝ) : Prop where
  origin : p ∈ positive
  remote : p ∉ A
  compact : IsCompact A
  positiveSites : A ⊆ positive
  law : Envelope.Stable F
  scale : 0 < a
  rows : ∀ i, allowed F A V (scaled (germAt F p) a (row i))
  tests : ∀ i, allowed F A V (scaled (germAt F p) a (trial i))
  sweep : ∀ u ∈ Ioo (30 - 4/5) 30, allowed F A V (scaled (germAt F p) a (central u 10 2))

theorem small_scale (hF : Envelope.Stable F) (hp : p ∈ positive) (hn : p ∉ A)
    (hc : IsCompact A) (hs : A ⊆ positive) (hV : V ∈ 𝓝 p) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Ready F p A V a := by
  have h (j : Sample) := (eventual_allowed hF hp hn hc hs hV j).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr fun i => h (row i),eventually_all.mpr fun i => h (trial i),
    h (central (30 - 4/5) 10 2),h (central 30 10 2)] with a ha hr ht hl hu
  exact ⟨hp,hn,hc,hs,hF,ha,hr,ht,fun _ h => middle _ _ hl hu h⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.at_center
#print axioms Kasumi.Impact.Atlas.ArcObserver.increasing_value
#print axioms Kasumi.Impact.Atlas.ArcObserver.unscale
#print axioms Kasumi.Impact.Atlas.ArcObserver.middle
#print axioms Kasumi.Impact.Atlas.ArcObserver.small_scale
