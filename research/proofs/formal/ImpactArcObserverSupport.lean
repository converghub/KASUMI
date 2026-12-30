import ImpactArcObserverProjection

/-! Sharp supported contrasts and simultaneous error for each fixed realized branch. The estimate uses the midpoint of the feasible rate closure, so asymmetric clipping and large measurement errors are included. -/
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

open Control Film
variable {I : Type} [Fintype I] {E : Experiment I}
variable (U : Region E) (D α β τ σ : ℝ) {W Y : Set ℝ}

def centre (α β l u : ℝ) := α + β * ((l+u)/2)
def uncertainty (β l u : ℝ) := β * ((u-l)/2)

theorem closed_image {l u : ℝ} (hb : 0 ≤ β) (h : l ≤ u) :
    project U D α β τ σ (Icc l u) =
      surround U D (centre α β l u) (uncertainty β l u) τ σ := by
  ext m
  constructor
  · rintro ⟨q,hq,x,t,hx,ht,rfl⟩
    refine ⟨α + β*q - centre α β l u,x,t,?_,hx,ht,by rw [add_sub_cancel]⟩
    rw [abs_le,centre,uncertainty]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hq.1 hb,
      mul_le_mul_of_nonneg_left hq.2 hb]
  rintro ⟨z,x,t,hz,hx,ht,rfl⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  rcases hb.eq_or_lt with h₀|hp
  · subst β
    have he : z = 0 := by simpa only [uncertainty,zero_mul,abs_nonpos_iff] using hz
    exact ⟨l,⟨le_rfl,h⟩,x,t,hx,ht,by simp [centre,he]⟩
  let q := (l+u)/2 + z / β
  have he : β*q = β*((l+u)/2) + z := by
    rw [show q = _ from rfl,mul_add,mul_div_cancel₀ _ hp.ne']
  refine ⟨q,⟨?_,?_⟩,x,t,hx,ht,by rw [he,centre,add_assoc]⟩
  · apply le_of_mul_le_mul_left _ hp
    unfold uncertainty at hl
    rw [he]
    linarith only [hl]
  apply le_of_mul_le_mul_left _ hp
  unfold uncertainty at hu
  rw [he]
  linarith only [hu]

def precise (W : Set ℝ) :=
  let l := sInf W
  let u := sSup W
  let Q := centre α β l u
  let H := uncertainty β l u
  let T := project U D α β τ σ W
  let M := Calorimetry.entries U D Q 0 0
  (∑ i, M i) = D + faceInput U ∧
  encloses T M (max H (τ+σ)) ∧
  (∀ d, (∃ y, encloses T y d) ↔ max H (τ+σ) ≤ d) ∧
  (∀ y d, encloses T y d ↔ ∀ i, |y i - M i| + widths H τ σ i ≤ d) ∧
  (∀ w a d, Calorimetry.covers T w a d ↔
    |a - w ⬝ᵥ M| + Calorimetry.radius w H τ σ ≤ d)

theorem sharp_support (hb : 0 ≤ β) (ht : 0 ≤ τ) (hs : 0 ≤ σ)
    (hle : sInf W ≤ sSup W) (hc : closure W = Icc (sInf W) (sSup W)) :
    precise U D α β τ σ W := by
  have hh : 0 ≤ uncertainty β (sInf W) (sSup W) :=
    mul_nonneg hb (div_nonneg (sub_nonneg.mpr hle) two_pos.le)
  have ha := best U D (centre α β (sInf W) (sSup W)) hh ht hs
  have he := closed_image U D α β τ σ hb hle
  unfold precise
  have hv (y : Table) (d : ℝ) := project_sup U D α β τ σ (W := W) y d
  have hw (w : Table) (a d : ℝ) := project_weights U D α β τ σ (W := W) w a d
  simp only [hv,hw,hc,he]
  exact ⟨total_entries _ _ _ _ _,ha.1,ha.2,components U D _ hh ht hs,
    fun w => weighted_iff U D _ w hh ht hs⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.closed_image
#print axioms Kasumi.Impact.Atlas.ArcObserver.sharp_support
