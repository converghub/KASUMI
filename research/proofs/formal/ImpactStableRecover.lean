import ImpactStableIntegral

/-! Sharp set identification and minimax recovery in a three-dimensional solution with five positive sources. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

theorem positive_solid (r : Rig) : 0 < (r.material true).p := by
  rw [(r.fits true).pressure,r.pressure]
  exact (Crossing.up r.p).pressure

abbrev Models (r : Rig) := Choice r (positive_solid r)

def floor (r : Rig) (f : Profile) (φ : Scalar) :=
  Rail.heats r f φ 0 - reference r * exposure r φ
def width (r : Rig) (φ : Scalar) := cap r * exposure r φ
def middle (r : Rig) (f : Profile) (φ : Scalar) := floor r f φ + width r φ/2

theorem wide (h : Sees r φ) : 0 < width r φ := mul_pos (cap_pos r) (strictly_seen h)

theorem affine (h : Sees r φ) (q : ℝ) :
    heats r f φ q 0 = floor r f φ + q * exposure r φ := by
  rw [shock_shift f h,floor]
  ring

theorem attainable (h : Sees r φ) (x : ℝ) :
    (∃ w : Models r, heats r f φ (heat w) 0 = x) ↔
      x ∈ Ioo (floor r f φ) (floor r f φ + width r φ) := by
  have hp := strictly_seen h
  constructor
  · rintro ⟨w,rfl⟩
    rw [affine f h,width]
    have hw : heat w ∈ Ioo 0 (cap r) := heat_mem w
    exact ⟨lt_add_of_pos_right _ (mul_pos hw.1 hp),
      add_lt_add_left (mul_lt_mul_of_pos_right hw.2 hp) _⟩
  intro hx
  have hq : (x-floor r f φ)/exposure r φ ∈ Ioo 0 (cap r) := by
    refine ⟨div_pos (sub_pos.mpr hx.1) hp,(div_lt_iff₀ hp).mpr ?_⟩
    rw [←width]
    linarith [hx.2]
  obtain ⟨w,hw⟩ := (exact_choice (positive_solid r) _).mpr hq
  exact ⟨w,by rw [affine f h,hw,div_mul_cancel₀ _ hp.ne',add_sub_cancel]⟩

theorem minimax (h : Sees r φ) (y radius : ℝ) :
    (∀ w : Models r, |heats r f φ (heat w) 0-y| ≤ radius) ↔
      |y-middle r f φ| + width r φ / 2 ≤ radius := by
  have e := Interface.Germ.open_minimax
    (lt_add_of_pos_right (floor r f φ) (wide h)) y radius
  rw [show (floor r f φ+(floor r f φ+width r φ))/2 = middle r f φ by unfold middle; ring,
      add_sub_cancel_left] at e
  rw [←e]
  constructor
  · intro H x hx
    obtain ⟨w,rfl⟩ := (attainable f h x).mpr hx
    exact H w
  exact fun H w => H _ ((attainable f h _).mp ⟨w,rfl⟩)

theorem best (h : Sees r φ) (y : ℝ) :
    (∀ w : Models r, |heats r f φ (heat w) 0-y| ≤ width r φ / 2) ↔
      y = middle r f φ := by
  rw [minimax f h]
  simp [sub_eq_zero]

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.positive_solid
#print axioms Kasumi.Impact.Atlas.Rail.Stability.wide
#print axioms Kasumi.Impact.Atlas.Rail.Stability.affine
#print axioms Kasumi.Impact.Atlas.Rail.Stability.attainable
#print axioms Kasumi.Impact.Atlas.Rail.Stability.minimax
#print axioms Kasumi.Impact.Atlas.Rail.Stability.best
