import traction_line
import traction_evolution

/-! Four readings, two one-sided derivative variation bounds, and no
reference trajectory. This is an exclusion test. An inconclusive
observation cannot certify existence of a motion. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

structure Reading where
  h : ℝ
  ux0 : ℝ
  ux_y : ℝ
  uy0 : ℝ
  uy_x : ℝ
  epsilon : ℝ
  Kx : ℝ
  Ky : ℝ

namespace Reading

def increment (r : Reading) := r.ux_y - r.ux0 + (r.uy_x - r.uy0)
def allowance (r : Reading) := 4*r.epsilon + (r.Kx+r.Ky)*r.h^2/2
def excess (r : Reading) := |r.increment| - r.allowance
def lowerBound (r : Reading) := max 0 (r.excess / r.h)

structure Fits (r : Reading) (p : Vec) (u : Vec → Vec) : Prop where
  step : 0 < r.h
  Kx : 0 ≤ r.Kx
  Ky : 0 ≤ r.Ky
  x0 : |r.ux0 - u p 0| ≤ r.epsilon
  y0 : |r.uy0 - u p 1| ≤ r.epsilon
  xy : |r.ux_y - u (p + r.h • (Pi.single 1 1 : Vec)) 0| ≤ r.epsilon
  yx : |r.uy_x - u (p + r.h • (Pi.single 0 1 : Vec)) 1| ≤ r.epsilon
  dx : ∀ s ∈ Icc (0:ℝ) r.h,
    |spatial u (p + s • (Pi.single 1 1 : Vec)) 0 1 - spatial u p 0 1| ≤ r.Kx*s
  dy : ∀ s ∈ Icc (0:ℝ) r.h,
    |spatial u (p + s • (Pi.single 0 1 : Vec)) 1 0 - spatial u p 1 0| ≤ r.Ky*s

end Reading

variable {r : Reading} {p : Vec} {u : Vec → Vec}

theorem reading_error (hu : ContDiff ℝ 1 u) (hr : r.Fits p u) :
    |r.increment - r.h * (spatial u p 0 1 + spatial u p 1 0)| ≤ r.allowance := by
  have hx := abs_le.mp (line_error hu p 0 1 hr.step hr.Kx hr.dx)
  have hy := abs_le.mp (line_error hu p 1 0 hr.step hr.Ky hr.dy)
  unfold Reading.increment Reading.allowance
  rw [abs_le]
  constructor <;> linarith only [hx,hy,abs_le.mp hr.x0,abs_le.mp hr.y0,
    abs_le.mp hr.xy,abs_le.mp hr.yx]

theorem reading_lower (hu : ContDiff ℝ 1 u) (hr : r.Fits p u) :
    r.lowerBound ≤ |spatial u p 0 1 + spatial u p 1 0| := by
  obtain ⟨hl,hh⟩ := abs_le.mp (reading_error hu hr)
  apply max_le (abs_nonneg _)
  rw [div_le_iff₀ hr.step,Reading.excess,sub_le_iff_le_add,abs_le]
  constructor <;> linarith only [hl,hh,
    mul_le_mul_of_nonneg_right (le_abs_self (spatial u p 0 1 + spatial u p 1 0)) hr.step.le,
    mul_le_mul_of_nonneg_right (neg_le_abs (spatial u p 0 1 + spatial u p 1 0)) hr.step.le]

theorem reading_excludes (hu : ContDiff ℝ 1 u) (hr : r.Fits p u)
    (hp : p ∈ threePhase.region) (hy : p 1 = 0 ∨ p 1 = -1) (he : 0 < r.excess)
    {m : Motion} {c T ε : ℝ} (hT : 0 < T) (h : m.Balance threePhase c T ε)
    (hi : EqOn (m.pos 0) id threePhase.region) (hv : EqOn (m.vel 0) u threePhase.region) :
    ¬ SmoothStart m threePhase := by
  intro hc
  have hh := face_condition h hT hc hi hu hv p hp hy
  unfold shearSpeed at hh
  have hl := reading_lower hu hr
  rw [show spatial u p 0 1 + spatial u p 1 0 = 0 by linarith only [hh],abs_zero] at hl
  exact (not_lt.mpr hl) (lt_of_lt_of_le (div_pos he hr.step) (le_max_right _ _))

def sample : Reading := ⟨1/8,0,9/64,0,0,1/1024,2,0⟩

theorem sample_values :
    sample.increment = 9/64 ∧ sample.allowance = 5/256 ∧ sample.excess = 31/256 ∧
      sample.lowerBound = 31/32 := by
  norm_num [sample,Reading.lowerBound,Reading.excess,Reading.increment,Reading.allowance]
  rw [abs_of_nonneg (by norm_num)]
  norm_num

theorem sample_possible :
    ∃ u : Vec → Vec, ContDiff ℝ 1 u ∧ sample.Fits 0 u := by
  let g := fun y : ℝ => y+y^2
  have hg : ContDiff ℝ 1 g := contDiff_id.add (contDiff_id.pow 2)
  have hd (y : ℝ) : deriv g y = 1+2*y := by
    simp [g]
  refine ⟨Drift.cross g,Drift.cross_smooth hg,?_⟩
  constructor
  · norm_num [sample]
  · norm_num [sample]
  · norm_num [sample]
  · norm_num [sample,Drift.cross,g]
  · norm_num [sample,Drift.cross,g,Pi.single_apply]
  · norm_num [sample,Drift.cross,g]
  · norm_num [sample,Drift.cross,g,Pi.single_apply]
  · intro s hs
    simp only [Drift.cross_gradient hg,hd]
    have hn := hs.1
    norm_num [sample,abs_of_nonneg hn]
    rw [abs_of_nonneg (by linarith)]
  · intro s _
    simp [Drift.cross_gradient hg,sample]

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.reading_error
#print axioms Kasumi.FreeBoundary.Traction.reading_lower
#print axioms Kasumi.FreeBoundary.Traction.reading_excludes
#print axioms Kasumi.FreeBoundary.Traction.sample_values
#print axioms Kasumi.FreeBoundary.Traction.sample_possible
