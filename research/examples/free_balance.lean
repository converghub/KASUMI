import free_pde

/-! Recover the moment and the two energy estimates from the weak equations.
The determinant can be arbitrarily close to zero on individual particles. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open MeasureTheory Set

variable {m : Motion} {b : Body} {c t : ℝ}

theorem transport_id (x : Vec) :
    m.transport id t x = 2 * sq (m.vel t x) := by
  simp [transport,sq]
  ring

theorem tension_id (x : Vec) : m.tension id t x = 4 * m.strain t x := by
  rw [tension,spatial_id,work_eye,strain]

theorem traction_id (x : Vec) :
    m.traction b c id t x = 3 * (m.compression b t x - m.ambient b c t x) := by
  rw [traction,spatial_id,trace_eye,mul_comm]

theorem moment_rate (hr : m.Regular b c t) (h : m.Momentum b c t) :
    HasDerivAt (m.moment b)
      (2 * m.kinetic b t - 4 * m.stored b t + 3 * m.internal b t - 3 * m.load b c t) t := by
  have hh := (h id contDiff_id).2.2
  simp only [id_eq,transport_id,tension_id,traction_id,integral_const_mul,
    integral_sub hr.compress hr.outside] at hh
  rw [mul_sub] at hh
  simpa only [moment,kinetic,stored,internal,load,sub_eq_add_neg,add_assoc] using hh

def volumeGap (m : Motion) (b : Body) (c t : ℝ) :=
  m.internal b t + m.load b c t - 2 * (b.base / dilation c t ^ 3)

theorem volume_cost (hp : 0 < dilation c t) {x : Vec} (hj : 0 < m.J t x) :
    m.compression b t x + m.ambient b c t x - 2 * (b.pressure / dilation c t ^ 3) =
    b.pressure * (m.J t x - dilation c t ^ 3)^2 / (m.J t x * dilation c t ^ 6) := by
  unfold compression ambient exterior
  field_simp
  ring

namespace Regular
theorem volume_eq (hr : m.Regular b c t) (hp : 0 < dilation c t) :
    m.volumeGap b c t =
    ∫ x, b.pressure * (m.J t x - dilation c t ^ 3)^2 / (m.J t x * dilation c t ^ 6) ∂b.vol := by
  have hi : Integrable (fun _ : Vec => 2 * (b.pressure / dilation c t ^ 3)) b.vol :=
    integrable_const _
  have hu : m.volumeGap b c t =
      ∫ x, m.compression b t x + m.ambient b c t x - 2 * (b.pressure / dilation c t ^ 3)
        ∂b.vol := by
    have hs : Integrable (fun x => m.compression b t x + m.ambient b c t x) b.vol :=
      hr.compress.add hr.outside
    rw [integral_sub hs hi,integral_add hr.compress hr.outside]
    unfold volumeGap internal load Body.base
    simp only [integral_const,smul_eq_mul]
    ring
  rw [hu]
  apply integral_congr_ae
  filter_upwards [hr.orientation] with x hx using volume_cost hp hx

theorem volume_nonneg (hr : m.Regular b c t) (hp : 0 < dilation c t) :
    0 ≤ m.volumeGap b c t := by
  rw [hr.volume_eq hp]
  apply integral_nonneg_of_ae
  filter_upwards [hr.orientation] with x hx
  have h := b.positive
  positivity
end Regular

theorem stored_nonneg : 0 ≤ m.stored b t :=
  integral_nonneg fun _ => elastic_nonneg _

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.transport_id
#print axioms Kasumi.FreeBoundary.Motion.tension_id
#print axioms Kasumi.FreeBoundary.Motion.traction_id
#print axioms Kasumi.FreeBoundary.Motion.moment_rate
#print axioms Kasumi.FreeBoundary.Motion.volume_cost
#print axioms Kasumi.FreeBoundary.Motion.Regular.volume_eq
#print axioms Kasumi.FreeBoundary.Motion.Regular.volume_nonneg
#print axioms Kasumi.FreeBoundary.Motion.stored_nonneg
