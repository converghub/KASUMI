import GrainExchangeStorage
import GrainExchangePrefix

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! Transfer the implicit residual estimate to arbitrary observed
post-step velocities. Errors of rounding, rejection and final storage
are combined through a directly computable distance to a chosen trial. -/

variable (w : F → ℝ) (v : B → Motion)

theorem scale_energy (s : ℝ) : totalK a (s • u) (s • z) = s^2 * totalK a u z := by
  simp only [totalK,carrierK,populationK,Pi.smul_apply,smul_eq_mul,mul_pow,kinetic_smul,
    mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scale_metric (s : ℝ) :
    alignedMetric a u z (s • w) (s • v) = s * alignedMetric a u z w v := by
  have h (q : Point B) : siteVelocity a.body (s • v) q = s • siteVelocity a.body v q := by
    change s • (v q.1).1 + cross (s • (v q.1).2) (arm _ _) =
      s • ((v q.1).1 + cross (v q.1).2 (arm _ _))
    rw [cross_ls,smul_add]
  simp only [alignedMetric,h,dot_right_smul,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem quadratic_pos (s : ℝ) :
    0 ≤ totalK a u z + 2*s*alignedMetric a u z w v + s^2 * totalK a w v := by
  have h := total_variation a u z (s • w) (s • v)
  rw [scale_energy,scale_metric] at h
  linarith only [h,total_nonnegative a (u+s • w) (z+s • v)]

theorem weighted_triangle {b : ℝ} (hb : 0 < b) :
    totalK a (u+w) (z+v) ≤ (1+b)*totalK a u z + (1+1/b)*totalK a w v := by
  have h := quadratic_pos a u z w v (-(1/b))
  have hi : 0 ≤ b * totalK a u z - 2*alignedMetric a u z w v + (1/b)*totalK a w v := by
    convert mul_nonneg hb.le h using 1
    field_simp
    ring
  linarith only [hi,total_variation a u z w v]

theorem kinetic_difference {b : ℝ} (hb : 0 < b) :
    |totalK a (u+w) (z+v) - totalK a u z| ≤
      b*totalK a u z + (1+1/b)*totalK a w v := by
  rw [abs_le]
  constructor
  · have h := quadratic_pos a u z w v (1/b)
    have hi : 0 ≤ b * totalK a u z + 2*alignedMetric a u z w v + (1/b)*totalK a w v := by
      convert mul_nonneg hb.le h using 1
      field_simp
      ring
    linarith only [hi,total_variation a u z w v,total_nonnegative a w v]
  · linarith only [weighted_triangle a u z w v hb]

variable (J K : Impulses B)
def observedDistance :=
  totalK a (w - faceNext a.grid a.cell u (spread a.map J))
    (grainNext a.body z J - v)

theorem observed_triangle {b : ℝ} (hb : 0 < b) :
    observedDistance a u z w v K ≤
      (1+b)*observedDistance a u z w v J + (1+1/b)*stateError a u z J K := by
  have h := weighted_triangle a (w-faceNext a.grid a.cell u (spread a.map J))
    (grainNext a.body z J-v)
    (faceNext a.grid a.cell u (spread a.map J) - faceNext a.grid a.cell u (spread a.map K))
    (grainNext a.body z K-grainNext a.body z J) hb
  rw [sub_add_sub_cancel,add_comm (grainNext _ _ _ - v),sub_add_sub_cancel] at h
  exact h

def observedCap (b : ℝ) :=
  (1+b) * observedDistance a u z w v J + (1+1/b)*(residualSq a u z d t J / stateCap t)

theorem observed_bound (hg : ∀ q, factor a q ≤ d q) (ht : 0 < t) {b : ℝ} (hb : 0 < b) :
    observedDistance a u z w v (implicitImpulse a u z d t) ≤ observedCap a u z d t w v J b := by
  have hd (q) := (factor_pos a q).trans_le (hg q)
  let K := implicitImpulse a u z d t
  have hk : dragLaw a u z d t K := (drag_unique a u z d t K hd ht).mpr rfl
  have h := window_bound a u z d t J K hg ht hk
  have hp : 0 ≤ 1+1/b := by positivity
  exact (observed_triangle a u z w v J K hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp))

theorem observed_energy {b : ℝ} (hb : 0 < b) :
    |(totalK a u z - totalK a w v) - reduction a u z K| ≤
      b * totalK a w v + (1 + 1/b) * observedDistance a u z w v K := by
  let U := faceNext a.grid a.cell u (spread a.map K)
  let Z := grainNext a.body z K
  have he : totalK a (w-U) (Z-v) = totalK a (U-w) (Z-v) := by
    unfold totalK carrierK
    simp only [Pi.sub_apply,sub_sq_comm (w _) (U _)]
  have hh := kinetic_difference a w v (U-w) (Z-v) hb
  rw [add_sub_cancel,add_sub_cancel] at hh
  change |(totalK a u z - totalK a w v) - (totalK a u z - totalK a U Z)| ≤
    b*totalK a w v + (1+1/b) * totalK a (w-U) (Z-v)
  rw [sub_sub_sub_cancel_left,he]
  exact hh

theorem observed_loss_bound (hg : ∀ q, factor a q ≤ d q) (ht : 0 < t)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    |(totalK a u z - totalK a w v) - reduction a u z (implicitImpulse a u z d t)| ≤
      c * totalK a w v + (1+1/c) * observedCap a u z d t w v J b := by
  have h := observed_bound a u z d t w v J hg ht hb
  have hp : 0 ≤ 1+1/c := by positivity
  exact (observed_energy a u z w v (implicitImpulse a u z d t) hc).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp))

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.scale_energy
#print axioms Kasumi.GrainExchange.scale_metric
#print axioms Kasumi.GrainExchange.quadratic_pos
#print axioms Kasumi.GrainExchange.weighted_triangle
#print axioms Kasumi.GrainExchange.kinetic_difference
#print axioms Kasumi.GrainExchange.observed_triangle
#print axioms Kasumi.GrainExchange.observed_bound
#print axioms Kasumi.GrainExchange.observed_energy
#print axioms Kasumi.GrainExchange.observed_loss_bound
