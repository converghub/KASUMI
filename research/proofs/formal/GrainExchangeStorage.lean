import GrainExchangeTorque

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Post-update storage is a distinct error source. Given independent
componentwise radii on face velocities and six rigid sample velocities,
bound the variation of the actual kinetic energy. The masses and pose
stay fixed. No model of floating-point hardware is assumed. -/

def alignedMetric (w : F → ℝ) (v : B → Motion) :=
  (∑ f, faceMass a.grid a.cell f * (u f * w f)) +
    ∑ q, nodeMass a.body q * dot (siteVelocity a.body z q) (siteVelocity a.body v q)

theorem total_metric : totalK a u z = alignedMetric a u z u z := by
  rw [totalK,carrierK,populationK,alignedMetric,Fintype.sum_prod_type]
  simp only [sq,nodeMass,siteVelocity,six_kinetic]

variable (w : F → ℝ) (v : B → Motion)
theorem total_variation :
    totalK a (u+w) (z+v) - totalK a u z =
      2 * alignedMetric a u z w v + totalK a w v := by
  rw [totalK,totalK,totalK,carrierK,carrierK,carrierK,populationK,populationK,populationK,
    alignedMetric,Fintype.sum_prod_type]
  have hf (f) : faceMass a.grid a.cell f * ((u+w) f)^2 =
      faceMass a.grid a.cell f * (u f)^2 + 2 * (faceMass a.grid a.cell f * (u f * w f)) +
      faceMass a.grid a.cell f * (w f)^2 := by rw [Pi.add_apply]; ring
  have hb (b) : bodyK (a.body b) ((z+v) b) =
      2 * metric (a.body b) (z b) (v b) + bodyK (a.body b) (v b) + bodyK (a.body b) (z b) :=
    sub_eq_iff_eq_add.mp (kinetic_change _ _ _)
  simp only [hf,hb,nodeMass,siteVelocity,six_metric,sum_add_distrib,← mul_sum _ _ (2:ℝ)]
  ring

variable (r : F → ℝ) (s : Point B → V)
def StoredWithin :=
  (∀ f, |w f| ≤ r f) ∧ (∀ q, Boxed (siteVelocity a.body v q) (s q))
def storageRadius :=
  (∑ f, faceMass a.grid a.cell f * (2*|u f| * r f + (r f)^2)) +
    ∑ q, nodeMass a.body q *
      (2*dot (magnitudes (siteVelocity a.body z q)) (s q) + dot (s q) (s q))

theorem vector_box_square {x r : V} (h : Boxed x r) : dot x x ≤ dot r r := by
  have k := box_cost h (show (0:ℝ) ≤ 1 from zero_le_one)
  simpa only [cost,div_one] using k

theorem storage_bound (h : StoredWithin a w v r s) :
    totalK a (u+w) (z+v) - totalK a u z ≤ storageRadius a u z r s := by
  rw [total_variation,total_metric _ w,alignedMetric,alignedMetric,storageRadius]
  rw [mul_add,add_add_add_comm,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply add_le_add
  · refine sum_le_sum ?_
    intro f _
    rw [mul_left_comm,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (face_positive _ _ a.pos _).le
    have h₁ := (le_abs_self (u f * w f)).trans
      ((abs_mul (u f) (w f)).le.trans (mul_le_mul_of_nonneg_left (h.1 f) (abs_nonneg _)))
    rw [mul_assoc,← sq]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (sq_le_sq' (abs_le.mp (h.1 f)).1 (abs_le.mp (h.1 f)).2)
  · refine sum_le_sum ?_
    intro q _
    rw [mul_left_comm,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (point_positive _ _).le
    exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (box_dot (h.2 q) _)) (by norm_num)) (vector_box_square (h.2 q))

def storedLoss (A : C → Point B → V) :=
  totalK a u z - totalK a (faceNext a.grid a.cell u (rowSum A) + w)
    (grainNext a.body z (columnSum A) + v)

theorem stored_lower (hc : Closed a.grid u) (cap : C → ℝ) (cover : Covers a cap)
    (A : C → Point B → V) (hs : Supp a A) (h : StoredWithin a w v r s) :
    let T := accepted a u z cap A
    (∑ q, max 0 (markerMargin a u z cap A q)) -
      storageRadius a (faceNext a.grid a.cell u (rowSum T))
        (grainNext a.body z (columnSum T)) r s ≤ storedLoss a u z w v T := by
  let T := accepted a u z cap A
  have hi := accepted_lower a u z cap A hc cover hs
  dsimp only [depositLoss,dropK] at hi
  dsimp only [storedLoss]
  linarith only [hi,storage_bound a (faceNext a.grid a.cell u (rowSum T))
    (grainNext a.body z (columnSum T)) _ _ _ _ h]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.total_metric
#print axioms Kasumi.GrainExchange.total_variation
#print axioms Kasumi.GrainExchange.vector_box_square
#print axioms Kasumi.GrainExchange.storage_bound
#print axioms Kasumi.GrainExchange.stored_lower
