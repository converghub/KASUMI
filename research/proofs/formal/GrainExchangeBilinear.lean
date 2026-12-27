import GrainExchangeDynamics

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Elementary finite-array pairings. The weights are inverse impulse
mobilities. Zero weights are excluded only for the weighted norm laws. -/

abbrev Array3 (Q : Type*) := Q → V
abbrev Impulses (B : Type*) := Array3 (Point B)
variable {Q : Type*} [Fintype Q]

def pair : Array3 Q →ₗ[ℝ] Array3 Q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun J K => ∑ q, dot (J q) (K q))
    (by intros; simp only [Pi.add_apply,dot_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,dot_smul,smul_eq_mul,mul_sum])
    (by intros; simp only [Pi.add_apply,dot_right_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,dot_right_smul,smul_eq_mul,mul_sum])

variable (J K : Array3 Q)
theorem pair_eval : pair J K = ∑ q, dot (J q) (K q) := rfl

theorem pair_comm : pair J K = pair K J :=
  sum_congr rfl fun q _ => comm (J q) (K q)

theorem pair_nn : 0 ≤ pair J J := sum_nonneg fun q _ => positive (J q)

theorem pair_zero : pair J J = 0 ↔ J = 0 := by
  rw [pair_eval,sum_eq_zero_iff_of_nonneg (fun _ _ => positive _),funext_iff]
  simp only [dot_zero_iff,mem_univ,forall_const,Pi.zero_apply]

theorem pair_ext {J K : Array3 Q} (h : ∀ T, pair J T = pair K T) : J = K := by
  apply sub_eq_zero.mp
  rw [← pair_zero,map_sub pair,LinearMap.sub_apply,h,sub_self]

variable (d : Q → ℝ)
def weighed : Array3 Q →ₗ[ℝ] Array3 Q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun J K => ∑ q, d q * dot (J q) (K q))
    (by intros; simp only [Pi.add_apply,dot_add,mul_add,sum_add_distrib])
    (by intro t J K; simp only [Pi.smul_apply,dot_smul,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    (by intros; simp only [Pi.add_apply,dot_right_add,mul_add,sum_add_distrib])
    (by intro t J K; simp only [Pi.smul_apply,dot_right_smul,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _)

omit [Fintype Q] in
def relax : Array3 Q →ₗ[ℝ] Array3 Q where
  toFun J q := (d q)⁻¹ • J q
  map_add' J K := by funext q; exact smul_add _ _ _
  map_smul' t J := by funext q; exact smul_comm (d q)⁻¹ t (J q)

theorem weighed_eval : weighed d J K = ∑ q, d q * dot (J q) (K q) := rfl

theorem weighed_comm : weighed d J K = weighed d K J := by
  simp only [weighed_eval]
  exact sum_congr rfl fun q _ => by rw [comm]

variable (hd : ∀ q, 0 < d q)
include hd

theorem weighed_nn : 0 ≤ weighed d J J :=
  sum_nonneg fun q _ => mul_nonneg (hd q).le (positive (J q))

theorem weighed_zero : weighed d J J = 0 ↔ J = 0 := by
  rw [weighed_eval,sum_eq_zero_iff_of_nonneg (fun q _ =>
    mul_nonneg (hd q).le (positive _)),funext_iff]
  simp only [mem_univ,forall_const,Pi.zero_apply,mul_eq_zero,(hd _).ne',false_or,dot_zero_iff]

theorem weighed_strict (h : J ≠ 0) : 0 < weighed d J J :=
  lt_of_le_of_ne (weighed_nn J d hd) fun he => h ((weighed_zero J d hd).mp he.symm)

theorem pairing_relax : weighed d J (relax d K) = pair J K := by
  rw [weighed_eval,pair_eval]
  refine sum_congr rfl ?_
  intro q _
  change d q * dot (J q) ((d q)⁻¹ • K q) = _
  rw [dot_right_smul,← mul_assoc,mul_inv_cancel₀ (hd q).ne',one_mul]

theorem relax_injective : Function.Injective (relax d) := by
  intro x y he
  apply pair_ext
  intro T
  rw [pair_comm,pair_comm y,← pairing_relax T x d hd,← pairing_relax T y d hd,he]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.pair_eval
#print axioms Kasumi.GrainExchange.pair_comm
#print axioms Kasumi.GrainExchange.pair_nn
#print axioms Kasumi.GrainExchange.pair_zero
#print axioms Kasumi.GrainExchange.pair_ext
#print axioms Kasumi.GrainExchange.weighed_eval
#print axioms Kasumi.GrainExchange.weighed_comm
#print axioms Kasumi.GrainExchange.weighed_nn
#print axioms Kasumi.GrainExchange.weighed_zero
#print axioms Kasumi.GrainExchange.weighed_strict
#print axioms Kasumi.GrainExchange.pairing_relax
#print axioms Kasumi.GrainExchange.relax_injective
