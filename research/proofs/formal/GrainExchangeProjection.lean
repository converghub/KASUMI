import GrainExchangeRigid

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! A Pythagorean decomposition identifies the kinetic gap at each rigid
body. It is the error of orthogonal projection in support velocities. -/

def cost (m : ℝ) (j : V) := dot j j / m

def discrepancy (g : Grain) (j : Slot → V) (z : Motion) :=
  ∑ q, massNode g * dot (rigid g z q - (massNode g)⁻¹ • j q)
    (rigid g z q - (massNode g)⁻¹ • j q)

def rigidGap (g : Grain) (j : Slot → V) := discrepancy g j (response g j)

theorem cost_nonnegative {m : ℝ} (hm : 0 ≤ m) (j : V) : 0 ≤ cost m j :=
  div_nonneg (positive j) hm

theorem point_defect {m : ℝ} (hm : 0 < m) (x j : V) :
    m * dot (x-m⁻¹ • j) (x-m⁻¹ • j) =
      m * dot x x - 2*dot x j + cost m j := by
  rw [vector_sub_sq,dot_right_smul,dot_smul,dot_right_smul,cost]
  field_simp
  ring

variable (g : Grain) (j : Slot → V) (z : Motion)

theorem gap_positive : 0 ≤ rigidGap g j := by
  unfold rigidGap discrepancy
  exact sum_nonneg fun _ _ => mul_nonneg (node_positive _).le (positive _)

theorem kinetic_nonnegative : 0 ≤ bodyK g z := by
  rw [← six_kinetic]
  exact sum_nonneg fun _ _ => mul_nonneg (node_positive _).le (positive _)

theorem discrepancy_identity :
    discrepancy g j z = bodyK g z - 2*metric g z (response g j) +
      ∑ q, cost (massNode g) (j q) := by
  simp only [discrepancy,point_defect (node_positive g),sum_add_distrib,
             sum_sub_distrib,← mul_sum _ _ (2:ℝ),six_kinetic,response_work]

theorem projection_decomposition :
    (∑ q, cost (massNode g) (j q)) = bodyK g (response g j) + rigidGap g j := by
  rw [rigidGap,discrepancy_identity]
  unfold bodyK
  ring

theorem rigid_sub (y : Motion) (q : Slot) :
    rigid g (z-y) q = rigid g z q - rigid g y q := by
  rw [eq_sub_iff_add_eq,← rigid_add,sub_add_cancel]

theorem metric_distance (y : Motion) :
    bodyK g (z-y) = bodyK g z - 2*metric g z y + bodyK g y := by
  rw [← six_kinetic,← six_kinetic,← six_metric,← six_kinetic]
  simp only [rigid_sub,vector_sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [mul_sum]
  congr 2
  exact sum_congr rfl fun q _ => by ring

theorem closest_identity :
    discrepancy g j z = rigidGap g j + bodyK g (z - response g j) := by
  rw [discrepancy_identity,metric_distance,projection_decomposition]
  ring

theorem closest : rigidGap g j ≤ discrepancy g j z := by
  rw [closest_identity]
  exact le_add_of_nonneg_right (kinetic_nonnegative _ _)

theorem dot_zero_iff (x : V) : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h' := (sum_eq_zero_iff_of_nonneg
      (f:=fun i => x i * x i) (s:=univ) (fun _ _ => mul_self_nonneg _)).mp h i (mem_univ i)
    exact (mul_self_eq_zero.mp h')
  · rintro rfl
    exact dot_zero_vec _

theorem kinetic_zero : bodyK g z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [← six_kinetic] at h
    have hv (q : Slot) : rigid g z q = 0 := by
      have hq := (sum_eq_zero_iff_of_nonneg
        (f:=fun q => massNode g * dot (rigid g z q) (rigid g z q)) (s:=univ)
        (fun _ _ => mul_nonneg (node_positive g).le (positive _))).mp h q (mem_univ q)
      exact (dot_zero_iff _).mp ((mul_eq_zero.mp hq).resolve_left (node_positive _).ne')
    have hz (x : Motion) : metric g x z = 0 := by
      rw [← six_metric]
      simp only [hv,dot_zero_vec,mul_zero,sum_const_zero]
    apply Prod.ext
    · have h' := hz (z.1,0)
      simp only [metric,comm 0 (inertia _ _),dot_zero_vec,add_zero] at h'
      exact (dot_zero_iff _).mp ((mul_eq_zero.mp h').resolve_left g.mass.ne')
    · have h' := hz (0,inertia g z.2)
      simp only [metric,comm 0 z.1,dot_zero_vec,mul_zero,zero_add] at h'
      have hi := (dot_zero_iff _).mp h'
      rw [← inverse_inertia g z.2,hi]
      simp [invInertia,dot_zero_vec]
  · rintro rfl
    simp [bodyK,metric,dot,zero_mul]

theorem closest_unique : discrepancy g j z = rigidGap g j ↔ z = response g j := by
  rw [closest_identity,add_eq_left,kinetic_zero,sub_eq_zero]

theorem gap_zero :
    rigidGap g j = 0 ↔ ∀ q, j q = massNode g • rigid g (response g j) q := by
  simp only [rigidGap,discrepancy]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg (node_positive g).le (positive _))]
  simp only [mem_univ,forall_const,mul_eq_zero,(node_positive g).ne',false_or,
    dot_zero_iff,sub_eq_zero]
  apply forall_congr'
  intro q
  constructor
  · intro h
    rw [h,smul_smul,mul_inv_cancel₀ (node_positive g).ne',one_smul]
  · intro h
    rw [h,smul_smul,inv_mul_cancel₀ (node_positive g).ne',one_smul]

theorem rigid_gain :
    bodyK g (z+response g j) - bodyK g z =
      2 * ∑ q, dot (rigid g z q) (j q) +
      (∑ q, cost (massNode g) (j q)) - rigidGap g j := by
  rw [kinetic_change,response_work,projection_decomposition]
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.cost_nonnegative
#print axioms Kasumi.GrainExchange.point_defect
#print axioms Kasumi.GrainExchange.gap_positive
#print axioms Kasumi.GrainExchange.kinetic_nonnegative
#print axioms Kasumi.GrainExchange.discrepancy_identity
#print axioms Kasumi.GrainExchange.projection_decomposition
#print axioms Kasumi.GrainExchange.rigid_sub
#print axioms Kasumi.GrainExchange.metric_distance
#print axioms Kasumi.GrainExchange.closest_identity
#print axioms Kasumi.GrainExchange.closest
#print axioms Kasumi.GrainExchange.dot_zero_iff
#print axioms Kasumi.GrainExchange.kinetic_zero
#print axioms Kasumi.GrainExchange.closest_unique
#print axioms Kasumi.GrainExchange.gap_zero
#print axioms Kasumi.GrainExchange.rigid_gain
