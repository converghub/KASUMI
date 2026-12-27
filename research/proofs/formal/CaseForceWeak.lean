import CaseForceWeakRT

/-! The signed component of the weak reaction on a reference triangle,
for a P2 velocity and P2 body test. The pressure, velocity and geometry are
held fixed. Only the RT0 advecting field varies. -/
noncomputable section
namespace Kasumi.CaseForce.Patch

/-- Actual directional derivative at (x,y), in the unit face response
field (x,y) minus the reference vertex opposite that face. -/
def along (f : Node → ℤ) (t : Tri) (r : Fin 3) (x y : ℝ) :=
  deriv (fun s : ℝ => p2 f t
    (coord (x+s*(x-vertex r 1)) (y+s*(y-vertex r 2)))) 0

theorem along_eq (f : Node → ℤ) (t : Tri) (r : Fin 3) (x y : ℝ) :
    along f t r x y = dr f t r (coord x y) := (dr_cartesian f t r x y).deriv

def skew (t : Tri) (r : Fin 3) (x y : ℝ) : ℝ :=
  -(p2 Node.body t (coord x y) * along Node.u t r x y -
    p2 Node.u t (coord x y) * along Node.body t r x y)/2

theorem cubic_identity (t : Tri) (r : Fin 3) (x y : ℝ) :
    cubicForm (coeff t r) x y =
      pol Node.body t (coord x y) (coord x y) * pol Node.u t (vertex r) (coord x y) -
      pol Node.u t (coord x y) (coord x y) * pol Node.body t (vertex r) (coord x y) := by
  rw [row,row,pol,pol]
  simp only [cubicForm,Finset.sum_mul]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [coeff,coord,Int.cast_sub,Int.cast_mul]
  ring

theorem skew_eq (t : Tri) (r : Fin 3) (x y : ℝ) :
    skew t r x y = (1/4:ℝ) * cubicForm (coeff t r) x y := by
  rw [skew,along_eq,along_eq,cubic_identity]
  unfold dr p2
  ring

/-- The integer response is exactly 480 times the signed continuous
weak-form integral, with the velocity expressed in nodal lattice units. -/
theorem load_weak (t : Tri) (r : Fin 3) :
    (load t r:ℝ) = 480 * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), skew t r x y) := by
  simp_rw [skew_eq]
  exact load_cubic t r

def Regular (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, Continuous (g x)) ∧ Continuous (fun x => ∫ y in (0:ℝ)..(1-x), g x y)

theorem regular_mul (c : ℝ) {g : ℝ → ℝ → ℝ} (h : Regular g) :
    Regular (fun x y => c*g x y) := by
  refine ⟨fun x => continuous_const.mul (h.1 x),?_⟩
  simp_rw [intervalIntegral.integral_const_mul]
  exact continuous_const.mul h.2

theorem regular_sum {I : Type*} [Fintype I] {g : I → ℝ → ℝ → ℝ}
    (h : ∀ i, Regular (g i)) : Regular (fun x y => ∑ i, g i x y) := by
  refine ⟨fun x => continuous_finset_sum _ (fun i _ => (h i).1 x),?_⟩
  have e (x : ℝ) : (∫ y in (0:ℝ)..(1-x), ∑ i, g i x y) =
      ∑ i, ∫ y in (0:ℝ)..(1-x), g i x y :=
    intervalIntegral.integral_finset_sum (f:=fun i => g i x)
      (fun i _ => ((h i).1 x).intervalIntegrable _ _)
  simp_rw [e]
  exact continuous_finset_sum _ (fun i _ => (h i).2)

theorem regular_skew (t : Tri) (r : Fin 3) : Regular (skew t r) := by
  have e : skew t r = fun x y => (1/4:ℝ)*cubicForm (coeff t r) x y :=
    funext fun x => funext fun y => skew_eq t r x y
  rw [e]
  apply regular_mul
  unfold cubicForm
  apply regular_sum
  intro i
  apply regular_sum
  intro j
  apply regular_sum
  intro k
  simp only [mul_assoc]
  apply regular_mul
  simp only [←mul_assoc]
  exact ⟨cubic_inner _ _ _,cubic_outer _ _ _⟩

def alongLift (f : Node → ℤ) (t : Tri) (z : Fin 3 → ℝ) (x y : ℝ) :=
  deriv (fun s : ℝ => p2 f t
    (coord (x+s*liftRate z x y 1) (y+s*liftRate z x y 2))) 0

def liftedSkew (t : Tri) (z : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  -(p2 Node.body t (coord x y) * alongLift Node.u t z x y -
    p2 Node.u t (coord x y) * alongLift Node.body t z x y)/2

theorem alongLift_eq (f : Node → ℤ) (t : Tri) (z : Fin 3 → ℝ) (x y : ℝ) :
    alongLift f t z x y = ∑ r, z r * along f t r x y := by
  simp_rw [along_eq]
  exact (lift_deriv f t z x y).deriv

theorem liftedSkew_eq (t : Tri) (z : Fin 3 → ℝ) (x y : ℝ) :
    liftedSkew t z x y = ∑ r, z r * skew t r x y := by
  rw [liftedSkew,alongLift_eq,alongLift_eq]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold skew
  ring

/-- All three outward face corrections act at once. The integral uses
the true directional derivative along their single combined RT0 field. -/
theorem load_combination (t : Tri) (z : Fin 3 → ℝ) :
    ∑ r, z r * (load t r:ℝ) =
      480 * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), liftedSkew t z x y) := by
  simp_rw [liftedSkew_eq]
  have h (r : Fin 3) := regular_mul (z r) (regular_skew t r)
  rw [triangle_sum (fun r x y => z r * skew t r x y) (fun r => (h r).1) (fun r => (h r).2),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [load_weak,intervalIntegral.integral_const_mul]
  ring

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.along_eq
#print axioms Kasumi.CaseForce.Patch.cubic_identity
#print axioms Kasumi.CaseForce.Patch.skew_eq
#print axioms Kasumi.CaseForce.Patch.load_weak
#print axioms Kasumi.CaseForce.Patch.regular_mul
#print axioms Kasumi.CaseForce.Patch.regular_sum
#print axioms Kasumi.CaseForce.Patch.regular_skew
#print axioms Kasumi.CaseForce.Patch.alongLift_eq
#print axioms Kasumi.CaseForce.Patch.liftedSkew_eq
#print axioms Kasumi.CaseForce.Patch.load_combination
