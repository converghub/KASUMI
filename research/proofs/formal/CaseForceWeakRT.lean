import CaseForceWeakP2

/-! Simultaneous changes of all three signed outward face flows. -/
noncomputable section
namespace Kasumi.CaseForce.Patch

/-- Barycentric rates of the reference RT0 lift. The components with indices
1 and 2 are its Cartesian vector components. -/
def liftRate (z : Fin 3 → ℝ) (x y : ℝ) (i : Fin 3) : ℝ :=
  ∑ r, z r * (coord x y i - vertex r i)

theorem rate_eq (z : Fin 3 → ℝ) (x y : ℝ) (i : Fin 3) :
    liftRate z x y i = (∑ r, z r) * coord x y i - z i := by
  simp [liftRate,vertex,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

theorem rate_sum (z : Fin 3 → ℝ) (x y : ℝ) :
    liftRate z x y 0 + liftRate z x y 1 + liftRate z x y 2 = 0 := by
  simp +decide only [rate_eq,coord,bary,Fin.sum_univ_succ]
  norm_num
  ring

/-- The unnormalized outward trace is constant on the whole face.
The normals are (1,1), (−1,0), (0,−1) for the unit edge parameter. -/
theorem face_response (z : Fin 3 → ℝ) (x y : ℝ) (i : Fin 3) (h : coord x y i = 0) :
    (if i=0 then liftRate z x y 1 + liftRate z x y 2
     else if i=1 then -liftRate z x y 1 else -liftRate z x y 2) = z i := by
  have e : liftRate z x y i = -z i := by rw [rate_eq,h,mul_zero,zero_sub]
  have s := rate_sum z x y
  fin_cases i <;> simp +decide at e ⊢ <;> linarith only [e,s]

theorem lift_ray (z : Fin 3 → ℝ) (x y s : ℝ) :
    coord (x+s*liftRate z x y 1) (y+s*liftRate z x y 2) =
      fun i => coord x y i + s*liftRate z x y i := by
  ext i
  fin_cases i <;> simp +decide [coord,bary]
  linarith only [congrArg (s * ·) (rate_sum z x y)]

variable (f : Node → ℤ) (t : Tri)

theorem pol_sum (z : Fin 3 → ℝ) (x y : ℝ) :
    pol f t (liftRate z x y) (coord x y) = ∑ r, z r * dr f t r (coord x y) := by
  simp only [dr_eq,pol,liftRate,Pi.sub_apply,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem lift_deriv (z : Fin 3 → ℝ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => p2 f t
      (coord (x+s*liftRate z x y 1) (y+s*liftRate z x y 2)))
      (∑ r, z r * dr f t r (coord x y)) 0 := by
  simp_rw [lift_ray]
  rw [←pol_sum]
  exact pol_derivative f t (coord x y) (liftRate z x y)

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.rate_eq
#print axioms Kasumi.CaseForce.Patch.rate_sum
#print axioms Kasumi.CaseForce.Patch.face_response
#print axioms Kasumi.CaseForce.Patch.lift_ray
#print axioms Kasumi.CaseForce.Patch.pol_sum
#print axioms Kasumi.CaseForce.Patch.lift_deriv
