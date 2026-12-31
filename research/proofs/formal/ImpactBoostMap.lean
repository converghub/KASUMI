import ImpactAtlasFive

/-! A constant change of inertial frame is an invertible linear space-time
shear. The derivative identities hold for the total derivative operator
used by the currents, including at traces without regularity assumptions. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

def pull (c : Vec) (x : X) : X := fun k => x k - Fin.cases 0 c k * x 0

def body (c : Vec) (b : Body) : Body :=
  { b with
    ρ := b.ρ ∘ pull c
    e := b.e ∘ pull c
    p := b.p ∘ pull c
    θ := b.θ ∘ pull c
    v := fun x => b.v (pull c x) + c
    F := b.F ∘ pull c
    q := b.q ∘ pull c
    μ := b.μ ∘ pull c
    ζ := b.ζ ∘ pull c }

def state (c : Vec) {I : Type} (m : Flow.State I) : Flow.State I :=
  ⟨fun i => body c (m.phase i),m.resistance ∘ pull c,m.exchange ∘ pull c⟩

variable (c : Vec) (x : X)

theorem pull_time : pull c x 0 = x 0 := by simp [pull]

theorem pull_space (j : Axis) : pull c x j.succ = x j.succ - c j * x 0 := rfl

theorem pull_zero : pull 0 x = x := by
  funext k
  cases k using Fin.cases
  · exact pull_time _ _
  simp [pull_space]

theorem pull_add (d : Vec) : pull c (pull d x) = pull (c+d) x := by
  funext k
  cases k using Fin.cases
  · simp only [pull_time]
  simp only [pull_space,pull_time,Pi.add_apply]
  ring

theorem pull_cancel : pull (-c) (pull c x) = x := by
  rw [pull_add,neg_add_cancel,pull_zero]

theorem pull_neg : pull c (pull (-c) x) = x := by
  rw [pull_add,add_neg_cancel,pull_zero]

def linear (c : Vec) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    { toFun := pull c
      map_add' := fun u v => by
        funext k
        simp only [pull,Pi.add_apply]
        ring
      map_smul' := fun a u => by
        funext k
        simp only [pull,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }

theorem linear_apply : linear c x = pull c x := rfl

theorem pull_smooth : ContDiff ℝ 1 (pull c) := (linear c).contDiff

theorem pull_diff : DifferentiableAt ℝ (pull c) x := (linear c).differentiableAt

theorem diff_iff (f : Scalar) :
    DifferentiableAt ℝ (f ∘ pull c) x ↔ DifferentiableAt ℝ f (pull c x) := by
  refine ⟨fun h => ?_,fun h => h.comp x (pull_diff c x)⟩
  have hc : (f ∘ pull c) ∘ pull (-c) = f := by funext y; simp [pull_neg]
  have hh : DifferentiableAt ℝ (f ∘ pull c) (pull (-c) (pull c x)) := by
    rw [pull_cancel]
    exact h
  simpa only [hc] using hh.comp (pull c x) (pull_diff (-c) (pull c x))

theorem fderiv_pull (f : Scalar) (u : X) :
    fderiv ℝ (f ∘ pull c) x u = fderiv ℝ f (pull c x) (pull c u) := by
  by_cases h : DifferentiableAt ℝ f (pull c x)
  · rw [fderiv_comp x h (pull_diff c x)]
    have e : fderiv ℝ (pull c) x = linear c := (linear c).fderiv
    rw [e]
    rfl
  rw [fderiv_zero_of_not_differentiableAt h,
    fderiv_zero_of_not_differentiableAt (mt (diff_iff c x f).mp h)]
  rfl

theorem basis_space (i : Axis) : pull c (basis i.succ) = basis i.succ := by
  funext k
  simp [pull,basis,Pi.single_apply]

theorem basis_time : pull c (basis 0) =
    basis 0 - ∑ i : Axis, c i • basis i.succ := by
  funext k
  cases k using Fin.cases
  · simp [pull_time,sum_apply,basis,Pi.single_apply]
  simp only [pull_space,Pi.sub_apply,sum_apply,Pi.smul_apply,smul_eq_mul,basis,Pi.single_apply,
    Fin.succ_inj,mul_ite,mul_zero,mul_one,sum_ite_eq,mem_univ,if_true]

theorem dx_space (f : Scalar) (i : Axis) :
    dx i.succ (f ∘ pull c) x = dx i.succ f (pull c x) := by
  rw [dx,fderiv_pull,basis_space]
  rfl

theorem dx_time (f : Scalar) :
    dx 0 (f ∘ pull c) x = dx 0 f (pull c x) -
      ∑ i : Axis, c i * dx i.succ f (pull c x) := by
  simp only [dx,fderiv_pull,basis_time,map_sub,map_sum,map_smul,smul_eq_mul]

theorem grad_body (b : Body) : grad (body c b) x = grad b (pull c x) := by
  funext i j
  let f : Scalar := fun y => b.v y i
  change fderiv ℝ (fun y => (f ∘ pull c) y + c i) x (basis j.succ) = _
  rw [fderiv_add_const]
  exact dx_space c x f j

theorem stress_body (b : Body) : stress (body c b) x = stress b (pull c x) := by
  funext i j
  rw [stress,grad_body]
  rfl

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.pull_time
#print axioms Kasumi.Impact.Atlas.Boost.pull_space
#print axioms Kasumi.Impact.Atlas.Boost.pull_zero
#print axioms Kasumi.Impact.Atlas.Boost.pull_add
#print axioms Kasumi.Impact.Atlas.Boost.pull_cancel
#print axioms Kasumi.Impact.Atlas.Boost.pull_neg
#print axioms Kasumi.Impact.Atlas.Boost.linear_apply
#print axioms Kasumi.Impact.Atlas.Boost.pull_smooth
#print axioms Kasumi.Impact.Atlas.Boost.pull_diff
#print axioms Kasumi.Impact.Atlas.Boost.diff_iff
#print axioms Kasumi.Impact.Atlas.Boost.fderiv_pull
#print axioms Kasumi.Impact.Atlas.Boost.basis_space
#print axioms Kasumi.Impact.Atlas.Boost.basis_time
#print axioms Kasumi.Impact.Atlas.Boost.dx_space
#print axioms Kasumi.Impact.Atlas.Boost.dx_time
#print axioms Kasumi.Impact.Atlas.Boost.grad_body
#print axioms Kasumi.Impact.Atlas.Boost.stress_body
