import ImpactBoostMap

/-! Push a space-time current forward by the inverse shear. Its
divergence pulls back unchanged. The same cancellation applies to
contraction with the gradient of a scalar, hence to material transport. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

def carry (c : Vec) (C : Current) : Current :=
  fun k x => C k (pull c x) + Fin.cases 0 c k * C 0 (pull c x)

def addScaled (A : Current) (a : ℝ) (B : Current) : Current :=
  fun k x => A k x + a * B k x

def weighted (c : Vec) (P : Axis → Current) : Current :=
  fun k x => ∑ i, c i * P i k x

variable (c : Vec) {x : X} {A B C : Current} {P : Axis → Current}

theorem carry_time (C : Current) : carry c C 0 = C 0 ∘ pull c := by
  funext y
  simp [carry]

theorem carry_space (C : Current) (i : Axis) :
    carry c C i.succ = fun x => C i.succ (pull c x) + c i * C 0 (pull c x) := rfl

theorem carry_diff (h : ∀ k, DifferentiableAt ℝ (C k) (pull c x)) (k : Slot) :
    DifferentiableAt ℝ (carry c C k) x :=
  ((h k).comp x (pull_diff c x)).add
    (((h 0).comp x (pull_diff c x)).const_mul (Fin.cases 0 c k))

theorem carry_smooth (h : ∀ k, ContDiff ℝ 1 (C k)) (k : Slot) :
    ContDiff ℝ 1 (carry c C k) :=
  ((h k).comp (pull_smooth c)).add
    ((contDiff_const (c := Fin.cases 0 c k)).mul ((h 0).comp (pull_smooth c)))

theorem divergence_carry (h : ∀ k, DifferentiableAt ℝ (C k) (pull c x)) :
    divergence (carry c C) x = divergence C (pull c x) := by
  have hd (j : Axis) : dx j.succ (carry c C j.succ) x =
      dx j.succ (C j.succ) (pull c x) + c j * dx j.succ (C 0) (pull c x) := by
    rw [← dx_space c x (C j.succ),← dx_space c x (C 0)]
    exact (along (carry_diff c h j.succ) j.succ).unique
      ((along ((diff_iff c x _).mpr (h j.succ)) j.succ).add
        ((along ((diff_iff c x _).mpr (h 0)) j.succ).const_mul (c j)))
  rw [divergence,divergence,Fin.sum_univ_succ (n := 3),Fin.sum_univ_succ (n := 3),carry_time,dx_time]
  simp only [hd,sum_add_distrib]
  ring

theorem transport_carry (C : Current) (f : Scalar) (x : X) :
    (∑ k, carry c C k x * dx k (f ∘ pull c) x) =
      ∑ k, C k (pull c x) * dx k f (pull c x) := by
  rw [Fin.sum_univ_succ (n := 3),Fin.sum_univ_succ (n := 3),carry_time,dx_time]
  simp only [carry_space,dx_space,Function.comp_apply,add_mul,sum_add_distrib,
    mul_comm (c _) (C 0 _),mul_assoc,←mul_sum]
  ring

theorem addScaled_diff (a : ℝ) (ha : ∀ k, DifferentiableAt ℝ (A k) x)
    (hb : ∀ k, DifferentiableAt ℝ (B k) x) (k : Slot) :
    DifferentiableAt ℝ (addScaled A a B k) x :=
  (ha k).add ((hb k).const_mul a)

theorem addScaled_smooth (a : ℝ) (ha : ∀ k, ContDiff ℝ 1 (A k))
    (hb : ∀ k, ContDiff ℝ 1 (B k)) (k : Slot) :
    ContDiff ℝ 1 (addScaled A a B k) :=
  (ha k).add ((contDiff_const (c := a)).mul (hb k))

theorem divergence_addScaled (a : ℝ) (ha : ∀ k, DifferentiableAt ℝ (A k) x)
    (hb : ∀ k, DifferentiableAt ℝ (B k) x) :
    divergence (addScaled A a B) x = divergence A x + a * divergence B x := by
  simp only [divergence,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  exact (along (addScaled_diff a ha hb k) k).unique
    ((along (ha k) k).add ((along (hb k) k).const_mul a))

theorem weighted_diff (h : ∀ i k, DifferentiableAt ℝ (P i k) x) (k : Slot) :
    DifferentiableAt ℝ (weighted c P k) x :=
  DifferentiableAt.sum fun i _ => (h i k).const_mul (c i)

theorem weighted_smooth (h : ∀ i k, ContDiff ℝ 1 (P i k)) (k : Slot) :
    ContDiff ℝ 1 (weighted c P k) :=
  ContDiff.sum (s := univ) fun i _ => (contDiff_const (c := c i)).mul (h i k)

theorem divergence_weighted (h : ∀ i k, DifferentiableAt ℝ (P i k) x) :
    divergence (weighted c P) x = ∑ i, c i * divergence (P i) x := by
  simp only [divergence,mul_sum]
  rw [sum_comm (f := fun i k => c i * dx k (P i k) x)]
  refine sum_congr rfl fun k _ => ?_
  exact (along (weighted_diff c h k) k).unique
    (HasDerivAt.sum (u := univ) fun i _ => (along (h i k) k).const_mul (c i))

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.carry_time
#print axioms Kasumi.Impact.Atlas.Boost.carry_space
#print axioms Kasumi.Impact.Atlas.Boost.carry_diff
#print axioms Kasumi.Impact.Atlas.Boost.carry_smooth
#print axioms Kasumi.Impact.Atlas.Boost.divergence_carry
#print axioms Kasumi.Impact.Atlas.Boost.transport_carry
#print axioms Kasumi.Impact.Atlas.Boost.addScaled_diff
#print axioms Kasumi.Impact.Atlas.Boost.addScaled_smooth
#print axioms Kasumi.Impact.Atlas.Boost.divergence_addScaled
#print axioms Kasumi.Impact.Atlas.Boost.weighted_diff
#print axioms Kasumi.Impact.Atlas.Boost.weighted_smooth
#print axioms Kasumi.Impact.Atlas.Boost.divergence_weighted
