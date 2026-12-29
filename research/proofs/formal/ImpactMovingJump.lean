import ImpactMovingResidual

/-! Covariance of the classical divergences and geometric jumps, even
when one or more rows carry a nonzero defect. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Finset
open Flow (Qty)

variable (c : Vec) (q : Qty) {x : X}

theorem mix_sub (u v : Qty → ℝ) :
    mix c q (fun r => u r - v r) = mix c q u - mix c q v := by
  cases q <;> simp only [mix,mul_sub,sum_sub_distrib] <;> ring

theorem mix_diff {u : Qty → Scalar} (h : ∀ r, DifferentiableAt ℝ (u r) x) :
    DifferentiableAt ℝ (fun y => mix c q (fun r => u r y)) x := by
  cases q with
  | mass => exact h .mass
  | impulse j => exact (h (.impulse j)).add ((h .mass).const_mul (c j))
  | energy =>
    exact ((h .energy).add ((h .mass).const_mul (dot c c / 2))).add
      (DifferentiableAt.sum fun j _ => (h (.impulse j)).const_mul (c j))
  | column k => exact h (.column k)
  | strain j k => exact (h (.strain j k)).sub ((h (.column k)).const_mul (c j))
  | caloric => exact h .caloric

theorem dx_mix {u : Qty → Scalar} (h : ∀ r, DifferentiableAt ℝ (u r) x) (k : Slot) :
    dx k (fun y => mix c q (fun r => u r y)) x = mix c q (fun r => dx k (u r) x) := by
  apply (along (mix_diff c q h) k).unique
  cases q with
  | mass => exact along (h .mass) k
  | impulse j => exact (along (h (.impulse j)) k).add ((along (h .mass) k).const_mul (c j))
  | energy =>
    exact ((along (h .energy) k).add ((along (h .mass) k).const_mul (dot c c / 2))).add
      (HasDerivAt.sum (u := univ) fun j _ => (along (h (.impulse j)) k).const_mul (c j))
  | column a => exact along (h (.column a)) k
  | strain j a =>
    exact (along (h (.strain j a)) k).sub ((along (h (.column a)) k).const_mul (c j))
  | caloric => exact along (h .caloric) k

theorem divergence_mix {C : Qty → Current}
    (h : ∀ r k, DifferentiableAt ℝ (C r k) (pull c x)) :
    divergence (carry c (fun k y => mix c q (fun r => C r k y))) x =
      mix c q (fun r => divergence (C r) (pull c x)) := by
  rw [divergence_carry c (fun k => mix_diff c q (u := fun r => C r k) fun r => h r k)]
  simp only [divergence,mix_sum]
  exact sum_congr rfl fun k _ => dx_mix c q (u := fun r => C r k) (fun r => h r k) k

theorem through_mix {g : Graph} (hg : g.n ≠ 0) (b : Body) (x : X) :
    Flow.through (graph c g) x (Flow.row (body c b) q) =
      mix c q (fun r => Flow.through g (pull c x) (Flow.row b r)) := by
  rw [row_mix,through_carry c hg]
  exact work_mix c q (Flow.row b) (level g) (pull c x)

theorem transfer_mix {g : Graph} (hg : g.n ≠ 0) (l r : Body) (x : X) :
    Flow.transfer (graph c g) x (body c l) (body c r) q =
      mix c q (Flow.transfer g (pull c x) l r) := by
  unfold Flow.transfer
  simp only [through_mix c q hg,mix_sub]

variable {I : Type}

theorem density_mix (i : I) {m : Flow.State I} (h : Flow.smooth_all m) (x : X) :
    density (Flow.flux i q) (state c m) x =
      mix c q (fun r => density (Flow.flux i r) m (pull c x)) := by
  rw [density,flux_mix]
  exact divergence_mix c q (C := fun r => Flow.flux i r m)
    fun r k => (h i r k).differentiable le_rfl _

theorem jump_mix (i : I) {e : Flow.Face I} (he : e.g.n ≠ 0) :
    jump (Flow.flux i q) (edge c e) = mix c q (fun r => jump (Flow.flux i r) e) := by
  have h := transfer_mix c q he (e.l.phase i) (e.r.phase i) (point (edge c e))
  rw [edge_point c he] at h
  exact h

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.mix_sub
#print axioms Kasumi.Impact.Atlas.Boost.mix_diff
#print axioms Kasumi.Impact.Atlas.Boost.dx_mix
#print axioms Kasumi.Impact.Atlas.Boost.divergence_mix
#print axioms Kasumi.Impact.Atlas.Boost.through_mix
#print axioms Kasumi.Impact.Atlas.Boost.transfer_mix
#print axioms Kasumi.Impact.Atlas.Boost.density_mix
#print axioms Kasumi.Impact.Atlas.Boost.jump_mix
