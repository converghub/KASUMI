import ImpactBoostMixture
import ImpactBoostMach

/-! The local laws are equivariant under the full additive group of
inertial translations. The inverse is a translation by the opposite
velocity. No restriction on the laboratory speed enters the equivalences. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

variable (c : Vec) {I : Type}

theorem body_zero (b : Body) : body 0 b = b := by
  simp only [body,Function.comp_def,pull_zero,add_zero]

theorem body_add (d : Vec) (b : Body) : body d (body c b) = body (c + d) b := by
  simp only [body,Function.comp_def,pull_add,add_assoc]

theorem body_cancel (b : Body) : body (-c) (body c b) = b := by
  rw [body_add,add_neg_cancel,body_zero]

theorem state_zero (m : Flow.State I) : state 0 m = m := by
  simp only [state,Function.comp_def,pull_zero,body_zero]

theorem state_add (d : Vec) (m : Flow.State I) :
    state d (state c m) = state (c + d) m := by
  simp only [state,Function.comp_def,pull_add,body_add]

theorem state_cancel (m : Flow.State I) : state (-c) (state c m) = m := by
  rw [state_add,add_neg_cancel,state_zero]

theorem smooth_iff (m : Flow.State I) :
    Flow.smooth_all (state c m) ↔ Flow.smooth_all m := by
  refine ⟨fun h => ?_,smooth_all c⟩
  simpa only [state_cancel] using smooth_all (-c) h

theorem interior_iff [Fintype I] (m : Flow.State I) (x : X) :
    Flow.Interior (state c m) x ↔ Flow.Interior m (pull c x) := by
  refine ⟨fun h => ?_,interior c⟩
  have ht := interior (-c) (m := state c m) (x := pull c x) (by rw [pull_cancel]; exact h)
  rwa [state_cancel] at ht

theorem dot_cancel (n : Vec) (D : ℝ) : D + dot n c + dot n (-c) = D := by
  simp only [dot,Pi.neg_apply,mul_neg,sum_neg_distrib,add_neg_cancel_right]

variable (l r : Body) (x : X) (n : Vec) (D : ℝ)

theorem rank_one_iff (k : Axis) :
    Piola.RankOne (body c l) (body c r) n (D + dot n c) x k ↔
      Piola.RankOne l r n D (pull c x) k := by
  refine ⟨fun h => ?_,rank_one c⟩
  have ht := rank_one (-c) (l := body c l) (r := body c r) (n := n)
    (D := D + dot n c) (x := pull c x) (k := k) (by rw [pull_cancel]; exact h)
  rwa [body_cancel,body_cancel,dot_cancel] at ht

theorem piola_jump_iff (k : Axis) :
    Piola.Jump (body c l) (body c r) n (D + dot n c) x k ↔
      Piola.Jump l r n D (pull c x) k := by
  refine ⟨fun h => ?_,piola_jump c⟩
  have ht := piola_jump (-c) (l := body c l) (r := body c r) (n := n)
    (D := D + dot n c) (x := pull c x) (k := k) (by rw [pull_cancel]; exact h)
  rwa [body_cancel,body_cancel,dot_cancel] at ht

theorem law_iff (w s j : ℝ) (f : Vec) (e : ℝ) :
    Interface.Law (body c l) (body c r) x n (D + dot n c) w s j f (e + dot f c) ↔
      Interface.Law l r (pull c x) n D w s j f e := by
  refine ⟨fun h => ?_,law c⟩
  have ht := law (-c) (l := body c l) (r := body c r) (n := n)
    (D := D + dot n c) (x := pull c x) (w := w) (s := s) (j := j) (f := f)
    (e := e + dot f c) (by rw [pull_cancel]; exact h)
  rwa [body_cancel,body_cancel,dot_cancel,dot_cancel] at ht

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.body_zero
#print axioms Kasumi.Impact.Atlas.Boost.body_add
#print axioms Kasumi.Impact.Atlas.Boost.body_cancel
#print axioms Kasumi.Impact.Atlas.Boost.state_zero
#print axioms Kasumi.Impact.Atlas.Boost.state_add
#print axioms Kasumi.Impact.Atlas.Boost.state_cancel
#print axioms Kasumi.Impact.Atlas.Boost.smooth_iff
#print axioms Kasumi.Impact.Atlas.Boost.interior_iff
#print axioms Kasumi.Impact.Atlas.Boost.dot_cancel
#print axioms Kasumi.Impact.Atlas.Boost.rank_one_iff
#print axioms Kasumi.Impact.Atlas.Boost.piola_jump_iff
#print axioms Kasumi.Impact.Atlas.Boost.law_iff
