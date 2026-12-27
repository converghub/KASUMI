import GrainExchangeProgress
import GrainExchangeFirst

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

open Module ExactCG FullKrylov
variable (d : Point B → ℝ) (t : ℝ)

/-! Any exact prefix started at zero is dissipative, including prefixes
shorter than the index required for full slip cancellation. Increasing the
number of iterations improves the penalized objective for implicit drag. -/

variable (hd : ∀ q, 0 < d q) (hc : Closed a.grid u)
include hd hc

theorem functional_value (J : Impulses B) :
    functional a u z d t J =
      cgValue (form a d) (implicitOp a d t) (drive a u z d) J := by
  rw [functional,energy_objective _ _ _ _ hc,cgValue,form_drive _ _ _ _ _ hd,
    implicit_energy _ _ _ _ hd,weightedSq]
  ring

theorem drag_domain (ht : 0 ≤ t) (J : Impulses B)
    (h : J ∈ cyclic (implicitOp a d t) (drive a u z d - implicitOp a d t 0))
    (hj : J ≠ 0) :
    0 < form a d J (implicitOp a d t J) := by
  rcases ht.eq_or_lt with hh|hh
  · subst t
    have he : implicitOp a d 0 = act a d := by simp [implicitOp,shifted]
    rw [he] at h ⊢
    exact cyclic_positive _ _ _ _ _ hd hc _ h hj
  · exact implicit_positive a d t J hd hh hj

theorem prefix_growth (ht : 0 ≤ t) (n : ℕ) :
    functional a u z d t (implicitTrial a u z d t n) ≤
      functional a u z d t (implicitTrial a u z d t (n+1)) := by
  let T := implicitOp a d t
  let b := drive a u z d
  rw [functional_value _ _ _ _ _ hd hc,functional_value _ _ _ _ _ hd hc]
  exact restricted_progress _ _ _ (form_symmetry a d) (fun J => form_pos a d J hd)
    (fun J K => implicit_symmetry a d t J K hd) _ (closed T (b-T 0)).2 (closed T (b-T 0)).1
    (drag_domain a u z d t hd hc ht) n

theorem prefix_safe (ht : 0 ≤ t) (n : ℕ) :
    let J := implicitTrial a u z d t n
    0 ≤ t * weightedSq a d J ∧ t * weightedSq a d J ≤ reduction a u z J := by
  have h : 0 ≤ functional a u z d t (implicitTrial a u z d t n) := by
    induction n with
    | zero =>
      rw [functional_value _ _ _ _ _ hd hc]
      simp [implicitTrial,solve,run,cgValue]
    | succ n ih => exact ih.trans (prefix_growth a u z d t hd hc ht n)
  exact ⟨mul_nonneg ht (form_nn _ _ _ hd),sub_nonneg.mp h⟩

theorem sticking_monotone :
    Monotone (fun n => reduction a u z (iterate a u z d 0 n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have hh := prefix_growth a u z d 0 hd hc le_rfl n
  simpa only [functional,implicitTrial,implicitOp,shifted,zero_smul,add_zero,zero_mul,sub_zero,
    iterate] using hh

theorem prefix_line (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    achieved a u z d θ ≤ reduction a u z (iterate a u z d 0 n) := by
  refine le_trans ?_ (sticking_monotone _ _ _ _ hd hc hn)
  dsimp only
  rw [first_accelerated _ _ _ _ hd]
  exact adaptive_best _ _ _ _ hc θ

theorem prefix_decrease (hg : ∀ q, factor a q ≤ d q) (n : ℕ) (hn : 1 ≤ n) :
    floorPay a u z d 1 ≤ reduction a u z (iterate a u z d 0 n) :=
  (trial_lower _ _ _ hc d hg 1).trans (prefix_line _ _ _ _ hd hc n hn 1)

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.functional_value
#print axioms Kasumi.GrainExchange.drag_domain
#print axioms Kasumi.GrainExchange.prefix_growth
#print axioms Kasumi.GrainExchange.prefix_safe
#print axioms Kasumi.GrainExchange.sticking_monotone
#print axioms Kasumi.GrainExchange.prefix_line
#print axioms Kasumi.GrainExchange.prefix_decrease
