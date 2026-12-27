import ExactCG
import FullKrylov
import GrainExchangeMobility

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

open Module ExactCG FullKrylov
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (b x : E)

/-! Restriction of a weighted CG recurrence to any invariant space
containing its initial residual. The implementation still runs on the
ambient arrays, which need no basis for the restricted space. -/

variable (S : Submodule ℝ E) (stable : ∀ y ∈ S, T y ∈ S)

def pullForm : S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => M u v)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def restore (s : State S) : State E := ⟨x + s.x,s.r,s.p⟩

theorem restore_zero (s : State S) : (restore x S s).r = 0 ↔ s.r = 0 :=
  ⟨fun h => Subtype.ext h,fun h => by rw [restore]; simp [h]⟩

include stable
theorem restore_next (s : State S) :
    nextState M T (restore x S s) =
      restore x S (nextState (pullForm M S) (T.restrict stable) s) := by
  change State.mk ((x + (s.x:E)) + alpha M T (restore x S s) • (s.p:E)) _ _ = _
  rw [add_assoc]
  rfl

theorem restore_step (s : State S) :
    step M T (restore x S s) =
      restore x S (step (pullForm M S) (T.restrict stable) s) := by
  rw [step,step]
  by_cases h : s.r=0
  · rw [if_pos h,if_pos ((restore_zero _ _ _).mpr h)]
  · rw [if_neg h,if_neg (fun he => h ((restore_zero _ _ _).mp he)),restore_next _ _ _ _ stable]

theorem restore_run (start : b-T x ∈ S) (n : ℕ) :
    run M T b x n =
      restore x S (run (pullForm M S) (T.restrict stable) ⟨b-T x,start⟩ 0 n) := by
  induction n with
  | zero =>
    rw [run,run,map_zero,sub_zero]
    simp only [restore,Submodule.coe_zero,add_zero]
  | succ n ih => rw [run,run,ih,restore_step _ _ _ _ stable]

theorem restore_solution (start : b-T x ∈ S) (n : ℕ) :
    solve M T b x n =
      x + (solve (pullForm M S) (T.restrict stable) ⟨b-T x,start⟩ 0 n : S).val := by
  rw [solve,restore_run _ _ _ _ _ stable start]
  rfl

variable (ms : ∀ y z, M y z = M z y) (mp : ∀ y, y ≠ 0 → 0 < M y y)
  (ts : ∀ y z, M y (T z) = M z (T y)) (tp : ∀ y ∈ S, y ≠ 0 → 0 < M y (T y))

include ms mp ts tp
theorem restricted_setup : Setup (pullForm M S) (T.restrict stable) ⊤ := by
  exact ⟨fun u v => ms u v,fun u hu => mp u (fun h => hu (Subtype.ext h)),fun u v => ts u v,
    fun u hu => tp u u.property (fun h => hu (Subtype.ext h)),fun _ _ => Submodule.mem_top⟩

variable [FiniteDimensional ℝ E]

theorem restricted_exact (start : b-T x ∈ S) (n : ℕ) (hn : finrank ℝ S ≤ n) :
    T (solve M T b x n) = b := by
  have h := restricted_setup M T S stable ms mp ts tp
  have he := ExactCG.exact _ _ (⟨b-T x,start⟩ : S) 0 ⊤ h.bs h.bp h.sa h.ap h.stab
    Submodule.mem_top n (by rw [finrank_top]; exact hn)
  rw [restore_solution _ _ _ _ _ stable start,map_add]
  exact (congrArg (T x + ·) (congrArg Subtype.val he)).trans (add_sub_cancel _ _)

theorem restricted_denominators (start : b-T x ∈ S) (n : ℕ) :
    let s := run M T b x n
    s.r ≠ 0 → 0 < M s.p (T s.p) ∧ 0 < M s.r s.r ∧ 0 < alpha M T s := by
  have h := restricted_setup M T S stable ms mp ts tp
  have hd := ExactCG.denominators (x:=0) (b:=(⟨b-T x,start⟩ : S)) h Submodule.mem_top n
  rw [restore_run _ _ _ _ _ stable start]
  intro _ hr
  exact hd (fun h => hr ((restore_zero _ _ _).mpr h))

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.restore_zero
#print axioms Kasumi.GrainExchange.restore_next
#print axioms Kasumi.GrainExchange.restore_step
#print axioms Kasumi.GrainExchange.restore_run
#print axioms Kasumi.GrainExchange.restore_solution
#print axioms Kasumi.GrainExchange.restricted_setup
#print axioms Kasumi.GrainExchange.restricted_exact
#print axioms Kasumi.GrainExchange.restricted_denominators
