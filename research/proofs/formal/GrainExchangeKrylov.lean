import GrainExchangeRestrict

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

open Module ExactCG FullKrylov
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (b x : E)

/-! Reachability in exact arithmetic. Positivity is required only on
the cyclic space of the initial residual, which can be much smaller than
the impulse array. This also covers compatible singular systems. -/

theorem search_inclusion (n : ℕ) :
    let s := run M T b x n
    s.x - x ∈ space T (b-T x) n ∧
      s.r ∈ space T (b-T x) (n+1) ∧ s.p ∈ space T (b-T x) (n+1) := by
  induction n with
  | zero =>
    have hr : b-T x ∈ space T (b-T x) 1 :=
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    exact ⟨by simp [run],hr,hr⟩
  | succ n ih =>
    let D := space T (b-T x) (n+1)
    let W := space T (b-T x) (n+1+1)
    let s := run M T b x n
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have hx : s.x-x ∈ D := growing _ _ _ h₁
    have hr : s.r ∈ W := growing _ _ _ h₂
    have hp : s.p ∈ W := growing _ _ _ h₃
    have ht : T s.p ∈ W := Submodule.mem_sup_right (Submodule.mem_map_of_mem h₃)
    rw [run,step]
    split
    · exact ⟨hx,hr,hp⟩
    have he : ExactCG.residual M T s ∈ W := W.sub_mem hr (W.smul_mem _ ht)
    refine ⟨?_,he,W.add_mem he (W.smul_mem _ hp)⟩
    change s.x + alpha M T s • s.p - x ∈ D
    rw [add_sub_right_comm]
    exact D.add_mem hx (D.smul_mem _ h₃)

variable [FiniteDimensional ℝ E]
theorem grade_needed (n : ℕ) (ok : T (solve M T b x n) = b) : grade T (b-T x) ≤ n := by
  apply ((reach_iff T b x n).mp ?_).1
  exact ⟨_,(search_inclusion M T b x n).1,by rw [add_sub_cancel]; exact ok⟩

theorem restricted_minimum
    (pos : ∀ y ∈ cyclic T (b-T x), y ≠ 0 → 0 < M y (T y))
    (n : ℕ) (f : E → ℝ) (fz : f 0 = 0) (fp : ∀ y, y ≠ 0 → 0 < f y) :
    ((∃ d, Minimizes T b x n f d) ∧
      (∀ d, Minimizes T b x n f d → T (x+d)=b)) ↔ grade T (b-T x) ≤ n := by
  rw [gmres_iff _ _ _ _ _ fz fp]
  refine ⟨fun h => h.1,fun hn => ⟨hn,?_⟩⟩
  intro y hy z hz h
  apply sub_eq_zero.mp
  by_contra hne
  have hh := pos (y-z) ((cyclic T _).sub_mem hy hz) hne
  rw [map_sub T,h,sub_self,map_zero] at hh
  exact (lt_irrefl _ hh)

variable (ms : ∀ y z, M y z = M z y) (mp : ∀ y, y ≠ 0 → 0 < M y y)
  (ts : ∀ y z, M y (T z) = M z (T y))
  (pos : ∀ y ∈ cyclic T (b-T x), y ≠ 0 → 0 < M y (T y))

include ms mp ts pos
theorem grade_exact (n : ℕ) : T (solve M T b x n) = b ↔ grade T (b-T x) ≤ n :=
  ⟨grade_needed _ _ _ _ n,restricted_exact _ _ _ _ _ (closed T (b-T x)).2
    ms mp ts pos (closed T (b-T x)).1 n⟩

theorem grade_rank : grade T (b-T x) ≤ finrank ℝ (LinearMap.range T) := by
  have he := (grade_exact M T b x ms mp ts pos _).mpr le_rfl
  have hb : b ∈ LinearMap.range T := ⟨_,he⟩
  exact grade_le _ _ _ (fun y _ => LinearMap.mem_range_self T y)
    ((LinearMap.range T).sub_mem hb (LinearMap.mem_range_self T x))

theorem grade_safe (n : ℕ) :
    let s := run M T b x n
    s.r ≠ 0 → 0 < M s.p (T s.p) ∧ 0 < M s.r s.r ∧ 0 < alpha M T s :=
  restricted_denominators _ _ _ _ _ (closed T (b-T x)).2 ms mp ts pos (closed T (b-T x)).1 n

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.search_inclusion
#print axioms Kasumi.GrainExchange.grade_needed
#print axioms Kasumi.GrainExchange.restricted_minimum
#print axioms Kasumi.GrainExchange.grade_exact
#print axioms Kasumi.GrainExchange.grade_rank
#print axioms Kasumi.GrainExchange.grade_safe
