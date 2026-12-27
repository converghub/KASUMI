import GrainExchangeRestrict

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

open Module ExactCG FullKrylov
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (b x : E)

/-! The exact CG work objective increases at every nonterminal step.
The statement survives restriction to an invariant residual space. -/

def cgValue (v : E) := 2 * M v b - M v (T v)

theorem value_variation (ms : ∀ y z, M y z = M z y)
    (ts : ∀ y z, M y (T z) = M z (T y)) (p : E) (t : ℝ) :
    cgValue M T b (x+t • p) - cgValue M T b x =
      2*t*M (b-T x) p - t^2 * M p (T p) := by
  simp only [cgValue,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,ms b p,ms (T x) p,ts x p]
  ring

theorem progress_amount (h : Setup M T ⊤) (s : State E) (W : Submodule ℝ E)
    (valid : Valid M T b ⊤ W s) (hr : s.r ≠ 0) :
    cgValue M T b (step M T s).x - cgValue M T b s.x =
      alpha M T s * M s.r s.r := by
  have hp := (ExactCG.positive h valid hr).1
  have hz := valid.ortho _ valid.link
  rw [map_sub,sub_eq_zero] at hz
  rw [step,if_neg hr,nextState,value_variation _ _ _ _ h.bs h.sa,← valid.correct,hz,alpha]
  field_simp
  ring

variable [FiniteDimensional ℝ E]

theorem progress_iff (h : Setup M T ⊤) (n : ℕ) :
    cgValue M T b (solve M T b x n) ≤ cgValue M T b (solve M T b x (n+1)) ∧
    (cgValue M T b (solve M T b x n) < cgValue M T b (solve M T b x (n+1)) ↔
      T (solve M T b x n) ≠ b) := by
  obtain ⟨W,v,_⟩ := progress (b:=b) (x:=x) h Submodule.mem_top n
  let s := run M T b x n
  change cgValue M T b s.x ≤ cgValue M T b (step M T s).x ∧
    (cgValue M T b s.x < cgValue M T b (step M T s).x ↔ T s.x ≠ b)
  have hc : s.r = 0 ↔ T s.x = b := by rw [show s.r = _ from v.correct,sub_eq_zero,eq_comm]
  by_cases hr : s.r=0
  · rw [step,if_pos hr,(hc.mp hr)]
    simp
  · have hh : cgValue M T b s.x < cgValue M T b (step M T s).x := by
      rw [← sub_pos,progress_amount M T b h s W v hr]
      obtain ⟨_,h₁,h₂⟩ := ExactCG.positive h v hr
      exact mul_pos h₂ h₁
    exact ⟨hh.le,iff_of_true hh (fun he => hr (hc.mpr he))⟩

variable (ms : ∀ y z, M y z = M z y) (mp : ∀ y, y ≠ 0 → 0 < M y y)
  (ts : ∀ y z, M y (T z) = M z (T y))
  (S : Submodule ℝ E) (stable : ∀ y ∈ S, T y ∈ S) (start : b - T 0 ∈ S)
  (pos : ∀ y ∈ S, y ≠ 0 → 0 < M y (T y))

include stable start
omit [FiniteDimensional ℝ E] in
theorem restricted_value (n : ℕ) :
    cgValue M T b (solve M T b 0 n) =
      cgValue (pullForm M S) (T.restrict stable) (⟨b-T 0,start⟩ : S)
        (solve (pullForm M S) (T.restrict stable) ⟨b-T 0,start⟩ 0 n) := by
  rw [restore_solution _ _ _ _ _ stable start,zero_add]
  let y := solve (pullForm M S) (T.restrict stable) (⟨b-T 0,start⟩ : S) 0 n
  change cgValue M T b y.val = cgValue M T (b-T 0) y.val
  rw [map_zero,sub_zero]

include ms mp ts pos
theorem restricted_progress (n : ℕ) :
    cgValue M T b (solve M T b 0 n) ≤ cgValue M T b (solve M T b 0 (n+1)) := by
  rw [restricted_value M T b S stable start,restricted_value M T b S stable start (n+1)]
  exact (progress_iff _ _ _ _ (restricted_setup _ _ _ stable ms mp ts pos) n).1

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.value_variation
#print axioms Kasumi.GrainExchange.progress_amount
#print axioms Kasumi.GrainExchange.progress_iff
#print axioms Kasumi.GrainExchange.restricted_value
#print axioms Kasumi.GrainExchange.restricted_progress
