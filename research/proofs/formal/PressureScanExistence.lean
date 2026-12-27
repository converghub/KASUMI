import FiberDecision

/-! The executable consistency test is both sound and complete, without assuming that a rational witness exists. -/
namespace Kasumi.PressureScan
open Cut Finset

open Buried Buried.Hermite

def realize (o : Data) (k : ℕ) : Fiber.Finding :=
  Fiber.decision (matrices o) (limitsQ o) k

variable (o : Data) {a : Buried.Range} (h : On o a)
variable (hn : 0 < o.n) (hs : 0 ≤ (o.s:ℝ))
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (k : ℕ)
  (h₀ : realRow o.raw 0=4*(o.n:ℝ))

include h hn hs
theorem real_slice (x : ℝ) :
    x ∈ Fiber.interval (limitsQ o) ∧ Fiber.Fits (matrices o) x ↔
      Slice a o.n o.s o.ε (realRow o.raw) x := by
  rw [restrict hn hs,Fiber.Fits,exact_system o h,system_iff]
  change x ∈ Set.Icc (br (limitsQ o)).1 (br (limitsQ o)).2 ∧ _ ↔ _
  rw [limits_cast o h]
  rfl

include h₀
theorem realizable :
    (realize o k).yes=true ↔ ∃ A : Train a, FitsScan D b y α A o.n o.s o.ε (realRow o.raw) := by
  rw [realize,Fiber.decides,Fiber.Solvable]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨A,hA,_⟩ := (slice_iff D b y α hn hs h₀).mp ((real_slice o h hn hs c).mp hc)
    exact ⟨A,hA⟩
  rintro ⟨A,hA⟩
  exact ⟨product A,(real_slice o h hn hs _).mpr (enters D b y α hn hs h₀ hA)⟩

theorem realize_window (hy : (realize o k).yes=true) :
    ∃ A : Train a, FitsScan D b y α A o.n o.s o.ε (realRow o.raw) ∧
       product A ∈ Fiber.interval (realize o k).window := by
  obtain ⟨hsu,c,hc,hw⟩ := Fiber.pinpoint (matrices o) (limitsQ o) k hy
  obtain ⟨A,hA,rfl⟩ := (slice_iff D b y α hn hs h₀).mp
    ((real_slice o h hn hs c).mp ⟨hsu hc,hw⟩)
  exact ⟨A,hA,hc⟩

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.real_slice
#print axioms Kasumi.PressureScan.realizable
#print axioms Kasumi.PressureScan.realize_window
