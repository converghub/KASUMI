import BuriedPower

/-! Two equal-length trains implementing a difference stencil using positive multiplicities only. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def tiles (d : ℝ) : ℕ → Bool → ℝ → List ℝ
  | 0, false, x => [x]
  | 0, true, x => [x+d]
  | n+1, e, x => tiles d n e x ++ tiles d n (!e) (x+d)

def testSum (s : List ℝ) (f : ℝ → ℝ) := (s.map f).sum
def gap (d : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  testSum (tiles d n false x) f-testSum (tiles d n true x) f

variable (d : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ)

theorem count (e : Bool) : (tiles d n e x).length = 2^n := by
  induction n generalizing x e with
  | zero => cases e <;> simp [tiles]
  | succ n ih => simp [tiles,ih,pow_succ]; omega

theorem support (hd : 0 ≤ d) (e : Bool) {z : ℝ} (hz : z ∈ tiles d n e x) :
    z ∈ Icc x (x+(n+1:ℝ)*d) := by
  induction n generalizing e x with
  | zero =>
    cases e <;> simp [tiles] at hz <;> subst z <;> simp [hd]
  | succ n ih =>
    rw [tiles,List.mem_append] at hz
    push_cast
    rcases hz with hz|hz
    · obtain ⟨h1,h2⟩ := ih x e hz
      exact ⟨h1,by linarith only [hd,h2]⟩
    obtain ⟨h1,h2⟩ := ih (x+d) (!e) hz
    exact ⟨by linarith only [h1,hd],by linarith only [h2]⟩

theorem level_zero : gap d 0 f x = diff d f x := by
  simp [gap,diff,tiles,testSum]

theorem refine : gap d (n+1) f x = gap d n f x-gap d n f (x+d) := by
  simp [gap,tiles,testSum]
  ring

theorem translation : gap d (n+1) f x = gap d n (diff d f) x := by
  induction n generalizing x with
  | zero => rw [refine,level_zero,level_zero,level_zero]; rfl
  | succ n ih => rw [refine,ih,ih,refine]

theorem discard (hf : Low d n f) :
    testSum (tiles d n false x) f = testSum (tiles d n true x) f := by
  apply sub_eq_zero.mp
  change gap d n f x = 0
  induction n generalizing f with
  | zero => rw [level_zero]; exact hf x
  | succ n ih => rw [translation]; exact ih (diff d f) hf

end Kasumi.Buried
#print axioms Kasumi.Buried.count
#print axioms Kasumi.Buried.support
#print axioms Kasumi.Buried.level_zero
#print axioms Kasumi.Buried.refine
#print axioms Kasumi.Buried.translation
#print axioms Kasumi.Buried.discard
