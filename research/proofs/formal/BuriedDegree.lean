import BuriedData

/-! A forward difference filtration without coefficients. The mesh d can be any real number. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def diff (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - f (x+d)

def Low (d : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x, diff d f x = 0
  | n+1, f => Low d n (diff d f)

variable {d : ℝ} {n m : ℕ} {f g₁ : ℝ → ℝ}

theorem low_const (d : ℝ) (n : ℕ) (c : ℝ) : Low d n (fun _ => c) := by
  induction n generalizing c with
  | zero => simp [Low,diff]
  | succ n ih => rw [Low,show diff d (fun _ => c) = (fun _ => 0) by ext x; simp [diff]]; exact ih 0

theorem low_succ (hf : Low d n f) : Low d (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [Low]
    rw [show diff d f = (fun _ => 0) from funext hf]
    exact low_const ..
  | succ n ih => exact ih (f:=diff d f) hf

theorem low_enlarge (hf : Low d n f) (hn : n ≤ m) : Low d m f := by
  induction hn with
  | refl => exact hf
  | step _ ih => exact low_succ ih

theorem low_add (hf : Low d n f) (hg : Low d n g₁) : Low d n (fun x => f x+g₁ x) := by
  have he (f g₁ : ℝ → ℝ) : diff d (fun x => f x+g₁ x) = fun x => diff d f x+diff d g₁ x := by
    ext x
    unfold diff
    ring
  induction n generalizing f g₁ with
  | zero => rw [Low,he]; intro x; simp only [hf x,hg x,add_zero]
  | succ n ih => rw [Low,he]; exact ih (f:=diff d f) (g₁:=diff d g₁) hf hg

theorem low_scale (hf : Low d n f) (c : ℝ) : Low d n (fun x => c*f x) := by
  have he (f : ℝ → ℝ) : diff d (fun x => c*f x) = fun x => c*diff d f x := by
    ext x
    unfold diff
    ring
  induction n generalizing f with
  | zero => rw [Low,he]; intro x; simp only [hf x,mul_zero]
  | succ n ih => rw [Low,he]; exact ih (f:=diff d f) hf

end Kasumi.Buried
#print axioms Kasumi.Buried.low_const
#print axioms Kasumi.Buried.low_succ
#print axioms Kasumi.Buried.low_enlarge
#print axioms Kasumi.Buried.low_add
#print axioms Kasumi.Buried.low_scale
