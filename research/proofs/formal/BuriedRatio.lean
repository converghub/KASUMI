import BuriedNewton

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def penultimate (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => C n

def ratio (C : ℕ → ℝ) (n : ℕ) := penultimate C n/C n

variable (xs : List ℝ)
theorem lower (p : ℝ) : penultimate (coeffs (p::xs)) (p::xs).length =
    coeffs xs xs.length+(p+3)*penultimate (coeffs xs) xs.length := by
  cases xs with
  | nil => simp [penultimate,coefficient_zero]
  | cons x xs => rw [List.length_cons,penultimate,List.length_cons,penultimate,coeffs]

theorem top_pos (hx : ∀ p ∈ xs, 1 < p) : 0 < coeffs xs xs.length := by
  induction xs with
  | nil => simp [coefficient_zero]
  | cons p xs ih =>
    rw [top]
    exact mul_pos (by linarith only [hx p List.mem_cons_self])
      (ih fun z hz => hx z (List.mem_cons_of_mem _ hz))

theorem ratio_inverse (hx : ∀ p ∈ xs, 1 < p) :
    ratio (coeffs xs) xs.length = testSum xs invPressure := by
  induction xs with
  | nil => simp [ratio,penultimate,testSum]
  | cons p xs ih =>
    have hu := fun z hz => hx z (List.mem_cons_of_mem p hz)
    have ht := top_pos xs hu
    have hp : 0 < p+3 := by linarith only [hx p List.mem_cons_self]
    rw [ratio,lower,top,show testSum (p::xs) invPressure = invPressure p+testSum xs invPressure
      from rfl,←ih hu,ratio,invPressure]
    field_simp
    exact mul_comm ..

theorem ratio_table {S : ℕ → ℝ} (hx : ∀ p ∈ xs, 1 < p)
    (hS : ∀ j ≤ xs.length, S j = negatives xs j) :
    ratio (table S xs.length) xs.length = testSum xs invPressure := by
  rw [←ratio_inverse xs hx,ratio,ratio,table_exact xs _ hS _ le_rfl]
  congr 1
  cases e : xs.length with
  | zero => rfl
  | succ n =>
    rw [penultimate,penultimate,←e]
    exact table_exact xs _ hS _ (by omega)

end Kasumi.Buried
#print axioms Kasumi.Buried.lower
#print axioms Kasumi.Buried.top_pos
#print axioms Kasumi.Buried.ratio_inverse
#print axioms Kasumi.Buried.ratio_table
