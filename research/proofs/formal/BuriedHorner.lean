import BuriedRatio

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def translate (S : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => S k
  | m+1,k => -(translate S m (k+1)) + (-3)*translate S m k

def shiftPowers (S : ℕ → ℝ) (m : ℕ) := translate S m 0

variable (xs : List ℝ)

theorem translate_powers (m k : ℕ) :
    translate (powers xs) m k = testSum xs (fun p => p^k*(-(p+3))^m) := by
  induction m generalizing k with
  | zero => simp [translate,powers]
  | succ m ih =>
    rw [translate,ih,ih,←neg_one_mul,←test_scale,←test_scale,←test_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [pow_succ,pow_succ]
    ring

theorem translate_equal {S U : ℕ → ℝ} (m k : ℕ) (he : ∀ j ≤ m+k, S j = U j) :
    translate S m k = translate U m k := by
  induction m generalizing k with
  | zero => exact he _ (by omega)
  | succ m ih =>
    rw [translate,translate,ih (k+1) (fun j hj => he j (by omega)),
      ih k (fun j hj => he j (by omega))]

theorem shift_exact {S : ℕ → ℝ} (n : ℕ) (he : ∀ j ≤ n, S j = powers xs j) :
    shiftPowers S n = negatives xs n := by
  rw [shiftPowers,translate_equal n 0 (U:=powers xs) (by simpa),translate_powers]
  simp [negatives]

theorem sum_rates {S : ℕ → ℝ} (hx : ∀ p ∈ xs, 1 < p)
    (he : ∀ j ≤ xs.length, S j = powers xs j) (hn : 1 ≤ xs.length) :
    testSum xs rate = S 1-5*xs.length+16*ratio (table (shiftPowers S) xs.length) xs.length := by
  rw [he 1 hn,ratio_table xs hx (fun j hj => shift_exact xs j (fun k hk => he k (hk.trans hj))),
    powers,mul_comm (5:ℝ),←test_constant xs 5,sub_eq_add_neg,←neg_one_mul (testSum xs _),
    ←test_scale,←test_add,←test_scale,←test_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  let a : Range := ⟨p,p,hx p hp,le_rfl⟩
  rw [rate_form (a:=a) ⟨le_rfl,le_rfl⟩,invPressure]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.translate_powers
#print axioms Kasumi.Buried.translate_equal
#print axioms Kasumi.Buried.shift_exact
#print axioms Kasumi.Buried.sum_rates
