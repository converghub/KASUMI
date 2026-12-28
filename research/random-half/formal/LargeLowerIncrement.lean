import LargeLowerPotential

/-! Pair insertion, and an explicit bound on the envelope at the original population size. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Potential
open Tilt Real

def excess (x : ℝ) := exp x + exp (-x) - 2

theorem excess_pos (x : ℝ) : 0 ≤ excess x := by
  unfold excess
  linarith only [add_one_le_exp x,add_one_le_exp (-x)]

theorem bump (n : ℕ) (v x : ℝ) :
    (1000/999*main v+4*extra n v)*(excess x/4) ≤
      cap n (v+2*Tilt.price (x/2))-cap n v := by
  have hu := mul_le_mul_of_nonneg_left
    (pair_bound (by norm_num : (0:ℝ)<999/1000) (by norm_num) x) (exp_pos (v/(999/1000))).le
  have he := mul_le_mul_of_nonneg_left
    (pair_bound (by norm_num : (0:ℝ)<1/4) (by norm_num) x) (exp_pos (4*v+(2000-n)/10)).le
  unfold cap main extra excess
  rw [show (v+2*Tilt.price (x/2))/(999/1000) = v/(999/1000)+2*(Tilt.price (x/2)/(999/1000)) by ring,
    show 4*(v+2*Tilt.price (x/2))+(2000-n)/10 = 4*v+(2000-n)/10+2*(Tilt.price (x/2)/(1/4)) by ring,
    exp_add (v/(999/1000)),exp_add (4*v+(2000-n)/10)]
  linarith only [hu,he]

theorem step (n k : ℕ) {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    ((n+2).choose (k+1):ℝ)*cap (n+2) v + excess x * (n.choose k * cap n v) ≤
      ((n+2).choose (k+1):ℝ)*cap (n+2) (v+2*Tilt.price (x/2)) := by
  have h1 := mul_le_mul_of_nonneg_right (budget n k hv)
    (div_nonneg (excess_pos x) (show (0:ℝ) ≤ 4 by norm_num))
  have h2 := mul_le_mul_of_nonneg_left (bump (n+2) v x)
    (Nat.cast_nonneg (α:=ℝ) ((n+2).choose (k+1)))
  linarith only [h1,h2]

theorem base (n : ℕ) {v : ℝ} (hv : 0 ≤ v) : 1 ≤ cap n v :=
  le_add_of_le_of_nonneg (one_le_exp_iff.mpr (by positivity)) (exp_pos _).le

theorem charge {n : ℕ} {v : ℝ} (hn : 5000 ≤ n) (hv : 0 ≤ v) (ht : v ≤ 30) :
    cap n v ≤ exp (v/(999/1000) + 1/10000) := by
  have hh : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have he : extra n v ≤ exp (-180) := exp_le_exp.mpr (by linarith only [hh,ht])
  have hx : exp (-180) ≤ 1/10000 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤180)]
  have h1 : 1 ≤ main v := one_le_exp_iff.mpr (by positivity)
  rw [exp_add,cap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (1/10000)) (exp_pos _).le)
  change _ ≤ main v * _
  linarith only [he,hx,h1]

end Potential

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Potential.step
#print axioms Kasumi.Grid.Large.Potential.charge
