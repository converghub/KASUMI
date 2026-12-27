import BuriedFVAccuracy

/-! Exponent-free multiplicative parameters for both relaxation clocks. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def clocks (a : Range) (r : ℝ) (H : List ℝ) := (increments a H).map (r*·)
def approx (n : ℕ) (a : Range) (r : ℝ) (H : List ℝ) := mult n 0 (clocks a r H)
def radius (n : ℕ) (a : Range) (r : ℝ) (H : List ℝ) := P (clocks a r H) (n+1)

variable {r : ℝ}
theorem clock_sum (a : Range) (r : ℝ) (H : List ℝ) :
    (clocks a r H).sum = r*scale a H.sum := by
  unfold clocks
  rw [List.sum_map_mul_left]
  simp [increment_sum]

theorem append_approx (n : ℕ) (a : Range) (r : ℝ) (H J : List ℝ) :
    approx n a r (H++J) = approx n a r H * approx n a r J := by
  simp only [approx,clocks,increments,List.map_append,mult_append]

structure ValidFactor (a : Range) (r : ℝ) (H : List ℝ) (factor eps : ℝ) : Prop where
  pos : 0 < factor
  bound : factor ≤ 1
  linear : 1-2*r*scale a H.sum ≤ factor
  lower : factor ≤ exp (-(2*r*scale a H.sum))
  error : exp (-(2*r*scale a H.sum)) - factor ≤ eps

variable (w : Schedule a H) (hr : r ∈ Icc (0:ℝ) 1)
include w hr
theorem clock_small : Small (clocks a r H) := by
  have he := small_increments w
  refine ⟨List.forall_mem_map.mpr (fun x hx => mul_nonneg hr.1 (he.nonneg _ hx)),?_⟩
  rw [clock_sum]
  exact (mul_le_of_le_one_left (scale_nonneg a (allowed_time w).1) hr.2).trans
    (window_clock (allowed_time w)).le

theorem approx_valid (n : ℕ) :
    ValidFactor a r H (approx n a r H) (radius n a r H) := by
  have hs := clock_small w hr
  have hc := product_cage n hs
  have he : exp (-(2*r*scale a H.sum)) = decay (clocks a r H).sum := by
    rw [decay,clock_sum,mul_assoc]
  rw [approx,radius]
  refine ⟨(transfer_pos hs).trans_le hc.floor,(hc.left.trans hc.right).trans hc.top,
    ?_,by rw [he]; exact hc.left,?_⟩
  · rw [mul_assoc,←clock_sum]
    exact (linear_lower hs).trans hc.floor
  rw [he]
  exact (sub_le_sub_right hc.right _).trans (product_width n hs)

theorem radius_bound (n : ℕ) : radius n a r H ≤ (r/14)^(n+1) := by
  have hs := clock_small w hr
  refine (Pbound hs n).trans (pow_le_pow_left₀ (List.sum_nonneg hs.nonneg) ?_ _)
  rw [clock_sum]
  linarith only [mul_le_mul_of_nonneg_left (window_clock (allowed_time w)).le hr.1]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.clock_sum
#print axioms Kasumi.BuriedFV.append_approx
#print axioms Kasumi.BuriedFV.clock_small
#print axioms Kasumi.BuriedFV.approx_valid
#print axioms Kasumi.BuriedFV.radius_bound
