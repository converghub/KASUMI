import SimplexFlare

/-! On the manufactured cell the test y² times normal transport is a
degree-six polynomial on the cap. The sixth moment is the only source of
the discrepancy between the three-node and four-node rules. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {n : ℕ} {α β : Type} [Fintype α] [Fintype β]

def outletChange (a : ℝ) := increment (fun _ => 0) (rate spaceFaces (pulled a))
def corrected (a : ℝ) (c : Coeff Space) := updated (pulled a) (outletChange a) c
def exposure (a r t : ℝ) := (t^2 * (1+a*t) * (1-a+2*a*t) + 2*r) * t^2

theorem outlet_side (a : ℝ) (i : Space) : outletChange a (some i) = 0 := by
  simp [outletChange,increment,pulled_rate]

theorem tested_side (a : ℝ) (c : Coeff Space) (R : Rule Space n) (i : Space) :
    rate R (carry (corrected a c) testY) (some i) = 0 := by
  rw [rate]
  have hz (x : Pt Space) (_ : Inside x) (h : OnFace (some i) x) :
      normal (carry (corrected a c) testY) (some i) x = 0 := by
    rw [normal_carry,corrected,normal_updated _ _ _ h,outlet_side,pulled_side a i h]
    ring
  rw [R.localize _ _ hz,zero_div]

theorem tested_cap (a : ℝ) (c : Coeff Space) {x : Pt Space} (hx : OnFace none x) :
    normal (carry (corrected a c) testY) none x = exposure a (outletChange a none) (x 1) := by
  have hf : fact (Fintype.card Space - 1) = 2 := by norm_num [fact,Space,Nat.factorial]
  rw [normal_carry,corrected,normal_updated _ _ _ hx,hf,pulled_cap a hx,testY,exposure]

theorem sum_one (S : Segment β 1 n) : ∑ j, S.w j = 1 := by
  simpa [beta_one,fact,Nat.factorial] using S.moments 0 (Nat.zero_le n)

theorem tested_total (a : ℝ) (c : Coeff Space) (R : Segment α 2 n) (S : Segment β 1 n) :
    flowTest (areaRule R S) (corrected a c) testY =
      (∑ i, R.w i * exposure a (outletChange a none) (R.t i))/2 := by
  have hf : fact (Fintype.card Space - 1) = 2 := by norm_num [fact,Space,Nat.factorial]
  rw [flowTest,incidence]
  simp only [tested_side,sum_const_zero,add_zero]
  rw [rate,hf,rule_local (areaRule R S)
    (q := fun x => exposure a (outletChange a none) (x 1)) (fun _ _ hx => tested_cap a c hx)]
  congr 1
  change (∑ i, ∑ j, R.w i * S.w j *
    exposure a (outletChange a none) (R.t i)) = _
  simp only [← sum_mul,← mul_sum,sum_one,mul_one]

def exposedMoment (a r h : ℝ) :=
  (1-a)*betaMoment 2 4 0 + (3*a-a^2)*betaMoment 2 5 0 +
  2*a^2*h + 2*r*betaMoment 2 2 0

theorem tested_moment (a r : ℝ) (R : Segment α 2 n) (hn : 5 ≤ n) :
    (∑ i, R.w i * exposure a r (R.t i)) =
      exposedMoment a r (∑ i, R.w i * R.t i ^ 6) := by
  rw [exposedMoment,← R.moments 4 (by omega),← R.moments 5 hn,← R.moments 2 (by omega)]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold exposure; ring

theorem sixth_order_three : ∑ i, collapsed3.w i * collapsed3.t i ^ 6 = 87/2450 := by
  let r := Classical.choice (jacobi_roots (k := 2) (by decide) (by decide))
  have h := root_recurrence r (gaussWeights 2 r) 3
  have ho := orthogonal_jacobi (k := 2) (by decide) (by decide)
  rw [gauss_moments r ho 5 (by decide),gauss_moments r ho 4 (by decide),
    gauss_moments r ho 3 (by decide)] at h
  change sequenceMoment r (gaussWeights 2 r) 6 = _
  norm_num [jacobi,betaMoment,fact,Nat.factorial] at h
  linarith

theorem sixth_order_four : ∑ i, collapsed4.w i * collapsed4.t i ^ 6 = 1/28 := by
  rw [collapsed4.moments 6 (by decide)]
  norm_num [betaMoment,fact,Nat.factorial]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.outlet_side
#print axioms Kasumi.Simplex.tested_side
#print axioms Kasumi.Simplex.tested_cap
#print axioms Kasumi.Simplex.sum_one
#print axioms Kasumi.Simplex.tested_total
#print axioms Kasumi.Simplex.tested_moment
#print axioms Kasumi.Simplex.sixth_order_three
#print axioms Kasumi.Simplex.sixth_order_four
