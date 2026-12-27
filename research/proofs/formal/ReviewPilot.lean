import ReviewRational
import BoxPowerSearch

/-! A power-sum search for the least acceptable positive order of the
tightened family. Only a candidate and its immediate successor are needed. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV PressureBox

def coeffSize (q : QInput) (n : ℕ) :=
  let c₀ := seriesAt 0 n
  meshSize q * |c₀.last-c₀.next|

def fee (q : QInput) (n : ℕ) := qUncertainty q (smallerHeat q n)
def ceilingCost (q : QInput) (n : ℕ) := coeffSize q n * powerBudget q n
def pilotCost (q : QInput) (k : ℕ) := (33*ceilingCost q (k+1))/34
def probeIndex (q : QInput) (y : ℚ) :=
  search (pilotCost q) y (qDepth q (2*y)) + 1
def firstIndex (q : QInput) (y : ℚ) :=
  let n := probeIndex q y
  if fee q n ≤ y then n else n+1

theorem coeff_cast (q : QInput) (n : ℕ) :
    (coeffSize q n:ℝ) = (meshSize q:ℝ) * |stepDiff n| := by
  obtain ⟨_,u,v,_,_⟩ := series_cast 0 n
  simp [coeffSize,stepDiff,u,v]

theorem mesh_nonneg (q : QInput) : (0:ℝ) ≤ meshSize q :=
  ((mesh_iff (q.steps.map (qClock q)) (meshSize q)).mp le_rfl).1

theorem coeff_mono (q : QInput) {n : ℕ} (hn : 1 ≤ n) :
    coeffSize q (n+1) ≤ coeffSize q n := by
  suffices (coeffSize q (n+1):ℝ) ≤ coeffSize q n by exact_mod_cast this
  rw [coeff_cast,coeff_cast]
  obtain ⟨r,hr,hu,he⟩ := signed_ratio hn
  rw [he,abs_mul,abs_neg,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hu) (mesh_nonneg q)

theorem gap_estimate {X : List ℝ} {z : ℝ} (n : ℕ) (w : Small X) (hc : X.sum < 1/68)
    (hz : 0≤z) (hu : z≤1) :
    33*(z * |stepDiff n| * P X (n+1)) ≤ 34*cappedGap n z X ∧
    cappedGap n z X ≤ z * |stepDiff n| * P X (n+1) := by
  obtain ⟨a,b⟩ := capped_width n w hz hu
  have exp : 33 ≤ 34*decay X.sum := by
    rw [decay]
    linarith only [hc,Real.add_one_le_exp (-(2*X.sum))]
  have hd : 0 ≤ z * |stepDiff n| := by positivity
  have hp := Pnonneg w (n+1)
  have hg := (mul_nonneg (mul_nonneg hd (show 0 ≤ decay X.sum from
    (Real.exp_pos _).le)) hp).trans a
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_right exp (mul_nonneg hd hp)]
  linarith only [b,mul_nonneg (List.sum_nonneg w.nonneg) hg]

variable (q : QInput) (hv : validInput q = true)
include hv
theorem fee_cast (n : ℕ) :
    let a := asRange q hv
    let X := increments a (qSteps q)
    (fee q n:ℝ)=q.count*available a/2*cappedGap n (meshSize q) X := by
  obtain ⟨l,u,_,_⟩ := smaller_eq q hv n
  dsimp only [fee,qUncertainty]
  push_cast
  rw [l,u,cappedGap]
  ring

theorem pilot_limits (n : ℕ) :
    33*ceilingCost q n ≤ 34*fee q n ∧ fee q n ≤ ceilingCost q n := by
  have hC : 0 ≤ q.count*available (asRange q hv)/2 := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (available_pos _).le) (by norm_num)
  have w := qSchedule q hv
  have hu : (meshSize q:ℝ)≤1 := by linarith only [(mesh_bound q hv).2]
  have h := gap_estimate n (small_increments w) (pressure_clock w) (mesh_nonneg q) hu
  suffices (33:ℝ)*ceilingCost q n ≤ 34*fee q n ∧ (fee q n:ℝ) ≤ ceilingCost q n by
    exact_mod_cast this
  rw [ceilingCost,Rat.cast_mul,coeff_cast,envelope_cast q hv,fee_cast q hv]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 hC,mul_le_mul_of_nonneg_left h.2 hC]

theorem power_decay (n : ℕ) : 68*powerBudget q (n+1) ≤ powerBudget q n := by
  have w := qSchedule q hv
  have hs := small_increments w
  have hm := (Pnext hs (n+1)).trans
    (mul_le_mul_of_nonneg_right (pressure_clock w).le (Pnonneg hs _))
  have hc : 0 ≤ q.count*available (asRange q hv)/2 := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (available_pos _).le) (by norm_num)
  suffices (68:ℝ)*powerBudget q (n+1) ≤ powerBudget q n by exact_mod_cast this
  rw [envelope_cast q hv,envelope_cast q hv]
  linarith only [mul_le_mul_of_nonneg_left hm hc]

theorem upper_decay {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ceilingCost q n ∧ ceilingCost q n ≤ powerBudget q n ∧
    68*ceilingCost q (n+1) ≤ ceilingCost q n := by
  have h : (0:ℝ) ≤ coeffSize q n ∧ (coeffSize q n:ℝ) ≤ 1 := by
    rw [coeff_cast]
    exact ⟨mul_nonneg (mesh_nonneg q) (abs_nonneg _),
      (mul_le_mul (mesh_bound q hv).2 (diff_bound hn) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)⟩
  have h' : 0 ≤ coeffSize q n ∧ coeffSize q n ≤ 1 := by exact_mod_cast h
  have h₁ := (envelope_bounds q hv n).1
  have h₂ := (envelope_bounds q hv (n+1)).1
  unfold ceilingCost
  refine ⟨mul_nonneg h'.1 h₁,mul_le_of_le_one_left h₁ h'.2,?_⟩
  rw [mul_left_comm]
  exact mul_le_mul (coeff_mono q hn) (power_decay q hv n)
    (mul_nonneg (by norm_num) h₂) h'.1

theorem pilot_antitone : Antitone (pilotCost q) := by
  apply antitone_nat_of_succ_le
  intro k
  have ha := upper_decay q hv (show 1 ≤ k+1 by omega)
  unfold pilotCost
  linarith only [ha.1,ha.2.2]

theorem pilot_result {y : ℚ} (hy : 0<y) :
    let n := probeIndex q y
    1 ≤ n ∧ (∀ j, 1 ≤ j → j<n → y<fee q j) ∧ 66*fee q (n+1) ≤ y := by
  let k := qDepth q (2*y)
  have hcap : pilotCost q k ≤ y := by
    have h₁ := pilot_limits q hv (k+1)
    have h₂ := upper_decay q hv (show 1 ≤ k+1 by omega)
    have h₃ := envelope_bounds q hv k
    have h₄ : costAt q k ≤ y := cost_enough q hv hy
    unfold pilotCost
    linarith only [h₁.1,h₂.1,h₂.2.1,h₃.1,h₃.2.1,h₃.2.2.2,h₄]
  obtain ⟨_,ha,hb⟩ := search_ok (pilotCost q) y (pilot_antitone q hv) k hcap
  let n := probeIndex q y
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨hn,?_,?_⟩
  · intro j hj hjn
    cases j with
    | zero => omega
    | succ j =>
      have he := hb j (Nat.lt_of_succ_lt_succ hjn)
      unfold pilotCost at he
      linarith only [he,(pilot_limits q hv (j+1)).1]
  change 33*ceilingCost q n/34 ≤ y at ha
  change 66*fee q (n+1) ≤ y
  linarith only [ha,(upper_decay q hv hn).2.2,(pilot_limits q hv (n+1)).2]

theorem firstIndex_ok {y : ℚ} (hy : 0<y) :
    let n := firstIndex q y
    1≤n ∧ fee q n ≤ y ∧ ∀ j, 1 ≤ j → j<n → y<fee q j := by
  let n := probeIndex q y
  obtain ⟨hn,hb,ha⟩ := pilot_result q hv hy
  unfold firstIndex
  dsimp only
  split
  · next h => exact ⟨hn,h,hb⟩
  next h =>
    refine ⟨by omega,by linarith only [ha,hy],?_⟩
    intro j hj hlt
    rcases (Nat.le_of_lt_succ hlt).eq_or_lt with h₁|h₁
    · subst j
      exact lt_of_not_ge h
    exact hb j hj h₁

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.coeff_cast
#print axioms Kasumi.InstrumentReview.mesh_nonneg
#print axioms Kasumi.InstrumentReview.coeff_mono
#print axioms Kasumi.InstrumentReview.gap_estimate
#print axioms Kasumi.InstrumentReview.fee_cast
#print axioms Kasumi.InstrumentReview.pilot_limits
#print axioms Kasumi.InstrumentReview.power_decay
#print axioms Kasumi.InstrumentReview.upper_decay
#print axioms Kasumi.InstrumentReview.pilot_antitone
#print axioms Kasumi.InstrumentReview.pilot_result
#print axioms Kasumi.InstrumentReview.firstIndex_ok
