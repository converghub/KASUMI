import ReviewPilot
import ReviewReceipt
import BoxPowerPilot

/-! A finite, exact selector for the tightened family. Its index starts at 1.
An admissible problem has no finite receipt exactly at zero solver budget and
positive time, as for the original positive-power family. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV PressureBox

def selected (q : QInput) (y : ℚ) : Option ℕ :=
  if 0 < y then some (firstIndex q y)
  else if fee q 1 ≤ y then some 1 else none

def automatic (q : QInput) (P : List (Span ℚ)) (a b ε : ℚ) : Option Receipt :=
  if permitted q P a b && decide (0≤ε) then
    (selected q (budget q a b (PressureBox.run P a b) ε)).map (smallerReceipt q P a b)
  else none

theorem difference_ne {n : ℕ} (hn : 1 ≤ n) : stepDiff n ≠ 0 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [stepDiff,c]
  | succ n h ih =>
    intro he
    have hh := diff_rule n
    have hn' : 0 < (n:ℝ)+1 := by positivity
    have hp : -2*((n:ℝ)+1)*stepDiff n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hn'.ne') ih
    apply hp
    rw [←hh,he,mul_zero]

theorem allowance (x l d ε : ℚ) (he : 0 ≤ ε) :
    max x (l+d) ≤ x+ε ↔ d ≤ x+ε-l := by
  rw [max_le_iff]
  exact ⟨fun h => by linarith only [h.2],
    fun h => ⟨le_add_of_nonneg_right he,by linarith only [h]⟩⟩

theorem sum_nonpos (X : List ℝ) (hx : ∀ x∈X, x ≤ 0) : X.sum ≤ 0 := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.sum_cons]
    exact add_nonpos (hx x List.mem_cons_self)
      (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)))

variable (q : QInput) (hv : validInput q = true)
include hv
theorem positive_fee (ht : 0 < q.steps.sum) {n : ℕ} (hn : 1 ≤ n) : 0 < fee q n := by
  have hh : 0 < (qSteps q).sum := by rw [←qSteps_sum]; exact_mod_cast ht
  have hx : 0 < (increments (asRange q hv) (qSteps q)).sum := by
    rw [increment_sum]
    exact scale_pos _ hh
  have hz : (0:ℝ) < meshSize q := by
    by_contra! h
    have h₁ := (mesh_bound q hv).1
    have h₂ : (increments (asRange q hv) (qSteps q)).sum ≤ 0 :=
      sum_nonpos _ (fun x hmem => (h₁ x hmem).trans h)
    exact not_le.mpr hx h₂
  have hc : 0 < coeffSize q n := by
    suffices (0:ℝ) < coeffSize q n by exact_mod_cast this
    rw [coeff_cast]
    exact mul_pos hz (abs_pos.mpr (difference_ne hn))
  have hp := envelope_bounds q hv n
  have he : costAt q n ≠ 0 := fun h => ht.ne' ((clock_exact q hv n).mp h)
  have hh' : 0 < powerBudget q n := hp.1.lt_of_ne (by
    intro h
    exact he (by linarith only [hp.2.1,hp.2.2.1,h]))
  have hu : 0 < ceilingCost q n := mul_pos hc hh'
  linarith only [hu,(pilot_limits q hv n).1]

theorem zero_fee (ht : q.steps.sum = 0) {n : ℕ} (hn : 1 ≤ n) : fee q n = 0 := by
  obtain ⟨ha,hb⟩ := pilot_limits q hv n
  obtain ⟨hc,hd,_⟩ := upper_decay q hv hn
  linarith only [ha,hb,hc,hd,(clock_exact q hv n).mpr ht,(envelope_bounds q hv n).2.1]

theorem selected_sound {y : ℚ} {k : ℕ} (h : selected q y = some k) :
    1 ≤ k ∧ fee q k ≤ y ∧ ∀ j, 1 ≤ j → j<k → y<fee q j := by
  unfold selected at h
  split at h
  · next hpos =>
    cases h
    exact firstIndex_ok q hv hpos
  split at h
  · next he =>
    cases h
    exact ⟨le_rfl,he,fun _ hj hj' => False.elim (not_lt.mpr hj hj')⟩
  contradiction

theorem selected_none {y : ℚ} (hy : 0≤y) :
    selected q y = none ↔ y=0 ∧ 0<q.steps.sum := by
  have h₀ : 0 ≤ q.steps.sum := List.sum_nonneg (of_decide_eq_true hv).2.2.2.1
  rcases hy.eq_or_lt with e|h
  · subst y
    rcases h₀.eq_or_lt with ht|ht
    · have hh := zero_fee q hv ht.symm (n:=1) le_rfl
      simp [selected,hh,ht.symm]
    have hh := positive_fee q hv ht (n:=1) le_rfl
    simp [selected,not_le.mpr hh,ht]
  simp [selected,h,h.ne']

variable (P : List (Span ℚ)) (a b ε : ℚ) (i : Issuable q P a b) (he : 0 ≤ ε)
omit hv
include he
theorem meets (n : ℕ) :
    let u := smallerReceipt q P a b n
    u.bound ≤ u.exactRisk + ε ↔ fee q n ≤ budget q a b (PressureBox.run P a b) ε := by
  simp only [smallerReceipt,fee,budget]
  exact allowance _ _ _ _ he

include i
theorem same_failure :
    automatic q P a b ε = none ↔ shortReceipt q P a b ε = none := by
  have hgood : permitted q P a b=true := (permit q P a b).mpr i
  have hb : ε ≤ budget q a b (PressureBox.run P a b) ε := by
    have h := (solver_cost q P a b i 1).2.1
    simp only [receipt,issue] at h
    unfold budget
    linarith only [h]
  rw [no_zero_budget q P a b ε i he]
  simp only [automatic,hgood,he,decide_true,Bool.and_self,if_true,Option.map_eq_none_iff]
  rw [selected_none q i.valid (he.trans hb)]
  constructor
  · exact fun h => ⟨le_antisymm (hb.trans_eq h.1) he,h.2,h.1⟩
  exact fun h => ⟨h.2.2,h.2.1⟩

theorem automatic_ok {u : Receipt} (h : automatic q P a b ε = some u) :
    ∃ n : ℕ, 1 ≤ n ∧ smallerReceipt q P a b n = u ∧ u.bound ≤ u.exactRisk+ε ∧
      ∀ j, 1 ≤ j → j<n → (smallerReceipt q P a b j).exactRisk+ε <
        (smallerReceipt q P a b j).bound := by
  have hgood : permitted q P a b=true := (permit q P a b).mpr i
  simp only [automatic,hgood,he,decide_true,Bool.and_self,if_true,Option.map_eq_some_iff] at h
  obtain ⟨n,hn,rfl⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := selected_sound q i.valid hn
  refine ⟨n,h₁,rfl,(meets q P a b ε he n).mpr h₂,?_⟩
  intro j hj hjn
  exact lt_of_not_ge (fun hh => not_le.mpr (h₃ j hj hjn) ((meets q P a b ε he j).mp hh))

theorem automatic_six {u : Receipt} (h : automatic q P a b ε = some u)
    (D α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (B : ℝ → ℝ) (y : ℝ) :
    ∀ X (hx : X∈Domain (boxes P) (a:ℝ) (b:ℝ)),
      Within u.bound (exactTerms D α L hL B y (trainOf i.subs hx) (qSteps q))
        (asTerms u.estimate) := by
  obtain ⟨n,hn,rfl,_,_⟩ := automatic_ok q P a b ε i he h
  exact genuine_six q P a b n i hn D α L hL B y

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.difference_ne
#print axioms Kasumi.InstrumentReview.allowance
#print axioms Kasumi.InstrumentReview.sum_nonpos
#print axioms Kasumi.InstrumentReview.positive_fee
#print axioms Kasumi.InstrumentReview.zero_fee
#print axioms Kasumi.InstrumentReview.selected_sound
#print axioms Kasumi.InstrumentReview.selected_none
#print axioms Kasumi.InstrumentReview.meets
#print axioms Kasumi.InstrumentReview.same_failure
#print axioms Kasumi.InstrumentReview.automatic_ok
#print axioms Kasumi.InstrumentReview.automatic_six
