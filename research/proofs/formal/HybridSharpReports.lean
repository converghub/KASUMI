import HybridSharpRational
import HybridSharpOneGauge
import HybridSharpException

/-! Exact universal constants for the excess of the two six-component certificates over their common pressure floor. One nondegenerate rational gauge suffices for sharpness. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {n : ℕ} {l v : ℚ}

theorem uncovered (r d : ℚ) (hd : 0≤d) : (↑(max r (r+d)):ℝ)-r=d := by
  rw [max_eq_right (le_add_of_nonneg_right hd),Rat.cast_add,add_sub_cancel_left]

theorem gauge_charges (hl : 1<l) (hv : l<v) (hn : 1≤n) :
    let q := gauge l v
    let P := readings l v
    charge (smallerReceipt q P l v n) = ↑(fee q n) ∧
      charge (receipt q P l v n) = ↑(costAt q n) := by
  have ok := gauge_valid hl hv.le
  have hw := gauge_positive (v:=v) hl
  have hf := positive_fee _ ok hw hn
  have hc := old_positive _ ok hw n
  simp only [charge,smallerReceipt,receipt,issue,one_radius hl hv.le]
  exact ⟨uncovered _ _ hf.le,uncovered _ _ hc.le⟩

theorem gauge_miss (hn : 1≤n) {y : ℝ} (hy : y<cap*|stepDiff n|) :
    ∃ l v : ℚ, 1<l ∧ l<v ∧ Issuable (gauge l v) (readings l v) l v ∧
      y*charge (receipt (gauge l v) (readings l v) l v n) <
        charge (smallerReceipt (gauge l v) (readings l v) l v n) := by
  obtain ⟨l,v,hl,hv,he⟩ := near_quotient hn hy
  refine ⟨l,v,hl,hv,gauge_issuable hl hv.le,?_⟩
  obtain ⟨h₁,h₂⟩ := gauge_charges hl hv hn
  rw [h₁,h₂]
  rw [Rat.cast_div] at he
  exact (lt_div_iff₀ (show (0:ℝ)<costAt (gauge l v) n by
    exact_mod_cast old_positive _ (gauge_valid hl hv.le) (gauge_positive hl) n)).mp he

def ExcessBound (n : ℕ) (y : ℝ) :=
  ∀ q P a b, Issuable q P a b → 0<q.steps.sum →
    charge (smallerReceipt q P a b n) ≤ y * charge (receipt q P a b n)

theorem best_excess (hn : 1≤n) (y : ℝ) : ExcessBound n y ↔ cap * |stepDiff n| ≤ y := by
  constructor
  · intro h
    by_contra! hy
    obtain ⟨l,v,hl,hv,ok,he⟩ := gauge_miss hn hy
    exact not_le.mpr he (h (gauge l v) (readings l v) l v ok (gauge_positive hl))
  intro h q P a b ok ht
  have h₀ : 0≤charge (receipt q P a b n) := by
    simp only [charge,receipt,issue,Rat.cast_max]
    exact sub_nonneg.mpr (le_max_left _ _)
  exact (same_order q P a b ok ht hn).trans (mul_le_mul_of_nonneg_right h h₀)

theorem best_excess_all (y : ℝ) :
    (∀ n, 1≤n → ExcessBound n y) ↔ cap * (2/3) ≤ y := by
  rw [←best_all]
  exact forall_congr' (fun n => forall_congr' (fun h =>
    (best_excess (n:=n) h y).trans (physical_best h y).symm))

theorem best_excess_late (y : ℝ) :
    (∀ n, 8≤n → ExcessBound n y) ↔ cap * (16/14175) ≤ y := by
  rw [←best_late]
  exact forall_congr' (fun n => forall_congr' (fun h =>
    (best_excess (n:=n) (by omega) y).trans (physical_best (by omega) y).symm))

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.uncovered
#print axioms Kasumi.HybridSharp.gauge_charges
#print axioms Kasumi.HybridSharp.gauge_miss
#print axioms Kasumi.HybridSharp.best_excess
#print axioms Kasumi.HybridSharp.best_excess_all
#print axioms Kasumi.HybridSharp.best_excess_late
