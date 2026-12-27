import PressureWorkWorst

/-! Endpoint rates control every exact tangent. A zero rate or a one-sided endpoint optimum certifies the peak. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {F : ℝ → ℝ} {o : ℝ → Cut} {s : Search}
  (he : Envelope F o) (ok : Guarded F o s)

def steepest (o : ℝ → Cut) := max |(o 0).rate| |(o 1).rate|

variable (zeroGap : ∀ t ∈ Domain, (o t).defect=0)

include he
theorem active_line {b : ℝ} (hb : b ∈ Domain) (hz : (o b).defect=0) :
    F b=(o b).height := by
  have hl := he.lower b hb
  have hu := he.upper b hb b hb
  rw [floorAt,hz,sub_zero] at hl
  exact le_antisymm (by simpa [line] using hu) hl

theorem stationary {b : ℝ} (hb : b ∈ Domain) (hz : (o b).defect=0)
    (st : ∀ y ∈ Domain, (y-b)*(o b).rate ≤ 0) :
    ∀ y ∈ Domain, F y ≤ F b := by
  intro y hy
  exact (he.upper b hb y hy).trans ((add_le_of_nonpos_right (st y hy)).trans_eq
    (active_line he hb hz).symm)

include zeroGap
theorem rate_order {b t : ℝ} (hb : b ∈ Domain) (ht : t ∈ Domain) (h : b ≤ t) :
    (o t).rate ≤ (o b).rate := by
  rcases h.eq_or_lt with rfl|hp
  · exact le_rfl
  have h₀ := he.upper b hb t ht
  have h₁ := he.upper t ht b hb
  rw [line,←active_line he hb (zeroGap _ hb)] at h₀
  rw [line,←active_line he ht (zeroGap _ ht)] at h₁
  exact le_of_mul_le_mul_left (by linarith only [h₀,h₁]) (sub_pos.mpr hp)

theorem rate_bound (t : ℝ) (ht : t ∈ Domain) : |(o t).rate| ≤ steepest o := by
  have hl := rate_order he zeroGap ⟨le_rfl,zero_le_one⟩ ht ht.1
  have hr := rate_order he zeroGap ht ⟨zero_le_one,le_rfl⟩ ht.2
  exact abs_le.mpr ⟨(neg_le_neg (le_max_right ..)).trans ((neg_abs_le _).trans hr),
    hl.trans ((le_abs_self _).trans (le_max_left ..))⟩

theorem exact_resolution (n : ℕ) :
    peakUpper o n-peakLower o n ≤ steepest o/2^(n+1) := by
  simpa only [zero_add] using
    resolution he le_rfl (fun x hx => (zeroGap x hx).le) (rate_bound he zeroGap) n

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.active_line
#print axioms Kasumi.PressureWork.stationary
#print axioms Kasumi.PressureWork.rate_order
#print axioms Kasumi.PressureWork.rate_bound
#print axioms Kasumi.PressureWork.exact_resolution
