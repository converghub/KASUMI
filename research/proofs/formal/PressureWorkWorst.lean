import PressureWorkSearch

/-! The maximum over a continuum is enclosed even when every pressure trial is inexact. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {F : ℝ → ℝ} {o : ℝ → Cut} {s : Search}
  (he : Envelope F o) (ok : Guarded F o s)

def found (o : ℝ → Cut) (n : ℕ) := track o (sequence o n)
def peakLower (o : ℝ → Cut) (n : ℕ) := floorAt o (found o n)
def peakUpper (o : ℝ → Cut) (n : ℕ) :=
  let a := sequence o n
  let b := center a
  max (floorAt o a.candidate+a.slack) ((o b).height+|(o b).rate|/2^(n+1))

include he ok in
theorem retained {y : ℝ} (hy : y ∈ Domain) (hi : y ∈ Set.Icc s.left s.right) :
    F y ≤ (o (center s)).height+|(o (center s)).rate| *((s.right-s.left)/2) := by
  have hh := he.upper _ (center_inside ok) y hy
  have hs : |y-center s| ≤ (s.right-s.left)/2 := by
    rw [center]
    exact abs_le.mpr ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  refine hh.trans (add_le_add_left ?_ _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

include he
theorem peak_band (n : ℕ) :
    found o n ∈ Domain ∧ peakLower o n ≤ F (found o n) ∧
      ∀ y ∈ Domain, F y ≤ peakUpper o n := by
  have h := search_valid he n
  have hw := (track_choice h).1
  refine ⟨hw,he.lower _ hw,?_⟩
  intro y hy
  by_cases hi : y ∈ Set.Icc (sequence o n).left (sequence o n).right
  · have hh := retained he h hy hi
    rw [search_width] at hh
    exact hh.trans (le_max_of_le_right (le_of_eq (by rw [pow_succ]; ring)))
  exact (h.safe y hy hi).trans (le_max_left ..)

theorem precision (n : ℕ) :
    let a := sequence o n
    let b := center a
    peakUpper o n-peakLower o n ≤ max a.slack ((o b).defect+|(o b).rate|/2^(n+1)) := by
  have h := (track_choice (search_valid he n)).2
  simp only [peakUpper,peakLower,found,h]
  rw [sub_le_iff_le_add]
  apply max_le
  · rw [add_comm]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  refine le_trans ?_ (add_le_add (le_max_right ..) (le_max_right ..))
  unfold floorAt
  exact le_of_eq (by ring)

omit he in
theorem accumulated {e : ℝ} (hn : 0 ≤ e) (hc : ∀ x ∈ Domain, (o x).defect ≤ e)
    (he : Envelope F o) (n : ℕ) : (sequence o n).slack ≤ e := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    rw [sequence,(search_fields ..).2.1]
    exact max_le ih (hc _ (center_inside (search_valid he n)))

theorem resolution {e m : ℝ} (hn : 0 ≤ e)
    (hc : ∀ x ∈ Domain, (o x).defect ≤ e) (hm : ∀ x ∈ Domain, |(o x).rate| ≤ m) (n : ℕ) :
    peakUpper o n-peakLower o n ≤ e+m/2^(n+1) := by
  have hh := center_inside (search_valid he n)
  have hr := hm _ hh
  apply (precision he n).trans
  refine max_le ((accumulated hn hc he n).trans ?_) (add_le_add (hc _ hh)
    (div_le_div_of_nonneg_right hr (by positivity)))
  exact le_add_of_nonneg_right (div_nonneg ((abs_nonneg _).trans hr) (by positivity))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.retained
#print axioms Kasumi.PressureWork.peak_band
#print axioms Kasumi.PressureWork.precision
#print axioms Kasumi.PressureWork.accumulated
#print axioms Kasumi.PressureWork.resolution
