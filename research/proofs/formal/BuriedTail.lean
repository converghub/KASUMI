import BuriedLastCoefficient

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {N : ℕ} {S T : Train a}

open Extremal

theorem inv_bounds (xs : List ℝ) (h : ∀ p ∈ xs, 1 < p) :
    0 ≤ testSum xs invPressure ∧ testSum xs invPressure ≤ xs.length := by
  induction xs with
  | nil => simp [testSum]
  | cons p xs ih =>
    have h1 := h p List.mem_cons_self
    have hv : 1 < p+3 := by linarith
    have he := ih fun z hz => h z (List.mem_cons_of_mem p hz)
    rw [show testSum (p::xs) invPressure = 1/(p+3)+testSum xs invPressure from rfl,
      List.length_cons,Nat.cast_succ]
    have h2 := (div_lt_one (zero_lt_one.trans hv)).mpr hv
    exact ⟨add_nonneg (by positivity) he.1,by linarith only [h2,he.2]⟩

theorem product_bounds (xs : List ℝ) (h : ∀ p ∈ xs, 1 < p) :
    1 ≤ coeffs xs xs.length ∧ ∀ p ∈ xs, p+3 ≤ coeffs xs xs.length := by
  induction xs with
  | nil => simp [coeffs]
  | cons p xs ih =>
    have h1 := h p List.mem_cons_self
    have hv : 1 < p+3 := by linarith
    obtain ⟨ha,hb⟩ := ih fun z hz => h z (List.mem_cons_of_mem p hz)
    rw [top]
    refine ⟨one_le_mul_of_one_le_of_one_le hv.le ha,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact le_mul_of_one_le_right (by linarith) ha
    exact (hb z hz).trans (le_mul_of_one_le_left (by linarith) hv.le)

theorem each_pressure (S : Train a) (p : ℝ) (hp : p ∈ S.points) :
    p+3 ≤ product S :=
  (product_bounds S.points (fun z hz => strong (S.valid z hz))).2 p hp

theorem product_pos (S : Train a) : 0 < product S :=
  top_pos S.points (fun z hz => strong (S.valid z hz))

theorem inverse_times (S : Train a) :
    inverse S*product S = penultimate (coeffs S.points) S.points.length := by
  rw [inverse,←ratio_inverse S.points (fun z hz => strong (S.valid z hz)),ratio]
  exact div_mul_cancel₀ _ (product_pos S).ne'

theorem same_penultimate (hN : 0 < N) (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) :
    inverse S*product S = inverse T*product T := by
  rw [inverse_times,inverse_times,hs,ht]
  cases N with
  | zero => omega
  | succ n => exact lower_coeffs hm n le_rfl

end Kasumi.Buried
#print axioms Kasumi.Buried.inv_bounds
#print axioms Kasumi.Buried.product_bounds
#print axioms Kasumi.Buried.each_pressure
#print axioms Kasumi.Buried.product_pos
#print axioms Kasumi.Buried.inverse_times
#print axioms Kasumi.Buried.same_penultimate
