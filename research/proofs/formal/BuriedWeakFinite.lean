import BuriedWeakSafe

/-! A finite number of scalar comparisons per tile bounds the error against the extensive weak energy ledger. The decoder knows the range and tile count but does not take the strengths as input. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (B : Rect) (i : I) (n : ℕ) (u E : ℝ)

def batch (a : Range) (D ξ r t : ℝ) (L : I → ℝ) (i : I) (n m : ℕ)
    (sensor : ℝ → ℝ) : Fin m → Bits n := fun k =>
  acquire (bitOracle a D ξ r t k.val L i sensor) n a.lo a.hi

abbrev Prediction := ℝ × ℝ × ℝ

def report (P : Setup) (a : Range) (B : Rect) (i : I) (n : ℕ) (u E : ℝ) {m : ℕ}
    (b : Fin m → Bits n) : Prediction :=
  let H := asHeat i u (fun k => (readBits a P.L i n (b k)).1)
  let W := asWork P i u (fun k => (readBits a P.L i n (b k)).2)
  (area B*H, area B*W, estimateGap B m u E H W)

def loss (u E : ℝ) (v : Prediction) :=
  accountingError P a B ξ u E v.1 v.2.1 v.2.2 T

def batchRadius (a : Range) (B : Rect) (n m : ℕ) (u : ℝ) :=
  4*area B*u*m*(a.hi-a.lo)/(2:ℝ)^n

theorem closed_radius (a : Range) (m : ℕ) :
    2*area B*(multiplier i u*(m*binaryRadius a i n)) = batchRadius a B n m u := by
  have hj := SlipShock.j_pos i
  unfold multiplier binaryRadius resolution batchRadius
  field_simp
  ring

theorem reported_budget {m : ℕ} (b : Fin m → Bits n) (M U : ℝ) :
    let v := report P a B i n u E b
    U - v.2.1 = v.1 + area B*asDrag m u + v.2.2 + (M-E) + (U-M) := by
  simp only [report,estimateGap]
  ring

variable {u}

theorem transcript_bound (hu : u ∈ times a) (hc : Continuous P.b)
    (b : Index T → Bits n)
    (hs : ∀ k, jointError P.L i (readBits a P.L i n (b k)).1 (readBits a P.L i n (b k)).2
      (T.points.get k) ≤ binaryRadius a i n) :
    loss P T ξ B u E (report P a B i n u E b) ≤ batchRadius a B n T.points.length u := by
  have he : modelError P i (fun k => (readBits a P.L i n (b k)).1)
      (fun k => (readBits a P.L i n (b k)).2) T.points.get ≤
      T.points.length*binaryRadius a i n := by
    unfold modelError
    calc
      _ ≤ ∑ _k : Index T, binaryRadius a i n := Finset.sum_le_sum fun k _ => hs k
      _ = _ := by simp [Index]
  rw [loss,ledger_error P a ξ B E hu hc (List.ofFn_get T.points).symm,←closed_radius B i]
  refine (entry_bound B u E _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((scale_bound P i u hu.1 _ _ _).trans
    (mul_le_mul_of_nonneg_left he (multiplier_nonneg i u hu.1)))
    (mul_nonneg (by norm_num) (area_nonnegative B))

theorem finite_observation (hu : u ∈ times a) (hc : Continuous P.b)
    {r z : ℝ} (hr : r^2=1) (ht : t ∈ times a) {sensor : ℝ → ℝ}
    (hs : ∀ k, OffSheet P T ξ k r i z t sensor) :
    let b := batch a P.D ξ r t P.L i n T.points.length sensor
    loss P T ξ B u E (report P a B i n u E b) ≤ batchRadius a B n T.points.length u :=
  transcript_bound P T ξ B i n E hu hc _ fun k =>
    (off_sheet_solve P T ξ k r i z n hr ht (hs k)).2.2

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.closed_radius
#print axioms Kasumi.BuriedWeak.reported_budget
#print axioms Kasumi.BuriedWeak.transcript_bound
#print axioms Kasumi.BuriedWeak.finite_observation
