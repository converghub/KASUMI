import BuriedWeakBitOptimal

/-! The observation on the shock itself can be arbitrary. Correct branching away from ties suffices for every estimate. -/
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

variable (k : Index T) (r : ℝ) (i : I) (z : ℝ)

def OffSheet (t : ℝ) (sensor : ℝ → ℝ) :=
  ∀ m, Admits a m → m ≠ T.points.get k →
    |sensor (ask a P.D ξ r t k.val m) -
      pointPressure P T ξ t z i (ask a P.D ξ r t k.val m)| < margin a i

theorem oracle_safe (hr : r^2=1) (ht : t ∈ times a)
    {sensor : ℝ → ℝ} (hs : OffSheet P T ξ k r i z t sensor) {m : ℝ} (hm : Admits a m)
    (hn : m ≠ T.points.get k) :
    bitOracle a P.D ξ r t k.val P.L i sensor m = decide (T.points.get k ≤ m) := by
  let X₀ := ask a P.D ξ r t k.val m
  let ext : ℝ → ℝ := fun X => if X=X₀ then sensor X else pointPressure P T ξ t z i X
  have he : AccurateSensor P T ξ k r i z t ext := by
    intro q hq
    by_cases h : ask a P.D ξ r t k.val q = X₀
    · rw [h]
      simp only [ext,if_pos rfl]
      exact hs m hm hn
    simp only [ext,if_neg h,sub_self,abs_zero]
    exact margin_pos i a
  simpa only [bitOracle,ext,X₀,if_pos rfl] using robust_bit P T ξ k r i z hr ht he hm

theorem off_sheet_solve (n : ℕ) (hr : r^2=1) (ht : t ∈ times a)
    {sensor : ℝ → ℝ} (hs : OffSheet P T ξ k r i z t sensor) :
    let compare := bitOracle a P.D ξ r t k.val P.L i sensor
    let b := acquire compare n a.lo a.hi
    let q := centerOf n a.lo a.hi b
    let est := readBits a P.L i n b
    Admits a q ∧ |q-T.points.get k| ≤ resolution n a.lo a.hi ∧
    jointError P.L i est.1 est.2 (T.points.get k) ≤ binaryRadius a i n :=
  safe_guarantee a P.L i n _ (ok T k) (fun _ h => oracle_safe P T ξ k r i z hr ht hs h)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.oracle_safe
#print axioms Kasumi.BuriedWeak.off_sheet_solve
