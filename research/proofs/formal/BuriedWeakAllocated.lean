import BuriedWeakWidth

/-! The achievable radius for any prescribed per-site bit counts. The measured comparison error may be unbounded at the exact shock location. -/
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

variable {m : ℕ} (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (i : I)
    (d : Fin m → ℕ) (u E : ℝ)

def distributed (b : Words d) : Prediction :=
  let H := asHeat i u (fun k => (readBits a P.L i (d k) (b k)).1)
  let W := asWork P i u (fun k => (readBits a P.L i (d k) (b k)).2)
  (area B*H, area B*W, estimateGap B m u E H W)

def allocationRadius := 4*area B*u*sumWidth a d

theorem allocation_formula :
    2*area B*(multiplier i u*(∑ k, binaryRadius a i (d k))) = allocationRadius a B d u := by
  have hj := SlipShock.j_pos i
  rw [allocationRadius,sumWidth,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold multiplier binaryRadius resolution
  field_simp
  ring

variable {u}

theorem distributed_bound (hu : u ∈ times a) (hc : Continuous P.b)
    {T : Train a} {p : Profile m} (hT : T.points=List.ofFn p) (b : Words d)
    (hs : ∀ k, jointError P.L i (readBits a P.L i (d k) (b k)).1
      (readBits a P.L i (d k) (b k)).2 (p k) ≤ binaryRadius a i (d k)) :
    loss P T ξ B u E (distributed P a B i d u E b) ≤ allocationRadius a B d u := by
  have he : modelError P i (fun k => (readBits a P.L i (d k) (b k)).1)
      (fun k => (readBits a P.L i (d k) (b k)).2) p ≤ ∑ k, binaryRadius a i (d k) :=
    Finset.sum_le_sum fun k _ => hs k
  rw [loss,ledger_error P a ξ B E hu hc hT,←allocation_formula a B i]
  refine (entry_bound B u E _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((scale_bound P i u hu.1 _ _ _).trans
    (mul_le_mul_of_nonneg_left he (multiplier_nonneg i u hu.1)))
    (mul_nonneg (by norm_num) (area_nonnegative B))

def allocatedBits (D r t : ℝ) (L : I → ℝ) (sensor : ℝ → ℝ) : Words d := fun k =>
  acquire (bitOracle a D ξ r t k.val L i sensor) (d k) a.lo a.hi

theorem allocated_sensor {T : Train a} (D : Index T → ℕ) (hu : u ∈ times a)
    (hc : Continuous P.b) {r z : ℝ} (hr : r^2=1) (ht : t ∈ times a) {sensor : ℝ → ℝ}
    (hs : ∀ k, OffSheet P T ξ k r i z t sensor) :
    let b := allocatedBits a ξ i D P.D r t P.L sensor
    loss P T ξ B u E (distributed P a B i D u E b) ≤ allocationRadius a B D u :=
  distributed_bound P a ξ B i D E hu hc (List.ofFn_get T.points).symm _ fun k =>
    (off_sheet_solve P T ξ k r i z (D k) hr ht (hs k)).2.2

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.allocation_formula
#print axioms Kasumi.BuriedWeak.distributed_bound
#print axioms Kasumi.BuriedWeak.allocated_sensor
