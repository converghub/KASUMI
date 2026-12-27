import BuriedWeakBisection

/-! The deterministic pressure threshold sensor returns a finite transcript. It attains a worst-case bound on the sum of absolute errors in irreversible heating and reversible jump work. -/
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

variable (a : Range) (L : I → ℝ) (i : I) (n : ℕ)

def binaryRadius := j i/2 * resolution n a.lo a.hi
def readBits (b : Bits n) : ℝ × ℝ :=
  let q := centerOf n a.lo a.hi b
  (irreversible i q,reversible L i q)

def bitRisk := {R : ℝ | ∃ decode : Bits n → ℝ × ℝ, ∀ p, Admits a p →
  ∃ b, jointError L i (decode b).1 (decode b).2 p ≤ R}

theorem output_distance (p q : ℝ) :
    |output L i p-output L i q| = j i/2*|p-q| := by
  rw [show output L i p-output L i q = j i/2*(p-q) by unfold output; ring,
    abs_mul,abs_of_pos (half_pos (SlipShock.j_pos i))]

theorem safe_guarantee (compare : ℝ → Bool) (h : Admits a p)
    (hc : ∀ q, Admits a q → q ≠ p → compare q=decide (p ≤ q)) :
    let b := acquire compare n a.lo a.hi
    let q := centerOf n a.lo a.hi b
    let est := readBits a L i n b
    Admits a q ∧ |q-p| ≤ resolution n a.lo a.hi ∧
    jointError L i est.1 est.2 p ≤ binaryRadius a i n := by
  have he := safe_search compare n h hc
  refine ⟨he.1,he.2,?_⟩
  simp only [readBits,jointError,exact_distance h he.1,output_distance]
  exact mul_le_mul_of_nonneg_left he.2 (half_pos (SlipShock.j_pos i)).le

theorem code_guarantee (compare : ℝ → Bool) (h : Admits a p)
    (hc : ∀ q, Admits a q → compare q=decide (p ≤ q)) :
    let b := acquire compare n a.lo a.hi
    let q := centerOf n a.lo a.hi b
    let est := readBits a L i n b
    Admits a q ∧ |q-p| ≤ resolution n a.lo a.hi ∧
    jointError L i est.1 est.2 p ≤ binaryRadius a i n :=
  safe_guarantee a L i n compare h (fun q hq _ => hc q hq)

theorem code_attains : binaryRadius a i n ∈ bitRisk a L i n := by
  refine ⟨readBits a L i n,?_⟩
  intro p hp
  exact ⟨_,(code_guarantee a L i n (fun q => decide (p ≤ q)) hp (fun _ _ => rfl)).2.2⟩

variable {a}
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T) (r z : ℝ)

theorem sensor_solve (hr : r^2=1) (ht : t ∈ times a)
    {sensor : ℝ → ℝ} (hs : AccurateSensor P T ξ k r i z t sensor) :
    let compare := bitOracle a P.D ξ r t k.val P.L i sensor
    let b := acquire compare n a.lo a.hi
    let q := centerOf n a.lo a.hi b
    let est := readBits a P.L i n b
    Admits a q ∧ |q-T.points.get k| ≤ resolution n a.lo a.hi ∧
    jointError P.L i est.1 est.2 (T.points.get k) ≤ binaryRadius a i n :=
  code_guarantee a P.L i n _ (ok T k) (fun _ h => robust_bit P T ξ k r i z hr ht hs h)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.output_distance
#print axioms Kasumi.BuriedWeak.safe_guarantee
#print axioms Kasumi.BuriedWeak.code_guarantee
#print axioms Kasumi.BuriedWeak.code_attains
#print axioms Kasumi.BuriedWeak.sensor_solve
