import BuriedFVRatInput
import BuriedFVDirect

/-! A tail-recursive sweep over the schedule computes both discrete endpoints and the semidiscrete bracket. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord


open Method
structure QAccum where
  be : ℚ
  fe : ℚ
  lo : ℚ
  hi : ℚ
  deriving Repr

def qUpdate (n : ℕ) (x : ℚ) (r : QAccum) :=
  let k := kernelAt n x
  QAccum.mk (r.be/(1+x)) (r.fe*(1-x)) (r.lo*k.1) (r.hi*k.2)

def sweep (q : QInput) (n : ℕ) : List ℚ → QAccum → QAccum
  | [], r => r
  | h::H, r => sweep q n H (qUpdate n (qClock q h) r)

def evaluate (q : QInput) (n : ℕ) := sweep q n q.steps ⟨1,1,1,1⟩

variable (q : QInput) (hv : validInput q = true)

theorem sweep_cast (n : ℕ) (H : List ℚ) (r : QAccum) :
    let a := asRange q hv
    let hs := H.map (fun h : ℚ => (h:ℝ))
    let y := sweep q n H r
    (y.be:ℝ) = r.be*gain a implicitStep hs ∧
    (y.fe:ℝ) = r.fe*gain a predictor hs ∧
    (y.lo:ℝ) = r.lo*mult n 0 (increments a hs) ∧
    (y.hi:ℝ) = r.hi*mult n 1 (increments a hs) := by
  induction H generalizing r with
  | nil => simp [sweep,gain,mult,increments]
  | cons h H ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (qUpdate n (qClock q h) r)
    obtain ⟨k1,k2⟩ := kernel_cast (qClock q h) n
    rw [qClock_cast q hv] at k1 k2
    simp only [sweep,List.map_cons,h1,h2,h3,h4,gain_cons,damping]
    simp only [qUpdate,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_one,
      k1,k2,qClock_cast q hv,increments,List.map_cons,mult_cons]
    simp [div_eq_mul_inv,mul_assoc]

theorem evaluate_cast (n : ℕ) :
    let a := asRange q hv
    let H := qSteps q
    let y := evaluate q n
    (y.be:ℝ) = gain a implicitStep H ∧ (y.fe:ℝ) = gain a predictor H ∧
    (y.lo:ℝ) = mult n 0 (increments a H) ∧ (y.hi:ℝ) = mult n 1 (increments a H) := by
  simpa [evaluate,qSteps] using sweep_cast q hv n q.steps ⟨1,1,1,1⟩

theorem qDepth_cast (η : ℚ) : qDepth q η = degree (asRange q hv) q.count η := by
  rw [qDepth,degree,depth,←qAvailable_cast q hv]
  congr 1
  apply Nat.ceil_congr
  intro n
  exact_mod_cast Iff.rfl

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.sweep_cast
#print axioms Kasumi.BuriedFV.evaluate_cast
#print axioms Kasumi.BuriedFV.qDepth_cast
