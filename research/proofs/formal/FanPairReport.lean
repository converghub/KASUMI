import FanPairSeries

/-! A fully rational report with a common minimax radius. Its sign conventions match the conservative finite-volume internal-energy change. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train)
open BuriedFV (QInput Components Within QTerms asTerms closeSum qWindow validInput asRange)
variable {a : Range} (o : PairInput) (v : ℚ × ℚ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (D B z : ℝ) (h : PairReady o a)

def qSpinTotal :=
  o.run.count*qMultiplier (settings o) o.α*(qProduct o.method 0 o.run.steps-1)+
    4*o.run.count*o.run.steps.sum*o.Λ

def qSpinTerms : QTerms :=
  let M := o.run.count*qMultiplier (settings o) o.α
  let N := o.run.count
  let T := o.run.steps.sum
  let B := qProduct none 0 o.run.steps
  let G := 4*T*(qPressure o v+3*N)
  let Q := qShock o v
  let F := qFriction o v
  ⟨G+4*N*T*o.Λ-Q-F,Q,F,M*(qThin T-1)-G,M*(B-qThin T),M*(qProduct o.method 0 o.run.steps-B)⟩

structure SpinReport where
  estimates : QTerms
  computed : ℚ
  radius : ℚ
  tail : ℚ
  degree : ℕ
  usesPrior : Bool
  deriving Repr

def spinReport : SpinReport :=
  ⟨qSpinTerms o v,qSpinTotal o,qRisk o,qTail o v,qDegree o v,decide (qPriorRange o < o.ε)⟩

def diagnoseSpin : Option SpinReport := if pairReady o then some (spinReport o v) else none

theorem spin_closed :
    let r := spinReport o v
    let e := r.estimates
    e.compression+e.shock+e.friction+e.space+e.time+e.iterate=r.computed := by
  simp only [spinReport,qSpinTerms,qSpinTotal]
  ring

variable (hΛ : (o.Λ:ℝ)=∑ i,L i)
include h hΛ
theorem spin_cast :
    asTerms (qSpinTerms o v)=
      assemble a o.α L (constantPolicy o.method) (grid o.run.steps) o.run.count
        (qPressure o v) (qShock o v) (qFriction o v) := by
  simp only [asTerms,qSpinTerms,assemble,predictedGain,Rat.cast_mul,Rat.cast_add,
    Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,qProduct_cast,qThin_cast,
    qMultiplier_cast _ _ h.model,grid_sum,hΛ,Rat.cast_zero]
  rfl

theorem total_cast (U : Train a) (hn : U.points.length=o.run.count) :
    (qSpinTotal o:ℝ)=computed D B z o.α L hL U (constantPolicy o.method) (grid o.run.steps) := by
  rw [computed_formula _ _ _ _ _ _ _ _ h.schedule,scaled,hn]
  simp only [qSpinTotal,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_one,qProduct_cast,qMultiplier_cast _ _ h.model,grid_sum,hΛ,Rat.cast_zero]

def changeDrag (o : PairInput) (a : Range) (v : ℚ × ℚ) :=
  (qFriction o v:ℝ)-predictedDrag a o.run.count (qPressure o v)
    (grid o.run.steps).sum (log (span (grid o.run.steps).sum))

theorem amended_cast :
    asTerms (qSpinTerms o v)=amend
      (estimate a o.α L (constantPolicy o.method) (grid o.run.steps) o.run.count o.sample
        (realPair (qChoose o v))) (changeDrag o a v) := by
  rw [spin_cast o v L h hΛ,estimate,complete,←input_pressure o v h,←input_shock o v h]
  simp only [amend,changeDrag,assemble,Components.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring

end Kasumi.Fan
#print axioms Kasumi.Fan.spin_closed
#print axioms Kasumi.Fan.spin_cast
#print axioms Kasumi.Fan.total_cast
#print axioms Kasumi.Fan.amended_cast
