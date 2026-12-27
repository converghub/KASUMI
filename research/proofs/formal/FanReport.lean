import FanArithmetic

/-! Executable rational report. An outer empty result denotes invalid syntax or model bounds. An inner empty result denotes physically incompatible data. A certificate reports every component, both approximation radii and exact closure. -/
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
open BuriedFV (Components Within QTerms asTerms qSteps)
open PressureScan (Data On T readQ course Accepted realRow)
variable {a : Range} (o : Data) (steps : List ℚ) (η : ℚ)
variable (α Λ : ℚ) (m : Option ℕ)

open PressureScan (certify rad)
open Cut (mid)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (hΛ : (Λ:ℝ)=∑ i,L i)
variable (h : Accepted o steps (η/2) a)

def qGain := 4*o.t*(readQ o 1+3*o.n)+(4*o.n*o.t)*Λ
def qComputed :=
  o.n*qMultiplier o α*(qProduct m 0 steps-1)+4*o.n*o.t*Λ
def qAssemble (Q F : ℚ) : QTerms :=
  let M := o.n*qMultiplier o α
  let B := qProduct none 0 steps
  ⟨qGain o Λ-Q-F,Q,F,M*(qThin o.t-1)-4*o.t*(readQ o 1+3*o.n),M*(B-qThin o.t),
    M*(qProduct m 0 steps-B)⟩

structure Certificate where
  estimates : QTerms
  computed : ℚ
  shockRadius : ℚ
  frictionRadius : ℚ
  simultaneous : ℚ
  bisections : ℕ
  logarithmDegree : ℕ
  deriving Repr

def report : Certificate :=
  let E := certify o (η/2)
  let δ := qRemainder o η
  ⟨qAssemble o steps α Λ m (mid E) (qDrag o η),qComputed o steps α Λ m,rad E,δ,
    rad E+δ,PressureScan.roundsQ o (η/2),qOrder o η⟩

def diagnose : Option (Option Certificate) :=
  if Λ < 0 then none else
    (PressureScan.assess o steps (η/2)).map fun w =>
      if w.1.yes then some (report o steps η α Λ m) else none

theorem report_closed :
    let r := report o steps η α Λ m
    let e := r.estimates
    e.compression+e.shock+e.friction+e.space+e.time+e.iterate=r.computed := by
  simp only [report,qAssemble,qGain,qComputed]
  ring

include h
theorem accepted_grid : Schedule a 0 (grid steps) :=
  ⟨le_rfl,h.integrator.schedule.nonneg,by
    rw [zero_add]
    exact h.integrator.schedule.finish⟩

theorem accepted_sum : (grid steps).sum=(o.t:ℝ) := h.matchTime

theorem accepted_time : (o.t:ℝ) ∈ Icc 0 (window a) := by
  rw [←accepted_sum o steps η h]
  exact end_time (accepted_grid o steps η h)

include hΛ
theorem qAssemble_cast (Q F : ℚ) :
    asTerms (qAssemble o steps α Λ m Q F) =
      assemble a α L (constantPolicy m) (grid steps) o.n
        (Buried.decode a o.s (realRow o.raw) 1) Q F := by
  simp only [asTerms,qAssemble,assemble,qGain,predictedGain]
  push_cast
  simp only [qProduct_cast,qThin_cast,qMultiplier_cast o α h.model,
    PressureScan.read_exact o h.model,accepted_sum o steps η h,hΛ,Rat.cast_zero]
  rfl

theorem qComputed_cast (D B z : ℝ) (S : Train a) (hn : S.points.length=o.n) :
    ((report o steps η α Λ m).computed : ℝ)=
      computed D B z α L hL S (constantPolicy m) (grid steps) := by
  rw [computed_formula _ _ _ _ _ _ _ _ (accepted_grid o steps η h),scaled,hn]
  simp only [report,qComputed]
  push_cast
  simp only [qProduct_cast,qMultiplier_cast o α h.model,accepted_sum o steps η h,hΛ,Rat.cast_zero]

end Kasumi.Fan
#print axioms Kasumi.Fan.report_closed
#print axioms Kasumi.Fan.accepted_grid
#print axioms Kasumi.Fan.accepted_sum
#print axioms Kasumi.Fan.accepted_time
#print axioms Kasumi.Fan.qAssemble_cast
#print axioms Kasumi.Fan.qComputed_cast
