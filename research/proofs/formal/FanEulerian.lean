import FanLabDomain

/-! Eulerian realization by one laboratory field. The flux against the normal derivative of the test is the physical laboratory flux. The expression includes real transverse flux differences on both pairs of faces. -/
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

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

open Buried (Train)
open BuriedWeak (Index site finish ok conservative)
variable (T : Train a) (ξ : ℝ)

open BuriedWeak (IntegralAt integral_congr_on bridge shifted reflected boundary)

def stateAt (t X z : ℝ) :=
  let s := sampleAt D α T ξ t X
  value D B z s.1 t s.2

def gradAt (t X : ℝ) :=
  let s := sampleAt D α T ξ t X
  s.1.base.ux t s.2 + thin t

def labCurrent (t X : ℝ) (v : Cross) (n : Axis V) :=
  stream n (g L hL i) (stateAt D B α T ξ t X v.2 i) m

def testedAt (t X : ℝ) (v : Cross) :=
  let e : Event := ((t,X),v)
  let J := labCurrent D B α L hL i m T ξ t X v
  J (EulerRay.time V)*partialAt φ τ e + J (ray 0)*partialAt φ ex e +
    J BuriedWeak.yAxis*partialAt φ ey e + J BuriedWeak.zAxis*partialAt φ ez e +
    production (g L hL) (stateAt D B α T ξ t X v.2) (gradAt D α T ξ t X) i m * φ.val e

def stockLab (t : ℝ) :=
  ∫ X in ξ+D*t..finish T ξ+D*t, rectI R (fun v =>
    labCurrent D B α L hL i m T ξ t X v (EulerRay.time V)*φ.val ((t,X),v))

def bulkLab (t X : ℝ) :=
  rectI R (testedAt D B α L hL i m φ T ξ t X) -
    jumpY R (fun v => labCurrent D B α L hL i m T ξ t X v BuriedWeak.yAxis*φ.val ((t,X),v)) -
    jumpZ R (fun v => labCurrent D B α L hL i m T ξ t X v BuriedWeak.zAxis*φ.val ((t,X),v))

def testLab (t₀ t₁ : ℝ) :=
  ∫ t in t₀..t₁, ∫ X in ξ+D*t..finish T ξ+D*t, bulkLab D B α L hL i m φ R T ξ t X

theorem density_lab :
    testedSample D B L hL i m φ R (sampleAt D α T ξ) true =
      bulkLab D B α L hL i m φ R T ξ := by
  funext t X
  simp only [testedSample,kernelLab,if_true,bulkLab,labCurrent,stateAt,flowOn,volumeLab,testedAt,
    gradAt,BuriedWeak.lab_flux]
  congr 2
  apply across_eq
  intro v
  simp only [volumeLab,testedAt,labCurrent,gradAt,stateAt,BuriedWeak.lab_flux]

theorem inventory_lab (t : ℝ) :
    sliceD (fun u => ξ+D*u) (fun u => finish T ξ+D*u)
      (testedSample D B L hL i m φ R (sampleAt D α T ξ)) false t =
    stockLab D B α L hL i m φ R T ξ t := rfl

include ht hj
theorem lab_integrable (t : ℝ) (h : t ∈ Icc t₀ t₁) :
    IntervalIntegrable (bulkLab D B α L hL i m φ R T ξ t) MeasureTheory.volume
      (ξ+D*t) (finish T ξ+D*t) ∧
    IntervalIntegrable (fun t => ∫ X in ξ+D*t..finish T ξ+D*t,
      bulkLab D B α L hL i m φ R T ξ t X) MeasureTheory.volume t₀ t₁ := by
  rw [←density_lab]
  have hh := lab_domain D B α L hL i m φ R ht hj T ξ
  exact ⟨hh.finite true t h,hh.time⟩

theorem lab_identity :
    testLab D B α L hL i m φ R T ξ t₀ t₁ + stockLab D B α L hL i m φ R T ξ t₀ -
      stockLab D B α L hL i m φ R T ξ t₁ =
    volumeTrain D B α L hL i m φ R T ξ t₀ t₁ := by
  rw [testLab,←density_lab]
  exact (lab_domain D B α L hL i m φ R ht hj T ξ).net

end Kasumi.Fan
#print axioms Kasumi.Fan.density_lab
#print axioms Kasumi.Fan.inventory_lab
#print axioms Kasumi.Fan.lab_integrable
#print axioms Kasumi.Fan.lab_identity
