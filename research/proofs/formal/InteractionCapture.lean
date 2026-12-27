import InteractionPrimitiveNoise
import InteractionLineCost

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (r t : ℝ) (u : Cross) (ha : P.α ≠ 0) (ht : t ∈ times a)
variable (m e : ℝ → Readout)

def photo (x : ℝ) := channels (unpackData P.α t (m x))
def localError (x : ℝ) := budget a (radii P.α t (m x) (e x))
def imagePair := sectionPair (ξ+P.D*t) (finish T ξ+P.D*t) (photo P t m)
def lineError := ∫ x in (ξ+P.D*t)..(finish T ξ+P.D*t), localError (a:=a) P t m e x

structure Resolved : Prop where
  signal : finiteSection (ξ+P.D*t) (finish T ξ+P.D*t) (photo P t m)
  bound : IntervalIntegrable (localError (a:=a) P t m e) volume (ξ+P.D*t) (finish T ξ+P.D*t)
  accurate : ∀ᵐ x ∂lineMeasure P T ξ t, accuracy (m x) (trueData P T ξ ((t,x),u)) (e x)

include ha ht
theorem capture_bound (h : Resolved P T ξ t u m e) :
    gap₁ (imagePair P T ξ t m) (pairAt P T ξ t u) ≤ lineError P T ξ t m e := by
  apply section_gap (width_nonnegative P T ξ t) h.signal (true_finite P T ξ t u ha ht) h.bound
  filter_upwards [h.accurate,separated_ae P T ξ t u ha ht] with x hx hc
  exact centered_error t P T ξ u hx hc

def exactLine (x : ℝ) := trueData P T ξ ((t,x),u)
def precise : Readout := ⟨0,0,0⟩

omit ha ht in
theorem precise_zero (m : Readout) : budget a (radii P.α t m precise)=0 := by
  simp [budget,radii,precise,band_cost (by norm_num : (0:ℝ)≤1/2)]

theorem capture_exact : Resolved P T ξ t u (exactLine P T ξ t u) (fun _ => precise) ∧
    imagePair P T ξ t (exactLine P T ξ t u) = pairAt P T ξ t u ∧
    lineError P T ξ t (exactLine P T ξ t u) (fun _ => precise)=0 := by
  have hh : photo P t (exactLine P T ξ t u) = (fun x => detector P T ξ ((t,x),u)) := by
    funext x
    simp only [photo,exactLine,true_unpack,rawLine,detector]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [hh]; exact true_finite P T ξ t u ha ht
  · rw [show localError (a:=a) P t (exactLine P T ξ t u) (fun _ => precise) =
      (fun _ => 0) from funext fun _ => precise_zero P t _]
    exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x => by simp [accuracy,exactLine,precise]
  · rw [imagePair,hh]
    rfl
  simp [lineError,localError,precise_zero]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.capture_bound
#print axioms Kasumi.Interaction.precise_zero
#print axioms Kasumi.Interaction.capture_exact
