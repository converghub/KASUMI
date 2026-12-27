import FanSlabPair
import FanPulseIntegral

/-! One laboratory test over the full three-dimensional train. Each summand is the physical integral over one of the eight disjoint interiors of each tile, with both time faces and all transverse boundary terms retained. -/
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

def volumeTrain (t₀ t₁ : ℝ) :=
  ∑ k : Index T, bothWeak (ok T k) D B α (site ξ k.val) L hL i m φ R t₀ t₁

def pulseTrain (t₀ t₁ : ℝ) :=
  ∑ k : Index T, bothPulse D (site ξ k.val) L i m φ R t₀ t₁ a (T.points.get k)

def pulses (t₀ t₁ : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∑ k : Index T,
    (measurePulse D (site ξ k.val) 1 φ R t₀ t₁ (BuriedWeak.shock a (T.points.get k)) (f (T.points.get k)) +
     measurePulse D (site ξ k.val) (-1) φ R t₀ t₁ (BuriedWeak.shock a (T.points.get k)) (f (T.points.get k)))

def netEnds (t₀ t₁ : ℝ) :=
  externalX D B L hL i m φ R t₀ t₁ (finish T ξ) - externalX D B L hL i m φ R t₀ t₁ ξ

theorem conserved_pulses (hc : conservative m) (t₀ t₁ : ℝ) :
    pulseTrain D L i m φ R T ξ t₀ t₁ = 0 := by
  simp [pulseTrain,bothPulse,conserved_measure D _ _ L i m φ R _ hc]

theorem internal_pulses (t₀ t₁ : ℝ) :
    pulseTrain D L i .internal φ R T ξ t₀ t₁ =
      pulses D φ R T ξ t₀ t₁ (revHeat L i) + pulses D φ R T ξ t₀ t₁ (irrHeat i) := by
  rw [pulses,pulses,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [bothPulse,internal_measure,internal_measure]
  ring

include ht
theorem entropy_pulses (hp : ∀ e, 0 ≤ φ.val e) :
    0 ≤ pulseTrain D L i .entropy φ R T ξ t₀ t₁ := by
  apply Finset.sum_nonneg
  intro k _
  exact add_nonneg (entropy_measure (ok T k) D _ _ L i φ R ht _ hp)
    (entropy_measure (ok T k) D _ _ L i φ R ht _ hp)

include hj
theorem weak_train :
    volumeTrain D B α L hL i m φ R T ξ t₀ t₁ + pulseTrain D L i m φ R T ξ t₀ t₁ =
      netEnds D B L hL i m φ R T ξ t₀ t₁ := by
  rw [volumeTrain,pulseTrain,netEnds,←Finset.sum_add_distrib,←BuriedWeak.telescope T ξ]
  exact Finset.sum_congr rfl fun k _ =>
    pair_weak (ok T k) D B α (site ξ k.val) L hL i m φ R ht hj

theorem weak_conservation (hc : conservative m) :
    volumeTrain D B α L hL i m φ R T ξ t₀ t₁ = netEnds D B L hL i m φ R T ξ t₀ t₁ := by
  simpa only [conserved_pulses D L i m φ R T ξ hc,add_zero] using
    weak_train D B α L hL i m φ R ht hj T ξ

theorem weak_internal :
    volumeTrain D B α L hL i .internal φ R T ξ t₀ t₁ +
      (pulses D φ R T ξ t₀ t₁ (revHeat L i) + pulses D φ R T ξ t₀ t₁ (irrHeat i)) =
      netEnds D B L hL i .internal φ R T ξ t₀ t₁ := by
  rw [←internal_pulses]
  exact weak_train D B α L hL i .internal φ R ht hj T ξ

theorem weak_entropy (hp : ∀ e, 0 ≤ φ.val e) :
    volumeTrain D B α L hL i .entropy φ R T ξ t₀ t₁ ≤
      netEnds D B L hL i .entropy φ R T ξ t₀ t₁ := by
  rw [←weak_train D B α L hL i .entropy φ R ht hj T ξ]
  exact le_add_of_nonneg_right (entropy_pulses D L i φ R ht T ξ hp)

end Kasumi.Fan
#print axioms Kasumi.Fan.conserved_pulses
#print axioms Kasumi.Fan.internal_pulses
#print axioms Kasumi.Fan.entropy_pulses
#print axioms Kasumi.Fan.weak_train
#print axioms Kasumi.Fan.weak_conservation
#print axioms Kasumi.Fan.weak_internal
#print axioms Kasumi.Fan.weak_entropy
