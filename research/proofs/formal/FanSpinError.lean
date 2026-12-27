import FanSpinEstimate

/-! The maximum absolute reconstruction error is bounded by the target-to-lag ratio times the sum of the two aggregate absolute errors. There is no factor of two from the compression term. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

variable (hu : u ∈ Icc (0:ℝ) (window a)) (ha : α ≠ 0)

theorem two_coefficients {c b x y m : ℝ} (hc : |c| ≤ m) (hb : |b| ≤ m) :
    |c*x+b*y| ≤ m*(|x|+|y|) := by
  rw [mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem estimate_delta (a : Range) (N : ℕ) (u : ℝ) (H : List ℝ) (v w : Channels) :
    let X := estimate a α L σ H N u v
    let Y := estimate a α L σ H N u w
    let g := shockSlope a u H.sum
    let c := dragSlope a u H.sum
    let x := v.1-w.1
    let y := v.2-w.2
    X.compression-Y.compression= -c*x+(g-c)*y ∧
    X.shock-Y.shock=g*x+0*y ∧ X.friction-Y.friction=c*x+c*y ∧
    X.space-Y.space= -g*x+ -g*y ∧ X.time=Y.time ∧ X.iterate=Y.iterate := by
  simp only [estimate,complete,assemble,predictedDrag,predictedGain,coefficient,
    fromPair,shockSlope,dragSlope]
  refine ⟨?_,?_,?_,?_,True.intro,True.intro⟩ <;> ring

theorem estimate_stable (N : ℕ) (hu : 0 ≤ u) (ht : 0 ≤ H.sum)
    {v w : Channels} (he : gap₁ v w ≤ ε) :
    Within (shockSlope a u H.sum*ε) (estimate a α L σ H N u v) (estimate a α L σ H N u w) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := estimate_delta α L σ a N u H v w
  obtain ⟨hc,hd⟩ := slope_bounds (a:=a) hu ht
  have hg := hc.trans hd
  have hb := mul_le_mul_of_nonneg_left he hg
  have hp := mul_nonneg hg ((gap_nonneg _ _).trans he)
  constructor
  · rw [h₁]
    exact (two_coefficients (by rw [abs_neg,abs_of_nonneg hc];exact hd)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hd)];exact sub_le_self _ hc)).trans hb
  · rw [h₂]
    exact (two_coefficients (abs_of_nonneg hg).le (by rwa [abs_zero])).trans hb
  · rw [h₃]
    exact (two_coefficients ((abs_of_nonneg hc).le.trans hd)
      ((abs_of_nonneg hc).le.trans hd)).trans hb
  · rw [h₄]
    have hu' : |(-shockSlope a u H.sum)| ≤ shockSlope a u H.sum := by
      rw [abs_neg,abs_of_nonneg hg]
    exact (two_coefficients hu' hu').trans hb
  · rwa [h₅,sub_self,abs_zero]
  rwa [h₆,sub_self,abs_zero]

include hs hu ha
theorem pair_bound {v : Channels} (hv : gap₁ v (signals D B z α T u) ≤ ε) :
    Within (shockSlope a u H.sum*ε) (actual D B z α L hL T σ H)
      (estimate a α L σ H T.points.length u v) := by
  rw [←sensor_recovers D B z α L hL T σ hs hu ha]
  exact estimate_stable α L σ _ hu.1 (end_time hs).1 (by rwa [gap_symm])

theorem surveyed_bound {v : Channels} (hv : Survey a (layout D B z α T u) ε v) :
    Within (shockSlope a u H.sum*ε) (actual D B z α L hL T σ H)
      (estimate a α L σ H T.points.length u v) := by
  apply pair_bound D B z α L hL T σ hs hu ha
  rw [signals_exact hu D B z α ha T]
  exact observed_error hu D B z α ha T hv

end Kasumi.Fan
#print axioms Kasumi.Fan.two_coefficients
#print axioms Kasumi.Fan.estimate_delta
#print axioms Kasumi.Fan.estimate_stable
#print axioms Kasumi.Fan.pair_bound
#print axioms Kasumi.Fan.surveyed_bound
