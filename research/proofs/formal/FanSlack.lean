import FanDimension

/-! For a positive noise budget the work and drag estimates have room to accommodate a finite rational logarithm approximation without increasing the joint minimax radius. -/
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

open BuriedFV (copies copied_sum lower_admits upper_admits)


def margin (a : Range) (u t : ℝ) := window a*shockSlope a u t

theorem log_half (ht : t ∈ Icc 0 (window a)) : t/2 ≤ log (span t) := by
  have hv := span_pos ht.1
  apply le_trans _ (one_sub_inv_le_log_of_pos hv)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hv]
  have hp : t ≤ 1 := by linarith only [ht.2,window_lt a]
  unfold span
  linarith only [mul_le_mul_of_nonneg_left hp ht.1]

theorem slopes_strict (hu : 0 ≤ u) (ht : t ∈ Icc 0 (window a)) :
    margin a u t ≤ dragSlope a u t ∧
    dragSlope a u t ≤ shockSlope a u t-margin a u t := by
  have he : log (span t) ≤ t := by simpa [span] using log_le_sub_one_of_pos (span_pos ht.1)
  have hd : 0 ≤ 1-2*window a := by linarith only [window_lt a]
  have hu' := Buried.lag_pos a hu
  unfold margin shockSlope dragSlope
  rw [←mul_div_assoc,←sub_div]
  constructor <;> apply div_le_div_of_nonneg_right _ hu'.le
  · linarith only [mul_le_mul_of_nonneg_left he hd,mul_nonneg (window_pos a).le ht.1]
  linarith only [mul_le_mul_of_nonneg_left (log_half ht) hd,
    mul_le_mul_of_nonneg_right (window_lt a).le ht.1,ht.1]

theorem margin_valid (hu : 0 ≤ u) (ht : 0 ≤ t) : 0 ≤ margin a u t :=
  mul_nonneg (window_pos a).le (div_nonneg ht (Buried.lag_pos a hu).le)

theorem adjust_component {a b c x y g d e : ℝ}
    (ha : |a| ≤ g-d) (hb : |b| ≤ g-d) (hc : |c| ≤ d*e) (hx : |x|+|y| ≤ e) :
    |a*x+b*y+c| ≤ g*e := by
  have hh := mul_le_mul_of_nonneg_left hx ((abs_nonneg a).trans ha)
  refine (abs_add_le _ _).trans ?_
  linarith only [hh,two_coefficients (x:=x) (y:=y) ha hb,hc]

def amend (q : Components) (d : ℝ) : Components :=
  {q with compression:=q.compression-d,friction:=q.friction+d}

theorem amended_bound (N : ℕ) (hu : 0 ≤ u) (ht : H.sum ∈ Icc (0:ℝ) (window a))
    {v w : Channels} (he : gap₁ v w ≤ ε) (hd : |d| ≤ margin a u H.sum*ε) :
    Within (shockSlope a u H.sum*ε) (estimate a α L σ H N u v)
      (amend (estimate a α L σ H N u w) d) := by
  have hs := estimate_stable (a:=a) α L σ N hu ht.1 he
  obtain ⟨h₁,_,h₂,_⟩ := estimate_delta α L σ a N u H v w
  obtain ⟨hc,hb⟩ := slopes_strict hu ht
  have hh := (margin_valid hu ht.1).trans hc
  have hx : |dragSlope a u H.sum| ≤ shockSlope a u H.sum-margin a u H.sum := by
    rw [abs_of_nonneg hh];exact hb
  have hy : |shockSlope a u H.sum-dragSlope a u H.sum| ≤
      shockSlope a u H.sum-margin a u H.sum := by
    rw [abs_of_nonneg (sub_nonneg.mpr (slope_bounds hu ht.1).2)]
    exact sub_le_sub_left hc _
  refine ⟨?_,hs.shock,?_,hs.space,hs.time,hs.iterate⟩
  · simp only [amend]
    rw [show ∀ x y d : ℝ, x-(y-d)=x-y+d from by intros;ring,h₁]
    exact adjust_component (by rw [abs_neg];exact hx) hy hd he
  simp only [amend,←sub_sub,h₂,sub_eq_add_neg _ d]
  exact adjust_component hx hx (by rw [abs_neg];exact hd) he

end Kasumi.Fan
#print axioms Kasumi.Fan.log_half
#print axioms Kasumi.Fan.slopes_strict
#print axioms Kasumi.Fan.margin_valid
#print axioms Kasumi.Fan.adjust_component
#print axioms Kasumi.Fan.amended_bound
