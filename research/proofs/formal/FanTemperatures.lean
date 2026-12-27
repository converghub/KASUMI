import FanQuadratic

/-! The unresolved kinetic energy enters as positive additions to a common thermal background. The contrast and mean at the initial instant are independent of the hidden pressure. -/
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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open BuriedFV (quad ConservesAverage)
variable (i : I)

def background (a : Range) (α t : ℝ) :=
  (2+4*lag a t+load a/2+1/6+thin t^2*α^2*load a^3/6)/(load a+1)
def spread (a : Range) (p t : ℝ) := second a p t/(2*(load a+1))
def shadowT (a : Range) (α p t : ℝ) (i : I) :=
  background a α t + (s i)^2*spread a p t
def startGap (a : Range) := (load a*reserve a+1)/(2*(load a+1))
def startMean (a : Range) (α : ℝ) := BuriedFV.cold a α + startGap a/2
def mode (i : I) := (s i)^2-1/2
def profile (u d : ℝ) (i : I) := u + mode i * d

theorem base_floor (a : Range) (α : ℝ) (ht : 0 ≤ t) : 1/2 < background a α t := by
  have hp : 0 < load a := by linarith only [BuriedFV.load_gt a]
  rw [background,lt_div_iff₀ (by positivity)]
  linarith only [Buried.lag_pos a ht,show 0 ≤ thin t^2*α^2*load a^3 by positivity]

theorem reserve_gt (a : Range) : 10 < reserve a := by
  unfold reserve
  linarith only [ceiling_pos a]

theorem gap_floor (a : Range) : 0 < startGap a := by
  have hp : 0 < load a := by linarith only [BuriedFV.load_gt a]
  have hr : 0 < reserve a := by linarith only [reserve_gt a]
  unfold startGap
  positivity

theorem shadow_zero (a : Range) (α p : ℝ) :
    shadowT a α p 0=profile (startMean a α) (startGap a) := by
  funext i
  simp only [shadowT,background,spread,second,span,add_zero,log_one,edge,density_thin (le_refl 0),
    BuriedFV.cold,profile,startGap,mode,startMean,lag]
  ring

theorem second_pos (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a)) : 0 < second a p t := by
  have hu : lag a t ≤ 1 := by unfold lag;linarith only [ht.2,window_lt a]
  have hp : 0 < p+3 := by linarith only [strong h]
  have hl : 0 < load a := by linarith only [BuriedFV.load_gt a]
  have hv : 0 < pressureVolume a p t := by
    unfold pressureVolume outer
    linarith only [ht.2,window_lt a,mul_pos hp (Buried.lag_pos a ht.1)]
  have hv' : pressureVolume a p t ≤ load a := by
    unfold pressureVolume outer load Buried.guard
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,h.2,strong h,ht.1]
  have he := mul_le_mul_of_nonneg_right (log_upper ht) hv.le
  have hx := mul_le_mul_of_nonneg_left (reserve_gt a).le hl.le
  have hh := mul_nonneg (show 0 ≤ p+1 by linarith only [strong h]) (Ψ_floor (span_pos ht.1))
  unfold second
  linarith only [he,hx,hh,hv',hl,(edge_bound ht).1]

theorem shadow_floor (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a)) :
    0 < shadowT a α p t i := by
  have hl : 0 < load a := by linarith only [BuriedFV.load_gt a]
  have hv := second_pos h ht
  have hb : 0 < background a α t := by linarith only [base_floor a α ht.1]
  unfold shadowT spread
  positivity

theorem scaled_background (a : Range) (α t : ℝ) :
    (load a+1)*background a α t = 2+4*lag a t+load a/2+1/6+thin t^2*α^2*load a^3/6 :=
  mul_div_cancel₀ _ (by linarith only [BuriedFV.load_gt a])

theorem scaled_spread (a : Range) (p t : ℝ) :
    2*(load a+1)*spread a p t=second a p t :=
  mul_div_cancel₀ _ (by linarith only [BuriedFV.load_gt a])

end Kasumi.Fan
#print axioms Kasumi.Fan.base_floor
#print axioms Kasumi.Fan.reserve_gt
#print axioms Kasumi.Fan.gap_floor
#print axioms Kasumi.Fan.shadow_zero
#print axioms Kasumi.Fan.second_pos
#print axioms Kasumi.Fan.shadow_floor
#print axioms Kasumi.Fan.scaled_background
#print axioms Kasumi.Fan.scaled_spread
