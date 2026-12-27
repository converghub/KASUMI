import BuriedWeakStreamCont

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
variable {X : Type*} [TopologicalSpace X]
variable {P : Setup} {t x z : X → ℝ} (hc : Continuous P.b) (hw : Global w)
    (ht : Continuous t) (hx : Continuous x) (hz : Continuous z)

include hw ht
theorem smooth_heat (D : ℝ) (b : ℝ → ℝ) (z x : X → ℝ) (i : I) :
    Continuous fun y =>
    PhaseDrag.heat (EulerRay.vel (value D b (z y) w (t y) (x y)))
      (link (value D b (z y) w (t y) (x y))) i := by
  simp only [value,heat_share]
  have ha := hw.slip.comp ht
  exact ((continuous_const.mul (continuous_coeff.comp ha)).mul (ha.pow 2)).div_const _

theorem smooth_force (D : ℝ) (b : ℝ → ℝ) (z x : X → ℝ) (i : I) (k : V) :
    Continuous fun y =>
    PhaseDrag.force (EulerRay.vel (value D b (z y) w (t y) (x y)))
      (link (value D b (z y) w (t y) (x y))) i k := by
  simp only [value,resistance]
  have ha := hw.slip.comp ht
  fin_cases k
  · exact continuous_const
  · exact continuous_const.mul ((continuous_const.mul (continuous_coeff.comp ha)).mul ha)
  exact continuous_const

include hc hx hz
theorem source_cont (i : I) (m : Kind) :
    Continuous fun y => (flow P.D P.b (z y) P.L P.hL i m w).S (t y) (x y) := by
  have hs := smooth_heat hw ht P.D P.b z x i
  have hf := smooth_force hw ht P.D P.b z x i
  have hq := varies hc hw ht hx hz i
  cases m with
  | mass => exact continuous_const
  | momentum k => exact (hf k).neg
  | energy =>
    simp only [flow,source,value,conduction,sub_zero]
    exact hs.sub (continuous_finset_sum _ fun k _ => (hq.velocity k).mul (hf k))
  | internal =>
    simp only [flow,source,value,conduction,sub_zero]
    exact hs.sub ((hq.pressure.sub continuous_const).mul (hw.grad.comp (ht.prodMk hx)))
  | entropy =>
    simp only [flow,source,value,conduction,thermal,sub_zero]
    exact hs.div (continuous_const.div (hw.rho.comp ht) (fun _ => (w.density _).ne'))
      (fun _ => (div_pos w.pressure (w.density _)).ne')

theorem bulk_cont (i : I) (m : Kind) (c r : ℝ) (φ : Test4) {u : X → ℝ} (hu : Continuous u) :
    Continuous fun y => integrand P.D c r (restrict φ (u y,z y))
      (flow P.D P.b (z y) P.L P.hL i m w) (t y) (x y) := by
  have h₁ : Continuous fun y => r*x y := continuous_const.mul hx
  have h₂ : Continuous fun y => ((t y,lab P.D c r (t y) (x y)),(u y,z y)) :=
    (ht.prodMk ((continuous_const.add (continuous_const.mul ht)).add h₁)).prodMk (hu.prodMk hz)
  have hU := flux_cont hc hw ht h₁ hz (EulerRay.time V) i m
  have hF := flux_cont hc hw ht h₁ hz (ray P.D) i m
  have hS := source_cont hc hw ht h₁ hz i m
  exact ((hU.mul ((derivative_cont φ τ).comp h₂)).add
    ((hF.add (continuous_const.mul hU)).mul ((derivative_cont φ ex).comp h₂))).add
    (hS.mul ((test_cont φ).comp h₂))

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.smooth_heat
#print axioms Kasumi.BuriedWeak.smooth_force
#print axioms Kasumi.BuriedWeak.source_cont
#print axioms Kasumi.BuriedWeak.bulk_cont
