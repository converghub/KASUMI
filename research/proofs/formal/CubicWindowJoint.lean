import CubicWindowSensor
import CubicWindowPrecision

/-! Exact scalar feasibility from either cubic rule supplies the original pressure channel and the six-component guarantee for three unresolved tiles. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet Kasumi.BuriedFV
variable {a : Range} {J : List ℝ} {mode : Bool} {δ ξ : ℚ}

def target {K : Type} [_root_.Field K] (x : K) := x^3/32

theorem target_cost (x : ℝ) : target x=(Lobe.lip 2:ℝ)*Lobe.budget 3 x := by
  norm_num [target,Lobe.lip,Lobe.budget]
  ring

theorem target_cast (ξ : ℚ) : ((target ξ:ℚ):ℝ)=target (ξ:ℝ) := by simp [target]

theorem target_positive (hx : 0<ξ) : 0<target ξ := by unfold target;positivity

theorem cubic_fraction (ha : a.lo<a.hi) (hx : 0<x) (hy : x<1) :
    let v := a.lo+(a.hi-a.lo)*x
    Admits a v ∧ v<a.hi ∧ percent a v=x := by
  have ht := sub_pos.mpr ha
  have hl := mul_pos ht hx
  have hu := mul_lt_of_lt_one_right ht hy
  have hv : a.lo+(a.hi-a.lo)*x<a.hi := by linarith only [hu]
  refine ⟨⟨le_add_of_nonneg_right hl.le,hv.le⟩,hv,?_⟩
  simp only [percent,add_sub_cancel_left,mul_div_cancel_left₀ _ ht.ne']

variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem transfer (ha : a.lo<a.hi) (hs : Schedule a J)
    (hd : 0<d) (hc : Allows mode d B) (hb : 0≤B)
    (hr : oneRadius a 3 3 0 B J.sum≤r) :
    Lobe.solves D₀ g₀ y₀ α L hL a 2 J d r := by
  refine Lobe.transfer D₀ g₀ y₀ α L hL ha (by decide) (k:=3) (by decide) hs hb
    (fun u V => feedback 2 (cubicCurve (tune mode d B)) (totals (raw mode d B))
      (Lobe.observations u) V) ?_ hr
  intro T₀ V hl h
  dsimp only
  rw [feedback_history]
  have hu := additive_response (cubic_monic _) (signal_bound hd hc) h
    (H:=powers (Lobe.units T₀)) (E:=fun _ => 0) (by simp)
  simpa [Lobe.surcharge,Lobe.units,hl] using hu

theorem six (hs : Schedule a J) (ht : 0<J.sum) (hv : Admits a v) (hy : v<a.hi)
    (hd : 0<d) (hc : Allows mode d (target (percent a v))) :
    Lobe.solves D₀ g₀ y₀ α L hL a 2 J d (rateGoal a 3 J.sum v) := by
  have hx := div_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr a.valid)
  have hb : 0≤Lobe.budget 3 (percent a v) := by unfold Lobe.budget percent;positivity
  refine transfer D₀ g₀ y₀ α L hL (hv.1.trans_lt hy) hs hd hc ?_ ?_
  · rw [target_cost];exact mul_nonneg (Lobe.lip_pos _).le hb
  rw [target_cost]
  exact (Lobe.rule (by decide) hb ht hv hy).mpr le_rfl

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.target_cost
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.target_cast
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.target_positive
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cubic_fraction
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.transfer
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.six
