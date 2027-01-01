import shear_integral
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Local mechanical balance, for every classical solution in a layer.
The two production terms are fixed by the momentum and stress equations. -/
noncomputable section
namespace Kasumi.Antiplane
open Set MeasureTheory

def storeRate (ρ G : ℝ) (v τ : Field) (t X : ℝ) :=
  ρ*v t X*dt v t X + τ t X*dt τ t X/G
def workSlope (v τ : Field) (t X : ℝ) :=
  dx v t X*τ t X + v t X*dx τ t X
def dragField (ρ : ℝ) (v : Field) (t X : ℝ) := drag ρ t (v t X)
def relaxField (G : ℝ) (τ : Field) (t X : ℝ) := relax G t (τ t X)
def stored (ρ G l r : ℝ) (v τ : Field) (t : ℝ) :=
  ∫ X in l..r, energy ρ G (v t X) (τ t X)

variable {ρ G l r T : ℝ} {v τ : Field}

theorem time_cont (h : Regular v) (X : ℝ) : Continuous (fun t => v t X) :=
  continuous_iff_continuousAt.mpr fun t => (h.time t X).continuousAt

theorem space_cont (h : Regular v) (t : ℝ) : Continuous (v t) :=
  continuous_iff_continuousAt.mpr fun X => (h.space t X).continuousAt

theorem energy_cont (hv : Regular v) (hq : Regular τ) (ρ G t : ℝ) :
    Continuous (fun X => energy ρ G (v t X) (τ t X)) :=
  ((continuous_const.mul ((space_cont hv t).pow 2)).add
    (((space_cont hq t).pow 2).div_const _)).div_const _

theorem store_slope (hv : Regular v) (hq : Regular τ) (ρ G t X : ℝ) :
    HasDerivAt (fun s => energy ρ G (v s X) (τ s X)) (storeRate ρ G v τ t X) t := by
  apply (((((hv.time t X).pow 2).const_mul ρ).add
    (((hq.time t X).pow 2).div_const G)).div_const 2).congr_deriv
  dsimp [storeRate]
  ring

theorem rate_cts (hv : Regular v) (hq : Regular τ) (ρ G : ℝ) :
    Cts (storeRate ρ G v τ) :=
  ((continuous_const.mul hv.cont).mul hv.ct).add ((Continuous.mul hq.cont hq.ct).div_const _)

theorem slope_cts (hv : Regular v) (hq : Regular τ) :
    Cts (workSlope v τ) :=
  (Continuous.mul hv.cx hq.cont).add (Continuous.mul hv.cont hq.cx)

theorem continuous_damping (ht : T ≤ 1) :
    ContinuousOn damping (Icc (0:ℝ) T) :=
  continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    (fun _ hx => (by dsimp; linarith only [ht,hx.2]))

theorem drag_box (hv : Regular v) (ρ l r : ℝ) (ht : T ≤ 1) :
    Box l r T (dragField ρ v) :=
  (((continuous_damping ht).comp continuousOn_fst (fun _ h => h.1)).mul
    continuousOn_const).mul (hv.cont.continuousOn.pow 2)

theorem relax_box (hq : Regular τ) (G l r : ℝ) (ht : T ≤ 1) :
    Box l r T (relaxField G τ) :=
  (((continuous_damping ht).comp continuousOn_fst (fun _ h => h.1)).mul
    (hq.cont.continuousOn.pow 2)).div_const _

theorem local_power (h : Layer ρ G l r v τ) (hG : 0 < G)
    {t X : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : X ∈ Icc l r) :
    storeRate ρ G v τ t X + dragField ρ v t X + relaxField G τ t X = workSlope v τ t X := by
  unfold storeRate dragField relaxField workSlope drag relax
  field_simp
  linear_combination G*v t X * h.force t ht X hx + τ t X * h.strain t ht X hx

theorem stored_change (h : Layer ρ G l r v τ) (hl : l ≤ r) (ht : 0 ≤ T) :
    volumeWork l r T (storeRate ρ G v τ) = stored ρ G l r v τ T-stored ρ G l r v τ 0 := by
  have hc : Continuous (Function.uncurry (storeRate ρ G v τ)) := rate_cts h.vel h.stress ρ G
  have he (X : ℝ) : Continuous (fun t => storeRate ρ G v τ t X) :=
    hc.comp (continuous_id.prodMk continuous_const)
  rw [swap_work hl ht hc.continuousOn,stored,stored,
    ← intervalIntegral.integral_sub ((energy_cont h.vel h.stress _ _ T).intervalIntegrable _ _)
      ((energy_cont h.vel h.stress _ _ 0).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  exact fun X _ => intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => store_slope h.vel h.stress ρ G t X) ((he X).intervalIntegrable _ _)

theorem flux_work (hv : Regular v) (hq : Regular τ) (l r T : ℝ) :
    volumeWork l r T (workSlope v τ) = ∫ t in (0:ℝ)..T, v t r*τ t r - v t l*τ t l := by
  apply intervalIntegral.integral_congr
  intro t _
  have hc : Continuous (Function.uncurry (workSlope v τ)) := slope_cts hv hq
  have he : Continuous (workSlope v τ t) := hc.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun X _ => (hv.space t X).mul (hq.space t X)) (he.intervalIntegrable _ _)

theorem layer_balance (h : Layer ρ G l r v τ) (hG : 0 < G)
    (hl : l ≤ r) (ht : T ∈ Icc (0:ℝ) 1) :
    stored ρ G l r v τ T - stored ρ G l r v τ 0 +
      volumeWork l r T (dragField ρ v) + volumeWork l r T (relaxField G τ) =
        ∫ t in (0:ℝ)..T, v t r*τ t r - v t l*τ t l := by
  have he : Box l r T (storeRate ρ G v τ) := (rate_cts h.vel h.stress ρ G).continuousOn
  have hd := drag_box h.vel ρ l r ht.2
  have ha : Box l r T (storeRate ρ G v τ + dragField ρ v) := he.add hd
  rw [← stored_change h hl ht.1,← plus_work hl ht.1 he hd,
    ← plus_work hl ht.1 ha (relax_box h.stress G l r ht.2),← flux_work h.vel h.stress]
  exact work_eq hl ht.1 (fun t hu X hx => local_power h hG ⟨hu.1,hu.2.trans ht.2⟩ hx)

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.time_cont
#print axioms Kasumi.Antiplane.space_cont
#print axioms Kasumi.Antiplane.energy_cont
#print axioms Kasumi.Antiplane.store_slope
#print axioms Kasumi.Antiplane.rate_cts
#print axioms Kasumi.Antiplane.slope_cts
#print axioms Kasumi.Antiplane.continuous_damping
#print axioms Kasumi.Antiplane.drag_box
#print axioms Kasumi.Antiplane.relax_box
#print axioms Kasumi.Antiplane.local_power
#print axioms Kasumi.Antiplane.stored_change
#print axioms Kasumi.Antiplane.flux_work
#print axioms Kasumi.Antiplane.layer_balance
