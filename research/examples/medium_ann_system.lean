import medium_ann_inlet
import medium_ann_unique
import medium_ann_chart
import medium_ann_balance
import medium_ann_gas
import medium_ann_load

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

/-- All subsystem laws evaluated at the same time, interface and pressure.
The outer normal traction follows from the liquid and solid stresses. -/
structure CoupledRing (M b t : ℝ) (R V : ℝ → ℝ) (L A ρl ρs α μ G η β s : ℝ) : Prop where
  radialLaws : MaterialLaws b t (wallP M b R) L ρl ρs α μ G η
  axialLaws : AxialLaws b t L A ρs G β s
  loads : LoadLaws ⟨b,L,A,ρl,ρs,α,μ,G,η⟩
  identification : Identified b t (wallP M b R) L A ρl ρs α μ G η β s
  ledger : Balance M b t R V L A ρl ρs α μ G η β s

structure RingExperiment (M c b : ℝ) (Q U R V X : ℝ → ℝ) : Prop where
  inlet : RingInlet M (front M) c Q U
  layer : RingResolved M b R V
  chart : RingChart M b R V X
  location : 0 < b
  pressure : 0 < wallP M b R
  unique : ∀ d B W, front M ≤ d → (∀ r ∈ Icc (front M) d, Layer (tailK M) B W r) →
    B (front M) = ratio M → W (front M) = slip M+2*front M → W d = 2*d →
    b = d ∧ EqOn R B (Icc (front M) b) ∧ EqOn V W (Icc (front M) b)
  gas : GasBudget M b R V
  contact : ∀ F, ContDiff ℝ 1 F → ∀ t, 0 < t → Joined M c b Q U R V F t
  link : ∀ t L A ρl ρs α μ G η β s,
    0 < t → 0 < L → 0 < A → 0 < ρl → 0 < ρs → 0 < α → 0 < μ →
    0 < G → 0 < η → 0 < β → 0 < s → CoupledRing M b t R V L A ρl ρs α μ G η β s

theorem experiment {M : ℝ} (hM : 1 < M) : ∃ c b Q U R V X, RingExperiment M c b Q U R V X := by
  have hf : 0 < front M := div_pos (slip_pos hM) (by norm_num)
  obtain ⟨c,Q,U,hi⟩ := inlet hM hf
  obtain ⟨b,R,V,h⟩ := resolve hM
  obtain ⟨X,hx⟩ := chart hM h
  have hb := hf.trans h.width
  have hp : 0 < wallP M b R := by
    have hr := (h.eqs _ (right_mem_Icc.mpr h.width.le)).2.1
    have hk := tailK_pos hM
    unfold wallP
    positivity
  have hg := gas_budget hM h.width h.eqs h.sub h.compress h.density h.velocity h.wall
  refine ⟨c,b,Q,U,R,V,X,hi,h,hx,hb,hp,fun _ _ _ => wall_unique hM h.toRingTail,hg,
    fun _ hF _ => joined hM hi.start.le h.width.le hi.bulk hi.density hi.velocity
      h.eqs h.density h.velocity h.wall hF,?_⟩
  intro t L A ρl ρs α μ G η β s ht hL hA hl hr hα hμ hG hη hβ hs
  have ha := axial_laws hb ht hL hA hr hG β s
  have hu := identified hb ht hL hA hs (wallP M b R) ρl ρs α μ G η β
  exact ⟨material_laws hb ht hL _ _ _ _ _ _ _,ha,prescribed_load hb hL hA hl hr α μ G η,
    hu,balance hM hb ht hL hA h hg ha hu hα hμ hη hβ hs⟩

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.experiment
