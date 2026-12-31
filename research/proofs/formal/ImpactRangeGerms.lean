import ImpactTrackingLensRates

/-! Changing a positive C² profile outside arbitrary observed germs. The exceptional set is the closure, even for a dense set of zero volume. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}


def Preserves (S : Set ℝ) (f g : Profile) := ∀ z ∈ S, g.u =ᶠ[𝓝 z] f.u

theorem on_closure (hp : Preserves S f g) : EqOn g.u f.u (closure S) := by
  intro z hz
  exact closure_minimal (fun x hx => (hp x hx).eq_of_nhds)
    (isClosed_eq g.smooth.continuous f.smooth.continuous) hz

structure Gate (S : Set ℝ) where
  u : ℝ → ℝ
  smooth : ContDiff ℝ 2 u
  nonneg : ∀ y, 0 ≤ u y
  exactSet : Function.support u = (closure S)ᶜ

theorem gate (S : Set ℝ) : Nonempty (Gate S) := by
  obtain ⟨u,hu,hd,hr⟩ := isClosed_closure.isOpen_compl.exists_smooth_support_eq (s:=(closure S)ᶜ)
  exact ⟨u,hd.of_le (show ((2:ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top),fun y => (hr (mem_range_self y)).1,hu⟩

variable (b : Gate S)

def mask (n : ℕ) (y : ℝ) := Real.smoothTransition (n*b.u y-1)

theorem mask_smooth (n : ℕ) : ContDiff ℝ 2 (mask b n) := by
  have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  exact hs.comp ((contDiff_const.mul b.smooth).sub contDiff_const)

theorem near_sample {z : ℝ} (hz : z ∈ closure S) (n : ℕ) :
    mask b n =ᶠ[𝓝 z] (fun _ => 0) := by
  have he : b.u z = 0 := by
    by_contra hn
    have hh : z ∈ Function.support b.u := hn
    rw [b.exactSet] at hh
    exact hh hz
  have hc : Continuous (fun y => (n:ℝ)*b.u y) := continuous_const.mul b.smooth.continuous
  have he' : (n:ℝ)*b.u z < 1 := by rw [he,mul_zero]; exact zero_lt_one
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he')] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))

theorem mask_limit (y : ℝ) :
    ∀ᶠ n in atTop, mask b n y = (closure S)ᶜ.indicator (fun _ => (1:ℝ)) y := by
  by_cases hy : y ∈ closure S
  · rw [indicator_of_not_mem (show y ∉ (closure S)ᶜ from fun h => h hy)]
    exact Eventually.of_forall fun n => (near_sample b hy n).eq_of_nhds
  have hm : y ∈ Function.support b.u := by rw [b.exactSet]; exact hy
  have hp : 0 < b.u y := (b.nonneg y).lt_of_ne (Ne.symm hm)
  rw [indicator_of_mem (show y ∈ (closure S)ᶜ from hy)]
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
    (eventually_ge_atTop (2:ℝ))] with n hn
  exact Real.smoothTransition.one_of_one_le (by linarith only [hn])

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.on_closure
#print axioms Kasumi.Impact.Atlas.Realization.gate
#print axioms Kasumi.Impact.Atlas.Realization.mask_smooth
#print axioms Kasumi.Impact.Atlas.Realization.near_sample
#print axioms Kasumi.Impact.Atlas.Realization.mask_limit
