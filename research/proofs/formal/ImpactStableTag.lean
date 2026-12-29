import ImpactStableTraces
import ImpactGermFront

/-! One smooth law shared by all material labels, with a separate entropy scale. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

variable {F : Plane → ℝ} {h τ : ℝ}

def encode (h : ℝ) (x : ℝ × ℝ) : Plane := Envelope.pair x.1 (x.2*h)

theorem smooth_encode (h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (encode h) := by
  have he : encode h = fun x : ℝ × ℝ =>
      x.1 • Envelope.pair 1 0 + (x.2*h) • Envelope.pair 0 1 :=
    funext fun x => split_pair _
  rw [he]
  exact (contDiff_fst.smul contDiff_const).add
    ((contDiff_snd.mul contDiff_const).smul contDiff_const)

theorem rising (hf : Envelope.Stable F) (hh : 0 < h) (ht : 0 < τ) :
    StrictMono (fun s : ℝ => F (encode h (τ,s))) := by
  intro a b hab
  have ne : encode h (τ,a) ≠ encode h (τ,b) :=
    fun z => (mul_lt_mul_of_pos_right hab hh).ne (congrArg (fun x : Plane => x 1) z)
  have z := strict_support positive_convex hf
    (show encode h (τ,a) ∈ positive from ht)
    (show encode h (τ,b) ∈ positive from ht) ne
  have g : 0 < tval F (encode h (τ,a)) := (hf _ ht).gradient.2
  rw [tangent_plane,show encode h (τ,b) 0 - encode h (τ,a) 0 = 0 from sub_self _,
    mul_zero,sub_zero] at z
  exact lt_trans (lt_add_of_pos_right _ (mul_pos g
    (sub_pos.mpr (mul_lt_mul_of_pos_right hab hh)))) z

def tagged (hf : Envelope.Stable F) (hh : 0 < h) : Interface.Caloric where
  U := fun v s => F (encode h (v,s))
  increases := fun _ => rising hf hh

theorem smooth_tagged (hf : Envelope.Stable F) (hh : 0 < h) :
    Interface.Germ.Smooth (tagged hf hh) := by
  intro x hx
  have g := (hf (encode h x) hx).smooth
  exact (g.comp x (smooth_encode h).contDiffAt).contDiffWithinAt

theorem at_station (a : Fluid) (hh : 0 < h) :
    encode h (a.ρ⁻¹,entropy a h) = thermalStation a := by
  simp only [encode,thermalStation,entropy,div_mul_cancel₀ _ hh.ne',div_one]

theorem same (a : Fluid) (hf : Envelope.Stable F) (hh : 0 < h)
    (he : F =ᶠ[𝓝 (thermalStation a)] chart a.g) :
    Interface.Germ.Agrees (thermalEOS a.g hh) (tagged hf hh) a.ρ⁻¹ (entropy a h) := by
  have ht : Tendsto (encode h) (𝓝 (a.ρ⁻¹,entropy a h)) (𝓝 (thermalStation a)) := by
    rw [← at_station a hh]
    exact (smooth_encode h).continuous.continuousAt
  apply (he.comp_tendsto ht).trans
  refine Eventually.of_forall fun p => ?_
  simp only [Function.comp_apply,chart,encode,Envelope.fst,Envelope.snd,
    thermalEOS,adiabat,mul_one]

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.smooth_encode
#print axioms Kasumi.Impact.Atlas.Rail.Stability.rising
#print axioms Kasumi.Impact.Atlas.Rail.Stability.smooth_tagged
#print axioms Kasumi.Impact.Atlas.Rail.Stability.at_station
#print axioms Kasumi.Impact.Atlas.Rail.Stability.same
