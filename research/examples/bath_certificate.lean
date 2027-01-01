import bath_errors
import bath_motion

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release

/-- One reconstruction bounds the motion and every non-axial heat.
The longitudinal source A, scattering ratio and packet are common.
The distance on the right can be bounded without a reference solution. -/
theorem reconstruction {b β r : ℝ} {A : ℝ → ℝ} {g : Profile} {u : Flow}
    (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (h : Response b β A g u) (w : Block) (hr : dist w (step β ha hg w) ≤ r) :
    let v := safe w
    let k := rateK β A g u
    let l := rateK β A g v
    Near u v (2*r) ∧
    (∀ t ∈ slab, |heatIn A g u t - heatIn A g v t| ≤ 12*r ∧
      |k t-l t| ≤ 3*r/8 ∧
      ∀ (d : Branch) (P : Coupled.Vec), |placement d u t P 1-placement d v t P 1| ≤ t*(2*r)) ∧
    |dragH u 1-dragH v 1| ≤ 4*r ∧ |fluidH k u 1-fluidH l v 1| ≤ 5*r ∧
    |solidH k u 1-solidH l v 1| ≤ 5*r/2 ∧ |slipH b u 1-slipH b v 1| ≤ 4*r := by
  have he := path_residual hb hβ ha hg h w hr
  have hc : ∀ i, Box 0 1 1 (safe w i) := fun i => (safe_cont w i).continuousOn
  have hu := solution_bound hb hβ hg h
  have hd (t : ℝ) (ht : t ∈ slab) := rate_error hβ A g h.solves.cont hc hu (safe_size w) he ht
  have hk (t : ℝ) (_ : t ∈ slab) : |rateK β A g u t| ≤ 1/16 := by
    have hh := rate_window hβ A g u t
    exact abs_le.mpr ⟨by linarith only [hh.1],hh.2⟩
  obtain ⟨hdg,hf,hs,hp⟩ := heat_errors h.solves hc
    (rate_continuous β ha g (safe_cont w)).continuousOn hb hk hd hu (safe_size w) he
  dsimp only
  refine ⟨he,?_,by linarith only [hdg],by linarith only [hf],
    by linarith only [hs],by linarith only [hp]⟩
  intro t ht
  refine ⟨?_,by linarith only [hd t ht],fun d P => motion_error d h.solves.cont hc he ht P⟩
  rw [heatIn,heatIn,sub_sub_sub_cancel_left,abs_sub_comm]
  linarith only [energy_error h.solves.cont hc hu (safe_size w) he ht]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.reconstruction
