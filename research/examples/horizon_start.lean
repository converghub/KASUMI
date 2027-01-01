import free_geometry
import traction_frame

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

/-- Conditions only on the launch field, on neighbourhoods of the indicated sets. -/
structure Data (b : Body) (c : ℝ) (v : Vec → Vec) : Prop where
  smooth : ContDiff ℝ 1 v
  spec : b.region ⊆ interior {x | Spectrum (spatial v x) c}
  solid : closure b.solid ⊆ interior {x | spatial v x = c • eye}

namespace Data

theorem compatible (hd : Data b c v) : Compatible v b c := by
  constructor
  · filter_upwards [b.vol_inside] with x hx using (interior_subset (hd.spec hx) : x ∈ {z | Spectrum (spatial v z) c})
  · filter_upwards [Drift.shear_mem b] with x hx using
      (interior_subset (hd.solid (subset_closure hx)) : x ∈ {z | spatial v z = c • eye})

end Data

def Match (m : Motion) (b : Body) (v : Vec → Vec) (t : ℝ) : Prop :=
  EqOn (m.pos t) ((coast v).pos t) b.region ∧ EqOn (m.vel t) v b.region

namespace Match

theorem gradient (h : Match m b v t) (hd : Data b c v) (hr : m.Regular b c t) :
    ∀ᵐ x ∂b.vol, m.F t x = eye + t • spatial v x ∧ m.J t x = dilation c t ^ 3 := by
  have hf : Differentiable ℝ ((coast v).pos t) :=
    differentiable_id.add ((hd.smooth.differentiable le_rfl).const_smul t)
  filter_upwards [Motion.match_gradient (n := coast v) hr h.1 hf,hd.compatible.1] with x hx hs
  rw [Motion.J,hx,coast_gradient hd.smooth,spectrum_jac hs]
  exact ⟨rfl,rfl⟩

theorem positive (h : Match m b v t) (hd : Data b c v) (hr : m.Regular b c t)
    (hb : b.region.Nonempty) : 0 < dilation c t := by
  by_contra! hn
  have bad : (fun _ : Vec => (0:ℝ)) =ᵐ[b.vol] (fun _ => 1) := by
    filter_upwards [hr.orientation,h.gradient hd hr] with x hx hg
    rw [hg.2] at hx
    exact False.elim (not_lt.mpr (show dilation c t ^ 3 ≤ 0 by
      rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn) hx)
  obtain ⟨x,hx⟩ := hb
  exact zero_ne_one (Measure.eqOn_of_ae_eq (μ := volume) (s := b.region)
    bad continuousOn_const continuousOn_const b.full hx)

theorem stored (h : Match m b v t) (hd : Data b c v) (hr : m.Regular b c t) :
    m.stored b t = 0 := by
  have ha : ∀ᵐ x ∂b.shear, m.F t x = eye + t • spatial v x ∧ m.J t x = dilation c t ^ 3 := by
    rw [ae_iff,Body.shear,Measure.smul_apply]
    rw [nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_le_self _)
      (ae_iff.mp (h.gradient hd hr)).le),smul_zero]
  have he : m.strain t =ᵐ[b.shear] fun _ => 0 := by
    filter_upwards [ha,hd.compatible.2] with x hx hs
    rw [Motion.strain,hx.1,hs,smul_smul,← show (1 + t * c) • eye = eye + (t*c) • eye by
        rw [add_smul,one_smul],elastic_scale]
  rw [Motion.stored,integral_congr_ae he,integral_zero]

theorem volume (h : Match m b v t) (hd : Data b c v) (hr : m.Regular b c t)
    (hp : 0 < dilation c t) : m.volumeGap b c t = 0 := by
  rw [hr.volume_eq hp]
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [h.gradient hd hr] with x hx
  simp [hx.2]

end Match

theorem closed_times (h : Evolution m b c T v) :
    IsClosed {s | Match m b v s} := by
  have he : {s | Match m b v s} =
      ⋂ x ∈ b.region, {s | m.pos s x = x + s • v x} ∩ {s | m.vel s x = v x} := by
    ext s
    simp only [mem_setOf,Match,EqOn,coast,mem_iInter,mem_inter_iff]
    exact ⟨fun ⟨h₁,h₂⟩ x hx => ⟨h₁ hx,h₂ hx⟩,fun k =>
      ⟨fun x hx => (k x hx).1,fun x hx => (k x hx).2⟩⟩
  rw [he]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  · exact isClosed_eq (h.pos.comp (continuous_id.prodMk continuous_const))
      (continuous_const.add (continuous_id.smul continuous_const))
  · exact isClosed_eq (h.vel.comp (continuous_id.prodMk continuous_const)) continuous_const

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.Data.compatible
#print axioms Kasumi.FreeBoundary.Horizon.Match.gradient
#print axioms Kasumi.FreeBoundary.Horizon.Match.positive
#print axioms Kasumi.FreeBoundary.Horizon.Match.stored
#print axioms Kasumi.FreeBoundary.Horizon.Match.volume
#print axioms Kasumi.FreeBoundary.Horizon.closed_times
