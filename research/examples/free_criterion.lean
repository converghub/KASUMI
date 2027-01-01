import free_sufficient
import free_spectrum
import free_transfer
import free_necessity

/-! Exactly which C¹ initial velocities solve the pressure-loaded
equations on straight particle paths? The answer is local in the
velocity gradient. Non-intersection of particles is a separate test. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory
open scoped Topology

variable {v : Vec → Vec} {b : Body} {c T : ℝ}

theorem compatible_necessary {m : Motion} (hv : ContDiff ℝ 1 v) (hT : 0 < T)
    (hp : 0 < dilation c T) (h : m.Balance b c T 0)
    (hs : ∀ x ∈ b.region, m.pos 0 x = x)
    (hu : ∀ s ∈ Icc 0 T, EqOn (m.vel s) v b.region) : Compatible v b c := by
  have hf (t) (ht : t ∈ Icc 0 T) :=
    Motion.no_transfer h (fun _ => positive_before hp) hs
      (fun _ hk => (Motion.coast_transfer h hs hu hk (positive_before hp hk)).le) ht
  have hg (t) (ht : t ∈ Icc 0 T) : m.F t =ᵐ[b.vol] (coast v).F t :=
    Motion.match_gradient (h.regular t ht) (Motion.straight_position h hs hu ht)
      (differentiable_id.add ((hv.differentiable le_rfl).const_smul _))
  have hj (t) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂b.vol, jac (eye + t • spatial v x) = dilation c t ^ 3 := by
    filter_upwards [(hf t ht).1,hg t ht] with x hx he
    rw [Motion.J,he,coast_gradient hv] at hx
    exact hx
  have hi := right_mem_Icc.mpr hT.le
  have ha : ∀ᵐ x ∂b.vol, Spectrum (spatial v x) c := by
    filter_upwards [hj T hi,hj (T/2) ⟨by linarith,by linarith⟩,
      hj (T/3) ⟨by linarith,by linarith⟩] with x hx hy hz using spectrum_three hT hx hy hz
  have hb : ∀ᵐ x ∂b.shear, Spectrum (spatial v x) c := by
    rw [ae_iff,Body.shear,Measure.smul_apply]
    rw [nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_le_self _) (ae_iff.mp ha).le),smul_zero]
  refine ⟨ha,?_⟩
  have hd : m.F T =ᵐ[b.shear] (coast v).F T := by
    rw [Filter.EventuallyEq,ae_iff,Body.shear,Measure.smul_apply]
    rw [nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_le_self _) (ae_iff.mp (hg T hi)).le),
      smul_zero]
  filter_upwards [hb,(hf T hi).2,hd] with x hx he hm
  rw [Motion.strain,hm,coast_gradient hv] at he
  have ht : trace (eye + T • spatial v x) = 3 * dilation c T := by
    have hu := hx.1
    simp [trace,eye,Fin.sum_univ_three,dilation] at hu ⊢
    linarith only [congrArg (T * ·) hu]
  have hz := Drift.no_shear he (spectrum_jac hx T) ht
  rw [dilation,add_smul,one_smul,mul_comm c T,mul_smul] at hz
  exact (smul_right_inj hT.ne').mp (add_left_cancel hz)

theorem initial_window (c : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∀ s ∈ Icc 0 u, 0 < dilation c s := by
  have h : {s | 0 < dilation c s} ∈ 𝓝 (0:ℝ) :=
    (dilation_rate c 0).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 0 < dilation c 0 by simp [dilation]))
  exact mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)

theorem coast_iff (hv : ContDiff ℝ 1 v) (hb : b.region.Nonempty) (hT : 0 < T) :
    (coast v).Balance b c T 0 ↔ 0 < dilation c T ∧ Compatible v b c := by
  constructor
  · intro h
    obtain ⟨u,hu,hw⟩ := initial_window c
    have hs (t) (ht : t ∈ Icc 0 (min T u)) : t ∈ Icc 0 T :=
      ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
    have hk : (coast v).Balance b c (min T u) 0 :=
      ⟨fun s hm => h.regular s (hs _ hm),fun s hm => h.mass s (hs _ hm),
        fun s hm => h.momentum s (hs _ hm),fun s hm => h.energy s (hs _ hm)⟩
    have he := compatible_necessary hv (lt_min hT hu)
      (hw _ ⟨(lt_min hT hu).le,min_le_right _ _⟩) hk (fun x _ => by simp [coast]) (fun _ _ _ _ => rfl)
    refine ⟨?_,he⟩
    have hr := h.regular T (right_mem_Icc.mpr hT.le)
    by_contra! hn
    have bad : (fun _ : Vec => (0:ℝ)) =ᵐ[b.vol] (fun _ => 1) := by
      filter_upwards [hr.orientation,he.1] with x hx ha
      rw [Motion.J,coast_gradient hv,spectrum_jac ha] at hx
      rw [pow_succ] at hx
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn) hx).elim
    obtain ⟨x,hx⟩ := hb
    exact zero_ne_one (Measure.eqOn_of_ae_eq (μ := volume) (s := b.region)
      bad continuousOn_const continuousOn_const b.full hx)
  · rintro ⟨hp,ha,hs⟩
    refine coast_sufficient hv (fun _ => positive_before hp) ?_ hs
    intro t
    filter_upwards [ha] with _ hx using spectrum_jac hx t

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.compatible_necessary
#print axioms Kasumi.FreeBoundary.initial_window
#print axioms Kasumi.FreeBoundary.coast_iff
