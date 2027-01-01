import free_launch_time
import free_frontier

/-! Transfer of the local gradient test to the exact moving phase sets.
No global inverse outside the occupied compact set is assumed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Coasting
open Coupled hiding elastic
open Set MeasureTheory

variable {v : Vec → Vec} {b : Body} {c t T : ℝ}

theorem everywhere (hv : ContDiff ℝ 1 v) (h : Compatible v b c) (t : ℝ) :
    ∀ x ∈ b.region, (fderiv ℝ ((coast v).pos t) x).det = dilation c t ^ 3 := by
  have hf : ContDiff ℝ 1 ((coast v).pos t) := contDiff_id.add (hv.const_smul _)
  have hD : Continuous (fun x => (fderiv ℝ ((coast v).pos t) x).det) :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv le_rfl)
  have he : (fun x => (fderiv ℝ ((coast v).pos t) x).det) =ᵐ[b.vol]
      (fun _ => dilation c t ^ 3) := by
    filter_upwards [h.1] with x hx
    rw [Evolve.Solid.det_gradient]
    change jac ((coast v).F t x) = _
    rw [coast_gradient hv,spectrum_jac hx]
  exact fun _ hx => Measure.eqOn_of_ae_eq (s := b.region) (μ := volume)
    he hD.continuousOn continuousOn_const b.full hx

theorem geometry (hv : ContDiff ℝ 1 v) (hb : b.region.Nonempty) (hT : 0 < T)
    (h : Coasting v b c T) (ht : t ∈ Icc 0 T) {S : Set Vec} (hs : S ⊆ b.region) :
    frontier ((coast v).pos t '' S) = (coast v).pos t '' frontier S ∧
      (MeasurableSet S → volume ((coast v).pos t '' S) =
        ENNReal.ofReal (dilation c t ^ 3) * volume S) := by
  obtain ⟨hp,hk,_⟩ := (coasting_iff hv hb hT).mp h
  have hz := pow_pos (positive_before hp ht) 3
  have hd (x) (hx : x ∈ b.region) := everywhere hv hk t x hx
  have hf : ContDiff ℝ 1 ((coast v).pos t) := contDiff_id.add (hv.const_smul _)
  have hn (x) (hx : x ∈ b.region) : (fderiv ℝ ((coast v).pos t) x).det ≠ 0 := by
    rw [hd x hx]
    exact hz.ne'
  refine ⟨frontier_of_regular b.compact hs hf hn (h.2 t ht),?_⟩
  intro hm
  have hF : ∀ x ∈ S, HasFDerivWithinAt ((coast v).pos t)
      (fderiv ℝ ((coast v).pos t) x) S x :=
    fun x _ => (hf.differentiable le_rfl x).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hm hF
    ((h.2 t ht).mono hs),← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [hd x (hs hx),abs_of_pos hz]

theorem junction (hv : ContDiff ℝ 1 v) (hb : b.region.Nonempty) (hT : 0 < T)
    (h : Coasting v b c T) (ht : t ∈ Icc 0 T) {S U : Set Vec}
    (hs : S ⊆ b.region) (hu : U ⊆ b.region) :
    frontier ((coast v).pos t '' S) ∩ frontier ((coast v).pos t '' U) =
      (coast v).pos t '' (frontier S ∩ frontier U) := by
  rw [(h.geometry hv hb hT ht hs).1,(h.geometry hv hb hT ht hu).1]
  refine Subset.antisymm ?_ (image_inter_subset _ _ _)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
  have hi : y = x := h.2 t ht
    (closure_minimal hu b.compact.isClosed (frontier_subset_closure hy))
    (closure_minimal hs b.compact.isClosed (frontier_subset_closure hx)) he
  exact ⟨x,⟨hx,hi ▸ hy⟩,rfl⟩

end Kasumi.FreeBoundary.Coasting
end
#print axioms Kasumi.FreeBoundary.Coasting.everywhere
#print axioms Kasumi.FreeBoundary.Coasting.geometry
#print axioms Kasumi.FreeBoundary.Coasting.junction
