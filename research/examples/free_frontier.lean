import free_launch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Ambient boundaries for arbitrary label sets under an injective regular
placement of a compact body. The extension may fold outside the body. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled Set Filter
open scoped Topology

theorem interior_of_regular {K S : Set Vec} {f : Vec → Vec} (hk : IsCompact K)
    (hs : S ⊆ K) (hf : ContDiff ℝ 1 f) (hd : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0)
    (hi : InjOn f K) {x : Vec} (hx : x ∈ K) :
    f x ∈ interior (f '' S) ↔ x ∈ interior S := by
  let A := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero (hd x hx)).toContinuousLinearEquiv
  have hd' : HasStrictFDerivAt f (A : Vec →L[ℝ] Vec) x := hf.hasStrictFDerivAt le_rfl
  let e := hd'.toPartialHomeomorph f
  have hx' : x ∈ e.source := hd'.mem_toPartialHomeomorph_source
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  constructor
  · intro hn
    have ho : f x ∈ (f '' (K \ e.source))ᶜ := by
      rintro ⟨y,⟨hy,hy'⟩,he⟩
      exact hy' ((hi hy hx he).symm ▸ hx')
    have hc := ((hk.diff e.open_source).image hf.continuous).isClosed.isOpen_compl.mem_nhds ho
    have hp := hf.continuous.continuousAt.preimage_mem_nhds (inter_mem hn hc)
    refine mem_of_superset (inter_mem (e.open_source.mem_nhds hx') hp) ?_
    rintro y ⟨hy,⟨⟨z,hz,he⟩,hn'⟩⟩
    have hz' : z ∈ e.source := by
      by_contra ha
      exact hn' ⟨z,⟨hs hz,ha⟩,he⟩
    exact (e.injOn hz' hy he) ▸ hz
  · intro hn
    rw [← hd'.map_nhds_eq_of_equiv]
    exact image_mem_map hn

theorem frontier_of_regular {K S : Set Vec} {f : Vec → Vec} (hk : IsCompact K)
    (hs : S ⊆ K) (hf : ContDiff ℝ 1 f) (hd : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0)
    (hi : InjOn f K) : frontier (f '' S) = f '' frontier S := by
  have ha := closure_minimal hs hk.isClosed
  have hc : closure (f '' S) = f '' closure S :=
    Subset.antisymm (closure_minimal (image_mono subset_closure)
      ((hk.of_isClosed_subset isClosed_closure ha).image hf.continuous).isClosed)
      (image_closure_subset_closure_image hf.continuous)
  rw [frontier,hc]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,mt (interior_of_regular hk hs hf hd hi (ha hx)).mpr hn⟩,rfl⟩
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,mt (interior_of_regular hk hs hf hd hi (ha hx)).mp hn⟩

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.interior_of_regular
#print axioms Kasumi.FreeBoundary.frontier_of_regular
