import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Connected.Clopen

/-! A local homeomorphism equal to the identity off a compact set has
a singleton fibre far away. Closedness and local injectivity prevent new
sheets from appearing near that fibre. Openness prevents merging. -/
namespace Kasumi.FreeBoundary.Medium.Global
open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X} {K : Set X}

theorem closed_of_fixed_exterior (hf : Continuous f) (hk : IsCompact K)
    (he : EqOn f id Kᶜ) : IsClosedMap f := by
  have hfix := he.closure hf continuous_id
  rw [closure_compl] at hfix
  intro S hS
  have h : f '' S = f '' (S ∩ K) ∪ (S ∩ (interior K)ᶜ) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      by_cases h : x ∈ K
      · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
      · rw [he h]
        exact Or.inr ⟨hx,fun hi => h (interior_subset hi)⟩
    · exact union_subset (image_mono inter_subset_left)
        (fun x hx => ⟨x,hx.1,hfix hx.2⟩)
  rw [h]
  exact ((hk.inter_left hS).image hf).isClosed.union (hS.inter isOpen_interior.isClosed_compl)

/-- Singleton fibres form a clopen part of the source. -/
theorem singleton_fibres_clopen (hf : IsLocalHomeomorph f) (hc : IsClosedMap f) :
    IsClopen {x | ∀ z, f z = f x → z = x} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    change ¬ ∀ z, f z = f x → z = x at hx
    push_neg at hx
    obtain ⟨z,he,hne⟩ := hx
    obtain ⟨U,V,hu,hv,hz,hx,hd⟩ := t2_separation hne
    refine ⟨V ∩ f ⁻¹' (f '' U),?_,hv.inter ((hf.isOpenMap _ hu).preimage hf.continuous),
      hx,⟨z,hz,he⟩⟩
    rintro y ⟨hy,w,hw,he'⟩ h
    exact disjoint_left.mp hd hw ((h w he').symm ▸ hy)
  · apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨U,hu,hxU,hi⟩ := hf.isLocallyInjective x
    refine ⟨U ∩ f ⁻¹' (f '' Uᶜ)ᶜ,?_,
      hu.inter ((hc _ hu.isClosed_compl).isOpen_compl.preimage hf.continuous),hxU,?_⟩
    · rintro y ⟨hy,hy'⟩ z he
      have hz : z ∈ U := by
        by_contra hn
        exact hy' ⟨z,hn,he⟩
      exact hi hz hy he
    · rintro ⟨z,hz,he⟩
      exact hz ((hx z he).symm ▸ hxU)

theorem bijective_of_fixed_exterior [NoncompactSpace X] [PreconnectedSpace X]
    (hf : IsLocalHomeomorph f) (hk : IsCompact K) (he : EqOn f id Kᶜ) :
    Function.Bijective f := by
  have hc := closed_of_fixed_exterior hf.continuous hk he
  obtain ⟨x,hx⟩ := nonempty_compl.mpr (hk.union (hk.image hf.continuous)).ne_univ
  have hfix : f x = x := he (fun h => hx (Or.inl h))
  have hone : ∀ z, f z = f x → z = x := by
    intro z hz
    rw [hfix] at hz
    have ho : z ∉ K := fun h => hx (Or.inr ⟨z,h,hz⟩)
    exact (he ho).symm.trans hz
  have hall := (singleton_fibres_clopen hf hc).eq_univ ⟨x,hone⟩
  have hr : IsClopen (range f) := ⟨hc.isClosed_range,hf.isOpenMap.isOpen_range⟩
  refine ⟨?_,range_eq_univ.mp (hr.eq_univ ⟨f x,x,rfl⟩)⟩
  intro y z hyz
  have hz : z ∈ {w | ∀ v, f v = f w → v = w} := hall.symm ▸ mem_univ z
  exact hz y hyz

end Kasumi.FreeBoundary.Medium.Global
#print axioms Kasumi.FreeBoundary.Medium.Global.closed_of_fixed_exterior
#print axioms Kasumi.FreeBoundary.Medium.Global.singleton_fibres_clopen
#print axioms Kasumi.FreeBoundary.Medium.Global.bijective_of_fixed_exterior
