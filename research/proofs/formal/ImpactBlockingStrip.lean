import ImpactBlockingChords

/-! A separating functional at the excluded vertical chord gives a single
affine decoder. Neither compactness of the reports nor continuity of the
competing decoder is assumed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {U : Set State} {B : ℝ}

theorem center (hn : U.Nonempty) (f : State → ℝ)
    (h : ∀ x ∈ U, ∀ y ∈ U, f x - f y ≤ 2*B) : ∃ c, ∀ x ∈ U, |f x - c| ≤ B := by
  let W := f '' U
  have hu (y : State) (hy : y ∈ U) : f y + 2*B ∈ upperBounds W := by
    rintro _ ⟨x,hx,rfl⟩
    linarith only [h x hx y hy]
  obtain ⟨z,hz⟩ := hn
  refine ⟨sSup W-B,fun x hx => abs_le.mpr ⟨?_,?_⟩⟩
  · have he := csSup_le (s := W) ⟨f x,mem_image_of_mem _ hx⟩ (hu x hx)
    linarith only [he]
  have he := le_csSup (s := W) ⟨_,hu z hz⟩ (mem_image_of_mem f hx)
  linarith only [he]

theorem vertical (f : State →L[ℝ] ℝ) (d : ℝ) : f (d,0) = d * f (1,0) := by
  rw [show ((d,0) : State) = d • ((1,0) : State) by simp, map_smul,smul_eq_mul]

theorem decompose (f : State →L[ℝ] ℝ) (x : State) :
    f x = x.1*f (1,0) + x.2.1*f (0,1,0) + x.2.2*f (0,0,1) := by
  have he : x.1 • ((1,0) : State) + x.2.1 • ((0,1,0) : State) +
      x.2.2 • ((0,0,1) : State) = x := by ext <;> simp
  simpa only [map_smul,map_add,smul_eq_mul] using congrArg f he.symm

theorem strip (hn : U.Nonempty) (ho : IsOpen U) (hc : Convex ℝ U) (hB : 0 ≤ B)
    (he : 2*B ∉ chords U) : ∃ g : Predictor, Error U (predict g) B := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (hc.sub hc) ho.sub_right
    (show ((2*B,0) : State) ∉ U-U from he)
  have h0 : (0 : State) ∈ U-U := zero_chord hn
  have hpos : 0 < f (1,0) := by
    have h := hf 0 h0
    rw [map_zero,vertical] at h
    exact pos_of_mul_pos_right h (by positivity)
  have h (x : State) (hx : x ∈ U) (y : State) (hy : y ∈ U) :
      f x / f (1,0) - f y / f (1,0) ≤ 2*B := by
    rw [← sub_div,div_le_iff₀ hpos,← map_sub,← vertical]
    exact (hf _ (Set.sub_mem_sub hx hy)).le
  obtain ⟨c,he⟩ := center hn (fun x => f x / f (1,0)) h
  refine ⟨⟨c,-f (0,1,0) / f (1,0),-f (0,0,1) / f (1,0)⟩,fun x hx => ?_⟩
  convert he x hx using 2
  simp only [predict]
  rw [decompose f x]
  field_simp
  ring

theorem least (hn : U.Nonempty) (ho : IsOpen U) (hc : Convex ℝ U)
    (hb : BddAbove (chords U)) : ∃ g : Predictor, Error U (predict g) (radius U) :=
  strip hn ho hc (positive hn ho hb).le (endpoint ho hb)

theorem minimax (hn : U.Nonempty) (ho : IsOpen U) (hc : Convex ℝ U)
    (hb : BddAbove (chords U)) : (∃ g, Error U g B) ↔ radius U ≤ B := by
  refine ⟨fun ⟨_,h⟩ => lower hn h,fun he => ?_⟩
  obtain ⟨g,hg⟩ := least hn ho hc hb
  exact ⟨_,fun x hx => (hg x hx).trans he⟩

theorem affine_iff (hn : U.Nonempty) (ho : IsOpen U) (hc : Convex ℝ U) :
    (∃ g, Error U g B) ↔ (∃ g : Predictor, Error U (predict g) B) := by
  refine ⟨?_,fun ⟨g,h⟩ => ⟨predict g,h⟩⟩
  rintro ⟨g,h⟩
  obtain ⟨x,hx⟩ := hn
  exact strip ⟨x,hx⟩ ho hc ((abs_nonneg _).trans (h x hx)) (excludes ho h)

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.center
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.vertical
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.decompose
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.strip
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.least
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.minimax
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.affine_iff
