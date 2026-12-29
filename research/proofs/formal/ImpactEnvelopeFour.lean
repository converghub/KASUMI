import ImpactEnvelopeExtrema

/-! Four sample sites preserving the entire spectrum of a compact catalogue. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {u : ℝ}


def DenseEnough (p : Plane) (f : Plane → ℝ) (S : Set Plane) (T : Finset Plane) :=
  (↑T : Set Plane) ⊆ S ∧ T.card ≤ 4 ∧ Spectrum p f S = Spectrum p f (↑T : Set Plane)

theorem shrink_spectrum {U : Set Plane} (h : U ⊆ S) :
    Spectrum p f S ⊆ Spectrum p f U := by
  rintro _ ⟨F,hF,he,rfl⟩
  exact ⟨F,hF,fun y hy => he _ (h hy),rfl⟩

theorem capture (hc : IsCompact S) (hf : Compatible cone f S)
    (hs : S ⊆ positive) (hp : p ∈ positive) (hn : p ∉ S) {T : Finset Plane}
    (ht : (↑T : Set Plane) ⊆ S) (h4 : T.card ≤ 4)
    {y : Plane} (hy : y ∈ T) (hm : ∀ x ∈ S, tangent f x p ≤ tangent f y p)
    (hu : ∀ a ∈ cuts p f S, ∃ b ∈ cuts p f (↑T : Set Plane), b ≤ a) :
    DenseEnough p f S T := by
  refine ⟨ht,h4,Set.Subset.antisymm (shrink_spectrum ht) ?_⟩
  rintro _ ⟨F,hF,he,rfl⟩
  obtain ⟨ha,hb⟩ := sampled_bounds positive_convex (ht.trans hs) hp
    (fun h => hn (ht h)) hF he
  apply (spectrum_iff hc hf hs hp hn).mpr
  refine ⟨fun x hx => (hm _ hx).trans_lt (ha y hy),upper_iff.mpr ?_⟩
  intro a h
  obtain ⟨b,hb',hle⟩ := hu a h
  exact (upper_iff.mp (direct_bound hb) _ hb').trans_le hle

theorem four (hc : IsCompact S) (hf : Compatible cone f S)
    (hs : S ⊆ positive) (hp : p ∈ positive) (hn : p ∉ S) :
    ∃ T : Finset Plane, DenseEnough p f S T := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅,by simp [DenseEnough]⟩
  obtain ⟨y,hy,hm⟩ := lower_source p hc hne hf
  rcases (cuts p f S).eq_empty_or_nonempty with he | he
  · exact ⟨{y},capture hc hf hs hp hn (by simpa) (by simp) (by simp) hm
      (fun _ ha => by rw [he] at ha; exact ha.elim)⟩
  obtain ⟨hl,hb⟩ := least_cut hc (compatible_cont hf) he
  obtain ⟨x,hx,w,hw,heq⟩ := hl
  let t := Finset.univ.image x
  let T := insert y t
  have inc (j : Fin 3) : x j ∈ (↑T : Set Plane) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have ht : (↑T : Set Plane) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hg
    · exact hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    exact hx j
  have h3 : t.card ≤ 3 :=
    (Finset.card_image_le).trans (by simp)
  refine ⟨T,capture hc hf hs hp hn ht
    ((Finset.card_insert_le y t).trans (by omega)) (Finset.mem_insert_self _ _) hm ?_⟩
  exact fun a ha => ⟨_, ⟨x,inc,w,hw,heq⟩,hb ha⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.shrink_spectrum
#print axioms Kasumi.Impact.Envelope.capture
#print axioms Kasumi.Impact.Envelope.four
