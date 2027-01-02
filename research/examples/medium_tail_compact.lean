import medium_tail_certificate

/-! Every system has a finite test space at any prescribed observation
tolerance. One may retain an arbitrary finite family of given vectors
exactly, and no countable basis of the ambient space is required. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def observations (S : System H) : Set H :=
  ((⋃ i, S.L.e i '' S.b.region) ∪
    (⋃ i, ⋃ j, (fun x => basis S.L x i j) '' S.b.region)) ∪
  (S.inlet.probe '' S.inlet.K ∪ (⋃ k, (S.ports k).probe '' (S.ports k).K))

theorem compact_observations (S : System H) : IsCompact (observations S) := by
  refine IsCompact.union (IsCompact.union ?_ ?_) (IsCompact.union ?_ ?_)
  · exact isCompact_iUnion fun i => S.b.compact.image (S.L.smooth i).continuous
  · exact isCompact_iUnion fun i => isCompact_iUnion fun j =>
      S.b.compact.image (smooth_basis S.L i j).continuous
  · exact S.inlet.compact.image S.inlet.smooth.continuous
  · exact isCompact_iUnion fun k => (S.ports k).compact.image (S.ports k).smooth.continuous

theorem blind_span {n : ℕ} {e : Fin n → H} {w : H} (hw : Blind e Finset.univ w)
    {v : H} (hv : v ∈ Submodule.span ℝ (range e)) : ⟪v,w⟫ = 0 := by
  have hs : Submodule.span ℝ (range e) ≤ (Submodule.span ℝ {w})ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hw i (Finset.mem_univ _))
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hv)

theorem finite_tests {A : Set H} (hA : IsCompact A) (keep : Finset H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → H), Orthonormal ℝ e ∧
      (↑keep : Set H) ⊆ Submodule.span ℝ (range e) ∧
      ∀ w, Blind e Finset.univ w → ∀ a ∈ A, |⟪a,w⟫| ≤ ε * ‖w‖ := by
  obtain ⟨F,_,hf,hc⟩ := hA.finite_cover_balls hε
  let V := Submodule.span ℝ ((↑keep : Set H) ∪ F)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (keep.finite_toSet.union hf)
  let b := stdOrthonormalBasis ℝ V
  let e := V.subtype ∘ b.toBasis
  have he : Orthonormal ℝ e := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have hs : Submodule.span ℝ (range e) = V := by
    unfold e
    rw [Set.range_comp, Submodule.span_image, b.toBasis.span_eq, Submodule.map_subtype_top]
  refine ⟨_,e,he,?_,?_⟩
  · rw [hs]
    exact fun _ h => Submodule.subset_span (Or.inl h)
  intro w hw a ha
  obtain ⟨f,hm,hb⟩ := mem_iUnion₂.mp (hc ha)
  have hm' : f ∈ Submodule.span ℝ (range e) := by
    rw [hs]
    exact Submodule.subset_span (Or.inr hm)
  have hd : ‖a-f‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hb).le
  have h := (abs_real_inner_le_norm (a-f) w).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rwa [inner_sub_left,blind_span hw hm',sub_zero] at h

theorem general_resolution (S : System H) (keep : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → H), Orthonormal ℝ e ∧
      (↑keep : Set H) ⊆ Submodule.span ℝ (range e) ∧ Resolution S e Finset.univ ε ε ε := by
  obtain ⟨n,e,he,hk,ha⟩ := finite_tests (compact_observations S) keep hε
  refine ⟨n,e,he,hk,?_,?_,?_,?_⟩
  · exact fun w hw x hx i => ha w hw _ (Or.inl (Or.inl (mem_iUnion.mpr
      ⟨i,mem_image_of_mem _ hx⟩)))
  · exact fun w hw x hx i j => ha w hw _ (Or.inl (Or.inr (mem_iUnion₂.mpr
      ⟨i,j,mem_image_of_mem _ hx⟩)))
  · exact fun w hw x hx => ha w hw _ (Or.inr (Or.inl (mem_image_of_mem _ hx)))
  · exact fun w hw k x hx => ha w hw _ (Or.inr (Or.inr (mem_iUnion.mpr
      ⟨k,mem_image_of_mem _ hx⟩)))

theorem uniform_test_tail [CompleteSpace H] (S : System H) (keep : Finset H)
    (M : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (n : ℕ) (e : Fin n → H), Orthonormal ℝ e ∧
      (↑keep : Set H) ⊆ Submodule.span ℝ (range e) ∧
      ∀ y d : State H, y ∈ valid S → d.2.1 ∈ Submodule.span ℝ (range e) →
        massSize S d.2.1 + stressSize S y.1 + portSize S y ≤ M →
        ‖omission e Finset.univ (residualVector S y d)‖ ≤ τ := by
  have hp : 0 < |M| + 1 := by positivity
  have hε := div_pos hτ hp
  obtain ⟨n,e,he,hk,hr⟩ := general_resolution S keep hε
  refine ⟨n,e,he,hk,fun y d hy hd hM => test_tail he hr hy
    (fun _ hw => blind_span hw hd) hτ.le ?_⟩
  rw [cost,← mul_add,← mul_add]
  exact (mul_le_mul_of_nonneg_left (hM.trans ((le_abs_self M).trans
    (le_add_of_nonneg_right zero_le_one))) hε.le).trans (div_mul_cancel₀ τ hp.ne').le

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.compact_observations
#print axioms Kasumi.FreeBoundary.Medium.Tail.blind_span
#print axioms Kasumi.FreeBoundary.Medium.Tail.finite_tests
#print axioms Kasumi.FreeBoundary.Medium.Tail.general_resolution
#print axioms Kasumi.FreeBoundary.Medium.Tail.uniform_test_tail
