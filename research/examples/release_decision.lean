import release_guarantee
import release_loss

/-! A measurement can decide between the two patterns without resolving
the intermediate stretch. The five-channel estimate below assumes only
that the five totals add to the mechanical loss. It imposes no allocation. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

theorem surface_split {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    observe (split y hy) ∈ Icc (-0.5289680593) (-0.5289670634) := by
  have h : split y hy ≤ split 0.601 (by norm_num) := hy.2
  refine ⟨extremes.1.1.trans (observable.monotone (endpoints_order _).1),
    (observable.monotone h).trans ?_⟩
  rw [observe,material_surface _ (by norm_num)]
  exact surface_box.2.2

theorem decide_surface {b : Branch} {u ε : ℝ} (hε : ε ≤ 0.0000085)
    (hb : |u-observe b| ≤ ε) : b = direct ↔ -0.5289585 < u := by
  constructor
  · rintro rfl
    linarith only [extremes.2.1,(abs_le.mp hb).1,hε]
  · intro h
    rcases b.property with h'|h'
    · exact Subtype.ext h'
    · have he : observe b ≤ -0.5289670634 := (surface_split h').2
      linarith only [h,he,(abs_le.mp hb).2,hε]

theorem heat_uncertainty {y : ℝ} (hy : y ∈ Icc 0.6 0.601) (q : ℝ) :
    0.003 < max |q-thinHeat direct| |q-thinHeat (split y hy)| :=
  lt_of_lt_of_le (by linarith only [thin_drop hy]) (two_values q)

/-- Components may stand for shock, drag, fluid, solid and slip heating.
The instantaneous thin-layer balance contains only their sum. -/
theorem component_uncertainty {y : ℝ} (hy : y ∈ Icc 0.6 0.601)
    (A B q : Fin 5 → ℝ) (ha : ∑ i, A i = thinHeat direct)
    (hb : ∑ i, B i = thinHeat (split y hy)) :
    ∃ i, 0.0006 < max |q i-A i| |q i-B i| := by
  apply by_contradiction
  intro hn
  have h (i : Fin 5) : A i - B i ≤ 0.0012 := by
    have hh := le_of_not_gt (fun h => hn ⟨i,h⟩)
    linarith only [(two_values (l := B i) (h := A i) (q i)).trans hh]
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,ha,hb] at hi
  norm_num at hi
  linarith only [hi,thin_drop hy]

/-- Without constitutive information a total and nonnegativity allow
distinct allocations even for a fixed branch. -/
def put (i : Fin 5) (H : ℝ) (j : Fin 5) := if i = j then H else 0

theorem allocation_obstruction (b : Branch) (q : Fin 5 → ℝ) (h : 0 < thinHeat b) :
    ∃ a : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = thinHeat b ∧
      thinHeat b / 2 ≤ |q 0 - a 0| := by
  have hn (i j : Fin 5) : 0 ≤ put i (thinHeat b) j := by
    unfold put
    split <;> first | exact h.le | exact le_rfl
  have he (i : Fin 5) : (∑ j, put i (thinHeat b) j) = thinHeat b := by simp [put]
  rcases le_max_iff.mp (two_values (l := 0) (h := thinHeat b) (q 0)) with hh|hh
  · exact ⟨_,hn 0,he 0,by simpa [put] using hh⟩
  · exact ⟨_,hn 1,he 1,by simpa [put] using hh⟩

theorem thin_positive (b : Branch) : 0 < thinHeat b := by
  have hn {fs : List Front} (hf : ∀ f ∈ fs, Fits f) : 0 ≤ heatRate fs := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp hx
    exact (hf f hm).entropy
  have hh := (arrival b).1
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith only [hh.1]) (hn (compatible b edge)))
    (mul_pos (by linarith only [hh.2]) (add_pos_of_pos_of_nonneg
      (gas_output b).1 (hn (solid_valid b))))

end Kasumi.Release
end
#print axioms Kasumi.Release.surface_split
#print axioms Kasumi.Release.decide_surface
#print axioms Kasumi.Release.heat_uncertainty
#print axioms Kasumi.Release.component_uncertainty
#print axioms Kasumi.Release.allocation_obstruction
#print axioms Kasumi.Release.thin_positive
