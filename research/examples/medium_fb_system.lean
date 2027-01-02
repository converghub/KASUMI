import medium_fb_certificate
import medium_fb_work

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) (u : Phase n) (β s : ℝ)

/-- One trajectory for the whole forward half-line. Stresses are
reconstructed in material coordinates for every time. -/
structure Evolution (x : ℝ → Phase n) : Prop where
  allTime : ∀ T : ℝ, 0 ≤ T → Path (flow S) (admissible n) u T x
  fields : ∀ t : ℝ, 0 ≤ t → Coupling S β s t x
  ledger : ∀ t : ℝ, 0 ≤ t →
    mechanical S β s t (x t) - mechanical S β s 0 u +
      (∫ r in (0:ℝ)..t, compression (x r)) +
      (warmed S x t t + spent S x t t + β*s^2*t) =
      ∫ r in (0:ℝ)..t, input S β s r (x r)

theorem coincidence {A B : ℝ} {x y : ℝ → Phase n}
    (hx : Path (flow S) (admissible n) u A x) (hy : Path (flow S) (admissible n) u B y)
    {t : ℝ} (ht : 0 ≤ t) (ha : t ≤ A) (hb : t ≤ B) : x t = y t := by
  have cut {C} {z : ℝ → Phase n} (hz : Path (flow S) (admissible n) u C z)
      (h : t ≤ C) : Path (flow S) (admissible n) u t z :=
    ⟨hz.1,fun r hr => hz.2 r ⟨hr.1,hr.2.trans h⟩⟩
  exact unique S (cut hx ha) (cut hy hb) (right_mem_Icc.mpr ht)

theorem forward (hu : u.1 = 0) (hi : u ∈ admissible n) (hb : 0 ≤ β) :
    ∃ x, Evolution S u β s x := by
  have hh (T : ℝ) := existence S hu hi (show 0 ≤ max 1 T from zero_le_one.trans (le_max_left _ _))
  choose y hy using hh
  let x := fun r => if r < 1 then y 1 r else y r r
  have agree {r a : ℝ} (h0 : 0 ≤ r) (hr : r ≤ max 1 a) : x r = y a r := by
    dsimp only [x]
    split_ifs with h
    · exact coincidence S u (hy 1) (hy a) h0 (h.le.trans (le_max_left _ _)) hr
    exact coincidence S u (hy r) (hy a) h0 (le_max_right _ _) hr
  have path (T : ℝ) : Path (flow S) (admissible n) u T x := by
    refine ⟨by simp only [x,zero_lt_one,if_true,(hy 1).1],?_⟩
    intro t ht
    by_cases ht' : t < 1
    · have ht1 := (hy 1).2 t ⟨ht.1,ht'.le.trans (le_max_left _ _)⟩
      rw [agree ht.1 (ht'.le.trans (le_max_left 1 (1:ℝ)))]
      refine ⟨ht1.1,ht1.2.congr_of_eventuallyEq ?_⟩
      filter_upwards [gt_mem_nhds ht'] with r hr using if_pos hr
    have hp : 0 < t := one_pos.trans_le (not_lt.mp ht')
    have h1 : t < max 1 (t+1) := (lt_add_one t).trans_le (le_max_right _ _)
    obtain ⟨hz,hd⟩ := (hy (t+1)).2 t ⟨hp.le,h1.le⟩
    rw [agree ht.1 h1.le]
    refine ⟨hz,hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds hp h1] with r hr using agree hr.1.le hr.2.le
  exact ⟨x,fun T _ => path T,fun t ht =>
    match_power S hu (path t) hb s (right_mem_Icc.mpr ht),
    fun t ht => work_identity S hu (path t) hb s (right_mem_Icc.mpr ht)⟩

theorem forward_unique {x y : ℝ → Phase n} (hx : Evolution S u β s x)
    (hy : Evolution S u β s y) : EqOn x y (Ici 0) :=
  fun t ht => unique S (hx.allTime t ht) (hy.allTime t ht) (right_mem_Icc.mpr ht)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.coincidence
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.forward
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.forward_unique
