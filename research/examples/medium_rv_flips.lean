import medium_rv_many_base

/-! Strict sign changes at finitely many positive times persist under pointwise
convergence. For continuous functions each open gap contains a distinct root. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
open Set Filter
open scoped Topology

def Flips (f : ℝ → ℝ) : ℕ → ℝ → Prop
  | 0, t => 0 < t
  | n+1, t => ∃ r, r < t ∧ Flips f n r ∧ f r * f t < 0

theorem flip_pos {f : ℝ → ℝ} {n : ℕ} {t : ℝ} (h : Flips f n t) : 0 < t := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    obtain ⟨r, hrt, hr, _⟩ := h
    exact (ih hr).trans hrt

theorem flip_roots {f : ℝ → ℝ} {n : ℕ} {t : ℝ} (hf : Continuous f) (h : Flips f n t) :
    ∃ P : Finset ℝ, P.card = n ∧ ∀ r ∈ P, r ∈ Ioo 0 t ∧ f r = 0 := by
  induction n generalizing t with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨r, hrt, hr, hs⟩ := h
    obtain ⟨P, hc, hp⟩ := ih hr
    have hz : (0 : ℝ) ∈ f '' Ioo r t := by
      rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact intermediate_value_Ioo' hrt.le hf.continuousOn ⟨hb, ha⟩
      · exact intermediate_value_Ioo hrt.le hf.continuousOn ⟨ha, hb⟩
    obtain ⟨z, hz, hzero⟩ := hz
    have hnew : z ∉ P := fun hmem => (not_lt_of_ge hz.1.le) (hp z hmem).1.2
    refine ⟨insert z P, by rw [Finset.card_insert_of_not_mem hnew, hc], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨⟨(flip_pos hr).trans hz.1, hz.2⟩, hzero⟩
    · obtain ⟨⟨h0, hxr⟩, he⟩ := hp x hx
      exact ⟨⟨h0, hxr.trans hrt⟩, he⟩

theorem flip_stable {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {n : ℕ} {t : ℝ} (h : Flips f n t)
    (hg : ∀ r : ℝ, Tendsto (fun s => g s r) atTop (𝓝 (f r))) :
    ∀ᶠ s : ℝ in atTop, Flips (g s) n t := by
  induction n generalizing t with
  | zero => exact Eventually.of_forall fun _ => show 0 < t from h
  | succ n ih =>
    obtain ⟨r, hrt, hr, hs⟩ := h
    filter_upwards [ih hr, ((hg r).mul (hg t)).eventually_lt_const hs] with s hprev hsign
    exact ⟨r, hrt, hprev, hsign⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.flip_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.flip_roots
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Parcels.flip_stable
