import ImpactGaugeTest

/-! Existence from one active pressure threshold. A pair of weak signs
suffices in either order. Other levels must be certified throughout the
bracket. A release lower test cannot in general use endpoint signs alone. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

variable {o : Shot} {L : Load} {t : Test} {tests : List Test} {x l r g : ℝ}

def spans (o : Shot) (t : Test) :=
  0 < t.x → t.x < o.d → t.above = true → o.Z^2 ≤ t.load.C + t.load.B*o.d

theorem spanning_test (hl : l ∈ o.allowed) (hr : r ∈ o.allowed) (hg : g ∈ Icc l r)
    (hs : spans o t) (h₁ : 0 ≤ score o t l) (h₂ : 0 ≤ score o t r) :
    0 ≤ score o t g := by
  rcases le_or_gt t.x 0 with h|hx
  · simpa only [score,if_pos h] using h₁
  simp only [score,if_neg (not_le.mpr hx)] at h₁ h₂ ⊢
  rcases le_or_gt o.d t.x with hd|hd
  · have h := clip_compress hd hl.1.le hg (L := t.load)
      (le_refl (margin o t.load t.x l)) (le_refl (margin o t.load t.x r))
    cases he : t.above
    · simp only [he,orient,Bool.false_eq_true,if_false,neg_nonneg] at h₂
      exact neg_nonneg.mpr (h.2.trans h₂)
    · rw [he] at h₁
      exact le_trans h₁ h.1
  cases he : t.above
  · simp only [he,orient,Bool.false_eq_true,if_false,neg_nonneg] at h₁ h₂
    exact neg_nonneg.mpr ((chord_upper hg
      (release_convex t.load hx hd.le hl.1.le hg hr.2.1) h₁ h₂).trans (max_le le_rfl le_rfl))
  · have hf := Shot.fits (allowed_between hl hr hg)
    have hb := (pressure_branch hf t.load).1.mpr (hs hx hd he)
    exact (pressure_ge_iff hf t.load hx).mp (hd.le.trans hb)

def brackets (o : Shot) (L : Load) (x l r : ℝ) :=
  (0 ≤ margin o L x l ∧ margin o L x r ≤ 0) ∨
  (0 ≤ margin o L x r ∧ margin o L x l ≤ 0)

theorem active_level (hx : 0 < x) (hl : l ∈ o.allowed) (hr : r ∈ o.allowed)
    (ho : l ≤ r) (hb : brackets o L x l r) :
    ∃ g ∈ Icc l r, margin o L x g = 0 := by
  have hc := (margin_continuous o L hx).mono (Icc_subset_Icc hl.1.le hr.2.1)
  rcases hb with h|h
  · exact intermediate_value_Icc' ho hc (show (0:ℝ) ∈ Icc _ _ from ⟨h.2,h.1⟩)
  · exact intermediate_value_Icc ho hc (show (0:ℝ) ∈ Icc _ _ from ⟨h.2,h.1⟩)

def Bracketed (o : Shot) (tests : List Test) (l r : ℝ) :=
  ∃ L x, 0 < x ∧ brackets o L x l r ∧
    ∀ t ∈ tests, (t.load = L ∧ t.x = x) ∨
      (spans o t ∧ 0 ≤ score o t l ∧ 0 ≤ score o t r)

theorem bracketed (hl : l ∈ o.allowed) (hr : r ∈ o.allowed) (ho : l ≤ r)
    (hb : Bracketed o tests l r) :
    ∃ g ∈ Icc l r, compatible o tests g := by
  obtain ⟨L,x,hx,hb,h⟩ := hb
  obtain ⟨g,hg,he⟩ := active_level hx hl hr ho hb
  refine ⟨g,hg,allowed_between hl hr hg,?_⟩
  intro t ht
  rcases h t ht with ⟨hL,hy⟩|⟨hs,h₁,h₂⟩
  · simp [score,orient,hL,hy,not_le.mpr hx,he]
  · exact spanning_test hl hr hg hs h₁ h₂

theorem bracket_material (hl : l ∈ o.allowed) (hr : r ∈ o.allowed) (ho : l ≤ r)
    (hb : Bracketed o tests l r) :
    ∃ a, Fits o a ∧ a.g.γ ∈ Icc l r ∧ ∀ t ∈ tests, meets o a t := by
  obtain ⟨g,hg,k⟩ := bracketed hl hr ho hb
  obtain ⟨a,ha,rfl,h⟩ := (compatible_iff o tests g).mp k
  exact ⟨a,ha,hg,h⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.spanning_test
#print axioms Kasumi.Impact.Gauge.active_level
#print axioms Kasumi.Impact.Gauge.bracketed
#print axioms Kasumi.Impact.Gauge.bracket_material
