import ImpactAtlasRestrict

/-! The two outer limits supply the jump. Earlier singular sources see only
open sides. In particular the rule never adds two jumps on a shared patch. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

def branch (g : Graph) (L R : Current) : Current :=
  fun k x => if level g x ≤ 0 then L k x else R k x

def splice (g : Graph) (L R : Source) (T : Vec → ℝ) : Source :=
  fun φ => L ((side g (-1)).indicator φ) + R ((side g 1).indicator φ) + area g T φ

theorem support_indicator {φ : Scalar} (h : HasCompactSupport φ) (A : Set X) :
    HasCompactSupport (A.indicator φ) :=
  h.mono (fun x hx e => hx (by simp [indicator_apply,e]))

theorem clip_source {S : Source} (h : Stable S) {A : Set X} (ha : MeasurableSet A) :
    Stable (fun φ => S (A.indicator φ)) := by
  intro g s φ hp hc
  have r := h g s (A.indicator φ) (hp.restrict ha) (support_indicator hc A)
  have b : A.indicator ((side g s).indicator φ) =
      (side g s).indicator (A.indicator φ) := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ side g s <;> simp [hx,hy]
  have e (n : ℕ) : A.indicator (cut g s n * φ) = cut g s n * A.indicator φ := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  simp only [e,b]
  exact r

variable (g : Graph) {L R : Current} {SL SR : Source} {l r : Vec → ℝ}

theorem branch_nice (hl : ∀ k, Nice (L k)) (hr : ∀ k, Nice (R k)) (k : Slot) :
    Nice (branch g L R k) :=
  Nice.choose (A := {x | level g x ≤ 0})
    (isClosed_le (level_smooth g).continuous continuous_const).measurableSet (hl k) (hr k)

theorem branch_work (hl : ∀ k, Nice (L k)) (hr : ∀ k, Nice (R k))
    {φ : Scalar} (hp : Test φ) :
    (∫ x, Wedge.work φ (branch g L R) x) =
    (∫ x, (side g (-1)).indicator (Wedge.work φ L) x) +
    (∫ x, (side g 1).indicator (Wedge.work φ R) x) := by
  rw [←integral_add ((work_integrable hl hp).indicator (side_open g _).measurableSet)
    ((work_integrable hr hp).indicator (side_open g _).measurableSet)]
  apply integral_congr_ae
  filter_upwards [full g] with x hx
  rcases lt_or_gt_of_ne hx with ht|ht
  · simp only [indicator_of_mem (show x ∈ side g (-1) by simpa [side] using ht),
      indicator_of_not_mem (show x ∉ side g 1 by simpa [side] using ht.le),
      Wedge.work,branch,ht.le,if_true,add_zero]
  simp only [indicator_of_not_mem (show x ∉ side g (-1) by simpa [side] using ht.le),
    indicator_of_mem (show x ∈ side g 1 by simpa [side] using ht),
    Wedge.work,branch,if_neg (not_le.mpr ht),zero_add]

theorem area_able (hl : Nice l) {φ : Scalar} (hp : Nice φ) (hc : HasCompactSupport φ) :
    Integrable (fun y => l y * φ (face g y)) volume :=
  (hl.mul (hp.comp (face_cont g))).integrable (face_support g hc).mul_left

theorem nice_sub {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f h : Y → ℝ} (hf : Nice f) (hh : Nice h) : Nice (fun x => f x - h x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    hf.add ((nice (continuous_const (y := (-1:ℝ)))).mul hh)

theorem glue (wl : Weak L SL) (wr : Weak R SR) (hl : Nice l) (hr : Nice r)
    (tl : Trace g (-1) (Wedge.work (level g) L) l)
    (tr : Trace g 1 (Wedge.work (level g) R) r) :
    Weak (branch g L R) (splice g SL SR (fun y => r y - l y)) := by
  refine ⟨branch_nice g wl.coeff wr.coeff,?_,?_⟩
  · intro p s φ hp hc
    exact ((clip_source wl.source (side_open g (-1)).measurableSet p s φ hp hc).add
      (clip_source wr.source (side_open g 1).measurableSet p s φ hp hc)).add
        (area_stable g (nice_sub hr hl) p s φ hp hc)
  intro φ hp
  have bl := restricted g (-1) L (.inr rfl) wl tl hp
  have br := restricted g 1 R (.inl rfl) wr tr hp
  have ha : area g (fun y => r y - l y) φ = area g r φ - area g l φ := by
    simp only [area,sub_mul]
    exact integral_sub (area_able g hr (nice hp.smooth.continuous) hp.cpt)
      (area_able g hl (nice hp.smooth.continuous) hp.cpt)
  rw [branch_work g wl.coeff wr.coeff hp,splice,ha]
  linarith only [bl,br]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.support_indicator
#print axioms Kasumi.Impact.Atlas.clip_source
#print axioms Kasumi.Impact.Atlas.branch_nice
#print axioms Kasumi.Impact.Atlas.branch_work
#print axioms Kasumi.Impact.Atlas.area_able
#print axioms Kasumi.Impact.Atlas.nice_sub
#print axioms Kasumi.Impact.Atlas.glue
