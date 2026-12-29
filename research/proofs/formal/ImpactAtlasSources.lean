import ImpactAtlasVisible

/-! A unique decomposition will follow from disjoint clipping, including
when distinct graphs coincide on a set of positive parameter measure. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {p : Patch α} {V : α → Scalar} {F G : Edge α → ℝ}
    {φ : Scalar}

theorem volume_able {f : Scalar} (hf : Nice f) (hp : Nice φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) volume :=
  (hf.mul hp).integrable hc.mul_left

theorem bulk_split {l r : Patch α} (g : Graph)
    (hl : Every (fun a => Nice (V a)) l) (hr : Every (fun a => Nice (V a)) r)
    (hp : Nice φ) (hc : HasCompactSupport φ) :
    volumeTerm (bulk (.split g l r) V) φ =
      volumeTerm (bulk l V) ((side g (-1)).indicator φ) +
      volumeTerm (bulk r V) ((side g 1).indicator φ) := by
  unfold volumeTerm
  erw [←integral_add
    (volume_able (select_nice hl) (hp.restrict (side_open g _).measurableSet)
      (support_indicator hc _))
    (volume_able (select_nice hr) (hp.restrict (side_open g _).measurableSet)
      (support_indicator hc _))]
  apply integral_congr_ae
  filter_upwards [full g] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [bulk,select,h.le,side,h,not_lt.mpr h.le]
  simp [bulk,select,not_le.mpr h,side,h,not_lt.mpr h.le]

theorem decompose (hv : Every (fun a => Nice (V a)) p) (F : Edge α → ℝ)
    (hp : Nice φ) (hc : HasCompactSupport φ) :
    account V F p φ = volumeTerm (bulk p V) φ + surface p F φ := by
  induction p generalizing φ with
  | leaf a => rw [surface_leaf,add_zero]; rfl
  | split g l r hl hr =>
    rw [Every] at hv
    rw [account,splice,bulk_split g hv.1 hv.2 hp hc,surface_split,
      hl hv.1 (hp.restrict (side_open g _).measurableSet) (support_indicator hc _),
      hr hv.2 (hp.restrict (side_open g _).measurableSet) (support_indicator hc _)]
    ring

theorem surface_add (hf : RegularFaces F p) (hg : RegularFaces G p)
    (hp : Nice φ) (hc : HasCompactSupport φ) :
    surface p (fun e => F e + G e) φ = surface p F φ + surface p G φ := by
  induction p generalizing φ with
  | leaf a => simp [surface_leaf]
  | split g l r hl hr =>
    rw [RegularFaces] at hf hg
    simp only [surface_split]
    rw [hl hf.1 hg.1 (hp.restrict (side_open g _).measurableSet) (support_indicator hc _),
      hr hf.2.1 hg.2.1 (hp.restrict (side_open g _).measurableSet) (support_indicator hc _)]
    simp only [area,Function.comp_apply,add_mul]
    erw [integral_add (area_able g hf.2.2 hp hc) (area_able g hg.2.2 hp hc)]
    simp only [Function.comp_apply]
    ring

theorem regular_add (hf : RegularFaces F p) (hg : RegularFaces G p) :
    RegularFaces (fun e => F e + G e) p := by
  induction p with
  | leaf => trivial
  | split g l r hl hr =>
    rw [RegularFaces] at hf hg ⊢
    exact ⟨hl hf.1 hg.1,hr hf.2.1 hg.2.1,hf.2.2.add hg.2.2⟩

theorem surface_pos {A : Set X} (h : OnEdges (fun e => 0 ≤ F e) p A)
    (hs : Function.support φ ⊆ A) (hp : 0 ≤ φ) : 0 ≤ surface p F φ := by
  induction p generalizing A φ with
  | leaf => rw [surface_leaf]
  | split g l r hl hr =>
    rw [OnEdges] at h
    rw [surface_split]
    refine add_nonneg (add_nonneg
      (hl h.1 (inside hs) (Set.indicator_nonneg (fun x _ => hp x)))
      (hr h.2.1 (inside hs) (Set.indicator_nonneg (fun x _ => hp x)))) ?_
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2] with y hy
    by_cases he : face g y ∈ A
    · exact mul_nonneg (hy he) (hp _)
    simp only [if_outside hs he,mul_zero,Pi.zero_apply,le_rfl]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.volume_able
#print axioms Kasumi.Impact.Atlas.bulk_split
#print axioms Kasumi.Impact.Atlas.decompose
#print axioms Kasumi.Impact.Atlas.surface_add
#print axioms Kasumi.Impact.Atlas.regular_add
#print axioms Kasumi.Impact.Atlas.surface_pos
