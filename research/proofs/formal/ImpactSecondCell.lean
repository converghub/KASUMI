import ImpactSecondTile

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Smoothness is used only at points of the closed physical chart.
In particular neither the reciprocal liquid temperature nor the solid
logarithm has to be smooth on all of space-time. -/

def cell (a e : ℝ) (l r : Line) (b : Bool) (C : Current) (f : Scalar) (q : Scalar → ℝ) :
    Tile where
  flux := C
  rate := f
  first := fun φ => slice a (pos l a) (pos r a) (test φ C)
  last := fun φ => slice e (pos l e) (pos r e) (test φ C)
  outer := exposed a e l r b C
  slip := q

def faceAt (a e : ℝ) (φ : Scalar) (L : Line) (C : Current) := face a e L (test φ C)

variable {φ : Scalar} {b : Bool} {a e : ℝ} {l r m : Line} {C D : Current}
  {f : Scalar} {q : Scalar → ℝ}

theorem face_off (h : ∀ z, through C m.s z = 0) : faceAt a e φ m C = 0 := by
  simp only [faceAt,face,through_test,h,mul_zero,integral_zero]

theorem face_match (h : ∀ z, through C m.s z = through D m.s z) :
    faceAt a e φ m C - faceAt a e φ m D = 0 :=
  sub_eq_zero.mpr (face_test_congr fun z _ => h z)

theorem transverse_off (a e : ℝ) (l r : Line) (b : Bool) (φ : Scalar)
    (h : ∀ z, C 2 z = 0) :
    sign b * side a e l r (test φ C) 2 (if b then 0 else 1) = 0 := by
  simp only [side,test,h,mul_zero,integral_zero]

theorem pull_regular (ho : Ordered a e l r)
    (h : ∀ z ∈ region a e l r, ∀ k, ContDiffAt ℝ 1 (C k) z) :
    Apex.Regular a e l r C (fun k => C k ∘ chart l r) := by
  have hc (z : X) (hz : z ∈ reference a e) (k : Slot) :
      ContDiffAt ℝ 1 (C k) (chart l r z) :=
    h _ (by rw [←chart_image ho]; exact ⟨z,hz,rfl⟩) k
  exact ⟨fun k z hz => (hc z hz k).comp z (Apex.chart_smooth l r).contDiffAt,
    fun _ _ _ => rfl,fun k z hz _ => (hc z hz k).differentiableAt le_rfl,
    Or.inr (fun _ _ _ => rfl)⟩

theorem cell_law (ha : a < e) (ho : Ordered a e l r)
    (hp : ContDiff ℝ 1 φ) (h : ∀ z ∈ region a e l r, ∀ k, ContDiffAt ℝ 1 (C k) z)
    (hd : ∀ z ∈ region a e l r, divergence C z = f z)
    (hf : ∀ z ∈ region a e l r, 0 ≤ f z)
    (hq : ∀ ψ, (∀ z, 0 ≤ ψ z) → 0 ≤ q ψ)
    (hj : sign b * side a e l r (test φ C) 2 (if b then 0 else 1) = q (φ ∘ lip b)) :
    Law φ b a e l r (cell a e l r b C f q) (faceAt a e φ l C) (faceAt a e φ r C) 0 := by
  have hc := pull_regular ho h
  refine ⟨ho,hc.work_integrable ho hp,?_,hf,hq,fun h => slice_off h _ _ _,
    fun h => slice_off h _ _ _,fun h => exposed_zero h _ _ _ _ _,?_⟩
  · refine Integrable.congr (hc.source_integrable ho hp) ?_
    filter_upwards [Apex.ae_region ho] with z hz
    exact congrArg (φ z * ·) (hd z hz.1)
  have eqn := Apex.weak_source ha ho hc (f := f) (fun z hz _ => hd z hz) hp
  rw [exposed_split a e l r b,hj] at eqn
  unfold supply
  simp only [cell,faceAt,add_zero]
  linear_combination eqn

theorem side_integral (h : ∀ z, C 2 (lip b z) = f z)
    (a e : ℝ) (l r : Line) (φ : Scalar) :
    side a e l r (test φ C) 2 (if b then 0 else 1) =
    ∫ p in footprint a e, width l r (p 0) *
      ((φ ∘ lip b) (chart l r ((2 : Slot).insertNth 1 p)) *
        f (chart l r ((2 : Slot).insertNth 1 p))) := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  let z := chart l r ((2 : Slot).insertNth 1 p)
  change width l r (p 0) * (φ (lip b z) * C 2 (lip b z)) =
    width l r (p 0) * (φ (lip b z) * f z)
  rw [h z]

theorem area_nonneg (ho : Ordered a e l r) {ψ : Scalar} (hp : ∀ z, 0 ≤ ψ z) :
    0 ≤ seamArea a e (fun _ => ψ) l r := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (footprint a e) from measurableSet_Icc)]
    with p h
  exact mul_nonneg (sub_nonneg.mpr (ho _ ((footprint_iff _).mp h).1)) (hp _)

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.face_off
#print axioms Kasumi.Impact.Film.Second.face_match
#print axioms Kasumi.Impact.Film.Second.transverse_off
#print axioms Kasumi.Impact.Film.Second.pull_regular
#print axioms Kasumi.Impact.Film.Second.cell_law
#print axioms Kasumi.Impact.Film.Second.side_integral
#print axioms Kasumi.Impact.Film.Second.area_nonneg
