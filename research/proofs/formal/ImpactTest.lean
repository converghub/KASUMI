import ImpactRegion

/-! Arbitrary continuously differentiable tests supported in the open box.
The boundary terms in the finite-time formula disappear separately. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

variable {φ : Scalar}

namespace Row

theorem end_zero (S : Row) (j : Channel) {t : ℝ}
    (ht : ∀ z : X, z 0 = t → φ z = 0) : S.sectionAt j φ t = 0 := by
  induction S with
  | cell l r u =>
    have h (y : Vec) : φ ![t,pos l t+(pos r t-pos l t)*y 0,y 1,y 2] = 0 := ht _ rfl
    simp only [Row.sectionAt,Row.volume,slice,test,h,zero_mul,mul_zero,integral_zero]
  | join L R c q ihl ihr =>
    change L.sectionAt j φ t + R.sectionAt j φ t = 0
    rw [ihl,ihr,add_zero]

end Row

theorem end_face (C : Current) (a b t : ℝ) (h : ∀ z : X, z 1 = t → φ z = 0) :
    face a b (still t) (test φ C) = 0 := by
  have hz (y : Vec) : φ (location (still t) y) = 0 := h _ (still_pos _ _)
  simp only [face,through_test,hz,zero_mul,integral_zero]

variable {S : Stack} (w : Window S)

namespace Window

def inside (z : X) :=
  w.start < z 0 ∧ z 0 < w.finish ∧ w.left < z 1 ∧ z 1 < w.right ∧
    0 < z 2 ∧ z 2 < 1 ∧ 0 < z 3 ∧ z 3 < 1

def Supported (φ : Scalar) := ∀ z, ¬w.inside z → φ z = 0

theorem no_boundary (j : Channel) (h : w.Supported φ) :
    w.initialData j φ = 0 ∧ w.finalData j φ = 0 ∧ w.boundary j φ = 0 := by
  have hx : ∀ z : X, z 1 = w.left → φ z = 0 := fun z he =>
    h z (fun hz => hz.2.2.1.ne he.symm)
  have hy : ∀ z : X, z 1 = w.right → φ z = 0 := fun z he =>
    h z (fun hz => hz.2.2.2.1.ne he)
  have hw : Vanishes φ := by
    intro z hz
    apply h z
    rintro ⟨_,_,_,_,a,b,c,d⟩
    rcases hz with e|e|e|e
    · exact a.ne e.symm
    · exact b.ne e
    · exact c.ne e.symm
    exact d.ne e
  have e (A : Row) (a b : ℝ) (l : A.west = still w.left) (r : A.east = still w.right) :
      A.outward a b j φ = 0 := by
    rw [Row.outward,Row.left,Row.right,l,r,end_face _ _ _ _ hx,end_face _ _ _ _ hy,
      A.zero_wall _ _ _ hw,sub_zero,add_zero]
  obtain ⟨l₀,r₀,l₁,r₁,l₂,r₂⟩ := w.ends
  refine ⟨Row.end_zero _ _ (fun z he => h z (fun hz => hz.1.ne he.symm)),
    Row.end_zero _ _ (fun z he => h z (fun hz => hz.2.1.ne he)),?_⟩
  rw [boundary,each,e _ _ _ l₀ r₀,e _ _ _ l₁ r₁,e _ _ _ l₂ r₂,add_zero,add_zero]

def flux (j : Channel) : Current := fun k z => j.flow (w.field z) k z

theorem integral_work (h : S.Oriented) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (Wedge.work φ (w.flux j)) w.box volume ∧
    (∫ z in w.box, Wedge.work φ (w.flux j) z) = w.testing j φ :=
  w.integral (f := fun B => Wedge.work φ (j.flow B)) h
    (fun hh => (hh.integrable j hp).1)

def dilation : Scalar := fun z => reversible (w.field z) z

theorem integral_dilation (h : S.Oriented) (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (fun z => φ z*w.dilation z) w.box volume ∧
    (∫ z in w.box, φ z*w.dilation z) = w.each (fun R a b => R.compression a b φ) :=
  w.integral (f := fun B z => φ z * reversible B z) h
    (fun hh => (hh.integrable .caloric hp).2)

def surfaceWork (φ : Scalar) :=
  w.each fun R a b => R.surfaces (fun L c _ => span a b L φ * c)

theorem physical (h : S.Oriented) (j : Channel) (hp : ContDiff ℝ 1 φ)
    (hs : w.Supported φ) :
    (∫ z in w.box, ∑ k, w.flux j k z * dx k φ z) +
      j.weight * ((∫ z in w.box, φ z * w.dilation z) + w.surfaceWork φ + w.heat φ) = 0 := by
  have t := w.weak j φ h hp
  obtain ⟨h₀,h₁,hb⟩ := w.no_boundary j hs
  rw [h₀,h₁,hb,sub_zero,add_zero] at t
  change (∫ z in w.box, Wedge.work φ (w.flux j) z) + _ = _
  rw [(w.integral_work h j hp).2,(w.integral_dilation h hp).2]
  have e : w.each (fun R a b => R.compression a b φ) + w.surfaceWork φ = w.work φ := by
    unfold work surfaceWork each Row.reversible
    ring
  rw [e]
  exact t

end Window

end Kasumi.Impact
#print axioms Kasumi.Impact.Row.end_zero
#print axioms Kasumi.Impact.end_face
#print axioms Kasumi.Impact.Window.no_boundary
#print axioms Kasumi.Impact.Window.integral_work
#print axioms Kasumi.Impact.Window.integral_dilation
#print axioms Kasumi.Impact.Window.physical
