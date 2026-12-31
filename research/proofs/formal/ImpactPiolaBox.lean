import ImpactTracerRows

/-! Integral on the actual solid subset of the four-dimensional box.
The three wedges are disjoint up to volume zero. The compressed wedge
has zero initial width. Its common wave face cancels exactly. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory
open Solution (MassIntegral mass_right mass_append)

def waveLine (S : Stack) := path S.depth S.arrive S.solid.c

def mask (S : Stack) (C E : Current) (ψ : Scalar) : Scalar :=
  Entropy.across S.arrive (Entropy.beside (still S.depth) 0 (work ψ C))
    (Entropy.beside (aligned S) 0 (Entropy.beside (waveLine S) (work ψ E) (work ψ C)))

def boundary (a e : ℝ) (l r : Line) (C : Current) (ψ : Scalar) :=
  slice e (pos l e) (pos r e) (test ψ C) - slice a (pos l a) (pos r a) (test ψ C) +
    (face a e r (test ψ C) - face a e l (test ψ C)) + walls a e l r (test ψ C)

structure Free (C : Current) : Prop where
  smooth : ∀ k, ContDiff ℝ 1 (C k)
  div : ∀ z, divergence C z = 0

structure Transmission (S : Stack) (C E : Current) : Prop where
  rest : Free C
  moving : Free E
  wave : ∀ z, through E S.solid.c z = through C S.solid.c z

variable {a e : ℝ} {l m r : Line} {C E : Current} {ψ f g : Scalar} {u v : ℝ}

theorem cell_integral (ha : a ≤ e) (ho : Ordered a e l r) (hc : Free C)
    (hp : ContDiff ℝ 1 ψ) :
    MassIntegral a e l r (work ψ C) (boundary a e l r C ψ) := by
  refine ⟨ho,?_,Wedge.weak ha ho hc.smooth hc.div hp⟩
  have he : work ψ C = divergence (test ψ C) := by
    funext z
    rw [test_rate hc.smooth hp,hc.div,mul_zero,zero_add]
  rw [he]
  exact (divergence_cont (test_contDiff hc.smooth hp)).continuousOn.integrableOn_compact
    (region_compact ho)

theorem join_integral (p : MassIntegral a e l m f u) (q : MassIntegral a e m r g v) :
    MassIntegral a e l r (Entropy.beside m f g) (u+v) := by
  obtain ⟨hi,he⟩ := Partition.merge_space (k := Entropy.beside m f g) p.ordered q.ordered
    p.integrable q.integrable (fun _ => rfl)
  exact ⟨fun t ht => (p.ordered t ht).trans (q.ordered t ht),hi,
    he.trans (congrArg₂ (· + ·) p.integral q.integral)⟩

theorem split_face {t : ℝ} (ha : a ≤ t) (he : t ≤ e) (l : Line) (hc : Free C)
    (hp : ContDiff ℝ 1 ψ) :
    face a e l (test ψ C) = face a t l (test ψ C) + face t e l (test ψ C) := by
  have h := test_contDiff hc.smooth hp
  have hv : Continuous (through (test ψ C) l.s) :=
    (h 1).continuous.sub (continuous_const.mul (h 0).continuous)
  exact span_add ha he l hv

variable {S : Stack} (w : Window S)

def initial (C : Current) (ψ : Scalar) :=
  slice w.start S.depth w.right (test ψ C)

def terminal (C E : Current) (ψ : Scalar) :=
  slice w.finish (pos (aligned S) w.finish) (pos (waveLine S) w.finish) (test ψ E) +
  slice w.finish (pos (waveLine S) w.finish) w.right (test ψ C)

def transverse (C E : Current) (ψ : Scalar) :=
  walls w.start S.arrive (still S.depth) (still w.right) (test ψ C) +
  walls S.arrive w.finish (aligned S) (waveLine S) (test ψ E) +
  walls S.arrive w.finish (waveLine S) (still w.right) (test ψ C)

def rightEnd (C : Current) (ψ : Scalar) :=
  face w.start w.finish (still w.right) (test ψ C)

def leftEnd (C E : Current) (ψ : Scalar) :=
  face w.start S.arrive (still S.depth) (test ψ C) +
  face S.arrive w.finish (aligned S) (test ψ E)

def traces (C E : Current) (ψ : Scalar) :=
  terminal w C E ψ - initial w C ψ + (rightEnd w C ψ - leftEnd w C E ψ) +
    transverse w C E ψ

theorem cancel_wave (hc : Transmission S C E) (hp : ContDiff ℝ 1 ψ) :
    boundary w.start S.arrive (still S.depth) (still w.right) C ψ +
      (boundary S.arrive w.finish (aligned S) (waveLine S) E ψ +
       boundary S.arrive w.finish (waveLine S) (still w.right) C ψ) =
    traces w C E ψ := by
  have he : face S.arrive w.finish (waveLine S) (test ψ E) =
      face S.arrive w.finish (waveLine S) (test ψ C) :=
    face_test_congr (fun z _ => hc.wave z)
  have hf : pos (waveLine S) S.arrive = S.depth := path_start _ _ _
  have hl : pos (aligned S) S.arrive = S.depth := path_start _ _ _
  unfold traces terminal initial rightEnd leftEnd transverse boundary
  rw [he,split_face (w.early.trans S.time_pos).le w.late.le (still w.right) hc.rest hp]
  simp only [hf,hl,still_pos,slice_zero]
  ring

theorem mask_integral (h : S.Oriented) (hc : Transmission S C E) (hp : ContDiff ℝ 1 ψ) :
    MassIntegral w.start w.finish (still w.left) (still w.right) (mask S C E ψ)
      (traces w C E ψ) := by
  have ht := (w.early.trans S.time_pos).le
  have h₀ : Ordered w.start S.arrive (still w.left) (still S.depth) := by
    intro _ _
    rw [still_pos,still_pos]
    exact w.left_neg.le.trans S.deep.le
  have h₁ : Ordered w.start S.arrive (still S.depth) (still w.right) := by
    intro _ _
    rw [still_pos,still_pos]
    exact w.right_gt.le
  have h₂ : Ordered S.arrive w.finish (still w.left) (aligned S) := by
    intro t hy
    rw [still_pos,aligned,path_pos]
    exact (w.left_neg.le.trans S.deep.le).trans
      (le_add_of_nonneg_right (mul_nonneg S.speed_pos.le (sub_nonneg.mpr hy.1)))
  have h₃ : Ordered S.arrive w.finish (aligned S) (waveLine S) := paths_ordered h.le le_rfl
  rw [←cancel_wave w hc hp]
  exact mass_append (mass_right h₀ (cell_integral ht h₁ hc.rest hp))
    (mass_right h₂ (join_integral (cell_integral w.late.le h₃ hc.moving hp)
      (cell_integral w.late.le w.wave hc.rest hp))) ht w.late.le

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.cell_integral
#print axioms Kasumi.Impact.Piola.join_integral
#print axioms Kasumi.Impact.Piola.split_face
#print axioms Kasumi.Impact.Piola.cancel_wave
#print axioms Kasumi.Impact.Piola.mask_integral
