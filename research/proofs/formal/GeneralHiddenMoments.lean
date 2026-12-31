import GeneralShear

/-! The sign pair of a cubic depends only on the squared shear rate.
These elementary closure lemmas keep sums over spatial axes intact. -/
noncomputable section
namespace Kasumi.General.Hidden
open Coupled Finset

def Line (f : ℝ → ℝ) := ∃ u v : ℝ, ∀ a, f a = u + a * v

def Quad (f : ℝ → ℝ) := ∃ u v w : ℝ, ∀ a, f a = u + a * v + a^2 * w

def PairedValue (f : ℝ → ℝ) := ∃ u v : ℝ, ∀ a, f a + f (-a) = u + a^2 * v

variable {f g : ℝ → ℝ}

theorem line_const (x : ℝ) : Line (fun _ => x) :=
  ⟨x, 0, fun a => by ring⟩

namespace Line

theorem quad (hf : Line f) : Quad f := by
  obtain ⟨u, v, h⟩ := hf
  exact ⟨u, v, 0, fun a => by simp only [h]; ring⟩

theorem mul (hf : Line f) (hg : Line g) : Quad (fun a => f a * g a) := by
  obtain ⟨u, v, h⟩ := hf
  obtain ⟨p, q, e⟩ := hg
  exact ⟨u*p, u*q + v*p, v*q, fun a => by simp only [h, e]; ring⟩

end Line

namespace Quad

theorem add (hf : Quad f) (hg : Quad g) : Quad (fun a => f a + g a) := by
  obtain ⟨u, v, w, h⟩ := hf
  obtain ⟨p, q, r, e⟩ := hg
  exact ⟨u+p, v+q, w+r, fun a => by simp only [h, e]; ring⟩

theorem sub (hf : Quad f) (hg : Quad g) : Quad (fun a => f a - g a) := by
  obtain ⟨u, v, w, h⟩ := hf
  obtain ⟨p, q, r, e⟩ := hg
  exact ⟨u-p, v-q, w-r, fun a => by simp only [h, e]; ring⟩

theorem mul_const (hf : Quad f) (c : ℝ) : Quad (fun a => f a * c) := by
  obtain ⟨u, v, w, h⟩ := hf
  exact ⟨u*c, v*c, w*c, fun a => by simp only [h]; ring⟩

end Quad

theorem quad_sum {J : Type*} [Fintype J] {F : ℝ → J → ℝ}
    (h : ∀ i, Quad (fun a => F a i)) : Quad (fun a => ∑ i, F a i) := by
  unfold Quad at *
  choose u v w d using h
  exact ⟨∑ i, u i, ∑ i, v i, ∑ i, w i,
    fun a => by simp only [d, sum_add_distrib, ← mul_sum]⟩

namespace Quad

theorem paired (hf : Quad f) : PairedValue f := by
  obtain ⟨u, v, w, h⟩ := hf
  exact ⟨2*u, 2*w, fun a => by simp only [h]; ring⟩

theorem product (hf : Quad f) (hg : Line g) : PairedValue (fun a => f a * g a) := by
  obtain ⟨u, v, w, h⟩ := hf
  obtain ⟨p, q, e⟩ := hg
  exact ⟨2*u*p, 2*(v*q + w*p), fun a => by simp only [h, e]; ring⟩

end Quad

namespace PairedValue

theorem add (hf : PairedValue f) (hg : PairedValue g) :
    PairedValue (fun a => f a + g a) := by
  obtain ⟨u, v, h⟩ := hf
  obtain ⟨p, q, e⟩ := hg
  refine ⟨u+p, v+q, fun a => ?_⟩
  rw [add_add_add_comm, h, e]
  ring

end PairedValue

theorem paired_sum {J : Type*} [Fintype J] {F : ℝ → J → ℝ}
    (h : ∀ i, PairedValue (fun a => F a i)) : PairedValue (fun a => ∑ i, F a i) := by
  unfold PairedValue at *
  choose u v d using h
  refine ⟨∑ i, u i, ∑ i, v i, fun a => ?_⟩
  rw [← sum_add_distrib]
  simp only [d, sum_add_distrib, ← mul_sum]

end Kasumi.General.Hidden
#print axioms Kasumi.General.Hidden.line_const
#print axioms Kasumi.General.Hidden.Line.quad
#print axioms Kasumi.General.Hidden.Line.mul
#print axioms Kasumi.General.Hidden.Quad.add
#print axioms Kasumi.General.Hidden.Quad.sub
#print axioms Kasumi.General.Hidden.Quad.mul_const
#print axioms Kasumi.General.Hidden.quad_sum
#print axioms Kasumi.General.Hidden.Quad.paired
#print axioms Kasumi.General.Hidden.Quad.product
#print axioms Kasumi.General.Hidden.PairedValue.add
#print axioms Kasumi.General.Hidden.paired_sum
