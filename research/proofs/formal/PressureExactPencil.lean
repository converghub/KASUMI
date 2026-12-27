import PressureExactRigidity

/-! A semidefinite affine pencil admitting a critical equality and a distinct specialization is flat throughout the parameter line. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork
variable {V : Type*}

def TracksMap (x : ℝ) (y : ℂ) (M : Vec V →ₗ[ℝ] Vec V) :=
  ∀ ⦃z u v⦄, Twins x y z u v → Twins x y (M z) (M u) (M v)

variable {x c d : ℝ} {y : ℂ} {r z u v : Vec V} {M D L : Vec V →ₗ[ℝ] Vec V}

theorem twins_pencil (hm : TracksMap x y M) (hd : TracksMap x y D)
    (hl : ∀ w, L w=M w+x • D w) (ht : Twins x y z u v) :
    Twins x y (L z) (L u+(y.re-x) • D u-y.im • D v)
      (L v+(y.re-x) • D v+y.im • D u) := by
  rw [hl z,hl u,hl v,
    show M u+x • D u+(y.re-x) • D u-y.im • D v =
      M u+(y.re • D u-y.im • D v) by module,
    show M v+x • D v+(y.re-x) • D v+y.im • D u =
      M v+(y.re • D v+y.im • D u) by module]
  exact twins_add (hm ht) (twins_parameter (hd ht))

theorem reach_pencil (hm : TracksMap x y M) (hd : TracksMap x y D)
    (hl : ∀ w, L w=M w+x • D w) (hz : Reach x y z) : Reach x y (L z) := by
  obtain ⟨u,v,ht⟩ := reach_twins hz
  exact twins_reach (twins_pencil hm hd hl ht)

theorem tracks_offset (hc : Tracks x y c c) (hd : Tracks x y d d) :
    Tracks x y (c-x*d) (pack (c-y.re*d) (-(y.im*d))) := by
  have hp := packed_mul (a:=y.re) (b:=y.im) tracks_parameter
    (show Tracks x y d (pack d 0) from hd)
  simp only [mul_zero,sub_zero,zero_add] at hp
  have he : Tracks x y (c-x*d) (pack (c-y.re*d) (0-y.im*d)) :=
    tracks_sub (show Tracks x y c (pack c 0) from hc) hp
  simpa only [zero_sub] using he

variable [Fintype V]
variable (h : Related x y) (hm : TracksMap x y M) (hd : TracksMap x y D)
    (hl : ∀ w, L w=M w+x • D w) (hr : Twins x y r r 0)
    (h₀ : Tracks x y c c) (h₁ : Tracks x y d d)
    (hc : Critical L D x c d r z)

include h hm hd hl hr h₀ h₁ hc

theorem transport (ht : Twins x y z u v) :
    Transported L D x c d y.re y.im r u v := by
  have he := twins_eq h (twins_pencil hm hd hl ht) hr hc.solved
  have hw := twins_dot ht hr
  simp only [map_zero,sub_zero,zero_add] at hw
  have hp := (twins_iff h hw (tracks_offset h₀ h₁)).mp hc.contact
  have hs := (twins_iff h (twins_dot ht (hd ht))
    (show Tracks x y d (pack d 0) from h₁)).mp hc.stationary
  exact ⟨he.1,he.2,hp.1,hp.2,hs.1,twins_real ht⟩

theorem flat_pencil (hy : y ≠ x) (hs : symmetricMap D) (hp : PositiveForm L)
    (hz : Reach x y z) : D z=0 ∧ d=0 ∧ ∀ t : ℝ, M z+t • D z=r := by
  obtain ⟨u,v,ht⟩ := reach_twins hz
  have hk := transport h hm hd hl hr h₀ h₁ hc ht
  obtain ⟨hu,hv⟩ := distinct_forces hp hs hc hk hy
  have he := twins_zero h (hd ht) hu hv
  have hw := hc.solved
  rw [hl,he,smul_zero,add_zero] at hw
  exact ⟨he,by rw [←hc.stationary,he,map_zero],fun t => by rw [he,smul_zero,add_zero,hw]⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.twins_pencil
#print axioms Kasumi.PressureExact.reach_pencil
#print axioms Kasumi.PressureExact.tracks_offset
#print axioms Kasumi.PressureExact.transport
#print axioms Kasumi.PressureExact.flat_pencil
