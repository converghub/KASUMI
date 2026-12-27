import PressureWorkEndpoint

/-! Quadratic movement under affine variation of mobility, storage and predictor. Two endpoint certificates suffice, with no gauge selection. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (k : Mesh V E) {b t : ℝ} (hb : b ∈ Domain) (ht : t ∈ Domain)
  (hs : SameLayout g k) {u v : Vec E} {z q : Vec V}
  (hz : Solves (interpolate g k hb) (convex b u v) z)
  (hq : Solves (interpolate g k ht) (convex t u v) q)

variable {c : ℝ} (hc : 0 ≤ c) (h₀ : c ≤ 1-t) (h₁ : c ≤ t)
include hs hz hq hc h₀ h₁

theorem quadratic_movement {x y : Vec V} (hx : Solves g u x) (hy : Solves k v y) :
    c*energy (interpolate g k ht) (q-z) ≤ (t-b)^2*(energy g (x-z)+energy k (y-z)) := by
  have h₁' := completed_test (z:=z) g hx (q-z) c (t-b)
  have h₂' := completed_test (z:=z) k hy (q-z) c (-(t-b))
  have h₃' := mul_le_mul_of_nonneg_left (portion g k ht hs h₀ h₁ (q-z)) hc
  have h₄' := congrArg (fun a => c*a) (displacement g k hb ht hs hz hq)
  dsimp only at h₄'
  linarith only [h₁',h₂',h₃',h₄']

theorem quadratic_certified {x y : Joint V E} (hx : Carries g u z x) (hy : Carries k v z y) :
    c*energy (interpolate g k ht) (q-z) ≤ (t-b)^2*(square g x+square k y) :=
  le_trans (quadratic_movement g k hb ht hs hz hq hc h₀ h₁ (solved g u 0) (solved k v 0))
    (mul_le_mul_of_nonneg_left (add_le_add (error_upper g hx (solved g u 0))
      (error_upper k hy (solved k v 0))) (sq_nonneg _))

omit hc h₀ h₁ in
theorem compact_movement :
    min (1-t) t*energy (interpolate g k ht) (q-z) ≤
      (t-b)^2*(energy g (solution g u 0-z)+energy k (solution k v 0-z)) :=
  quadratic_movement g k hb ht hs hz hq (le_min (sub_nonneg.mpr ht.2) ht.1)
    (min_le_left ..) (min_le_right ..) (solved ..) (solved ..)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.quadratic_movement
#print axioms Kasumi.PressureWork.quadratic_certified
#print axioms Kasumi.PressureWork.compact_movement
