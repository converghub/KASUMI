import ImpactBlockingDirection

/-! Which scalar linear instruments retain all the information of both prices?
A decoder is an arbitrary function, even when its input has only one coordinate.
The answer here is exactly the line spanned by the coefficients (−4,5). -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Two
open Quadratic Set Receipt

def scalar (a b : ℝ) (s : Quote) : ℝ := a*s.1 + b*s.2

theorem kernel (a b u v : ℝ) (g : ℝ → ℝ)
    (hg : HeatRisk 1 0 0 A l r (g ∘ scalar a b) (49/8)) (h : a*u+b*v = 0) :
    -4*u + 5*v = 0 := by
  have he : (fun x => (g ∘ scalar a b) (5+x*u,1/2+x*v)) =
      fun _ : ℝ => g (scalar a b worst) := by
    funext x
    simp only [scalar,Function.comp_apply,worst]
    congr 1
    linear_combination x*h
  have hd := fixed_slope (a := u) (b := v) (c := 0) hg
    (by rw [he]; exact hasDerivAt_const _ _)
  linarith

theorem scalar_iff (a b : ℝ) :
    (∃ g : ℝ → ℝ, HeatRisk 1 0 0 A l r (g ∘ scalar a b) (49/8)) ↔
    a ≠ 0 ∧ 5*a + 4*b = 0 := by
  constructor
  · rintro ⟨g,hg⟩
    constructor
    · rintro rfl
      have hn := kernel 0 b 1 0 g hg (by ring)
      norm_num at hn
    have hn := kernel a b b (-a) g hg (by ring)
    linarith
  rintro ⟨ha,hb⟩
  let g := fun y : ℝ => (85-4*y/a)/2
  have he : g ∘ scalar a b = optimal := by
    funext s
    simp only [g,scalar,Function.comp_apply,optimal]
    field_simp
    rw [show b = -5*a/4 by linarith]
    ring
  exact ⟨g,he.symm ▸ full_minimax.1⟩

theorem slope_affine (g : Predictor) (a b : ℝ) :
    HasDerivAt (fun x => predict g (5+x*a,1/2+x*b)) (g.pressure*a+g.temperature*b) 0 := by
  have h (z w : ℝ) : HasDerivAt (fun x => z+x*w) w 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add z)
  exact (((h 5 a).const_mul g.pressure).const_add g.offset).add
    ((h (1/2) b).const_mul g.temperature)

theorem unique_affine (g : Predictor) :
    HeatRisk 1 0 0 A l r (predict g) (49/8) ↔ g = ⟨85/2,-2,5/2⟩ := by
  constructor
  · intro hg
    have hp := fixed_slope hg (slope_affine g 1 0)
    have ht := fixed_slope hg (slope_affine g 0 1)
    have hv := fixed_value hg
    rcases g with ⟨c,a,b⟩
    simp only [predict,worst] at hp ht hv
    congr 1 <;> linarith
  rintro rfl
  have he : predict ⟨85/2,-2,5/2⟩ = optimal := by
    funext s
    simp only [predict,optimal]
    ring
  rw [he]
  exact full_minimax.1

end Kasumi.Impact.Envelope.Blocking.Two
#print axioms Kasumi.Impact.Envelope.Blocking.Two.kernel
#print axioms Kasumi.Impact.Envelope.Blocking.Two.scalar_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Two.slope_affine
#print axioms Kasumi.Impact.Envelope.Blocking.Two.unique_affine
