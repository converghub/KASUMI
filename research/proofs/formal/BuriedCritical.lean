import BuriedTight

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial
variable {N : ℕ} {xs ys : List ℝ} {R : Finset ℝ} {l u : ℝ}
variable (h : Tight N l u xs ys R)
include h

theorem values_at {z : ℝ} (hz : z ∈ R) :
    (prodP xs).eval z = 0 ∨ (prodP ys).eval z = 0 := by
  have he := congrArg (eval z) (distinct h).2
  have hr : (radical R).eval z = 0 := (dvd_iff_isRoot.mp (contains R hz))
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.size.ne'
  simpa only [eval_mul,eval_C,hr,zero_mul,mul_eq_zero,hn,false_or] using he.symm

theorem on_level {d z : ℝ} (hd : prodP xs-prodP ys = C d) (hz : z ∈ R) :
    (prodP xs).eval z = 0 ∨ (prodP xs).eval z = d := by
  refine (values_at h hz).imp id fun he => ?_
  have hh := congrArg (eval z) hd
  rwa [eval_sub,he,sub_zero,eval_C] at hh

theorem stationary_in {z : ℝ} (hz : eval z (derivative (prodP xs)) = 0) : z ∈ R := by
  have he := congrArg (eval z) (distinct h).2
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.size.ne'
  rw [eval_mul,hz,mul_zero,eval_mul,eval_C,eval_mul,eq_comm,mul_eq_zero,or_iff_right hn,
    mul_eq_zero,prod_origin,prod_origin] at he
  rcases he with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact h.over p hp
  exact h.under p hp

theorem critical_between {v w : ℝ} (hv : v < w)
    (he : eval v (prodP xs) = eval w (prodP xs)) :
    ∃ z ∈ Ioo v w, z ∈ R ∧ eval z (derivative (prodP xs)) = 0 := by
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_zero hv (prodP xs).continuous.continuousOn he
  rw [Polynomial.deriv] at hd
  exact ⟨z,hz,stationary_in h hd,hd⟩

theorem three_levels {v w z : ℝ} (hv : v ∈ R) (hw : w ∈ R) (hz : z ∈ R)
    (h₁ : v < z) (h₂ : z < w) :
    ∃ u ∈ Ioo v w, u ∈ R ∧ eval u (derivative (prodP xs)) = 0 := by
  obtain ⟨d,hd,_⟩ := h.apart
  by_cases hx : eval v (prodP xs) = eval w (prodP xs)
  · exact critical_between h (h₁.trans h₂) hx
  have he : eval v (prodP xs) = eval z (prodP xs) ∨ eval z (prodP xs) = eval w (prodP xs) := by
    rcases on_level h hd hv with h₃|h₃ <;> rcases on_level h hd hw with h₄|h₄ <;>
      rcases on_level h hd hz with h₅|h₅ <;> aesop
  rcases he with he|he
  · obtain ⟨u,hu,hx⟩ := critical_between h h₁ he
    exact ⟨u,⟨hu.1,hu.2.trans h₂⟩,hx⟩
  obtain ⟨u,hu,hx⟩ := critical_between h h₂ he
  exact ⟨u,⟨h₁.trans hu.1,hu.2⟩,hx⟩

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.values_at
#print axioms Kasumi.Buried.Extremal.on_level
#print axioms Kasumi.Buried.Extremal.stationary_in
#print axioms Kasumi.Buried.Extremal.critical_between
#print axioms Kasumi.Buried.Extremal.three_levels
