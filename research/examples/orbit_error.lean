import orbit_work

/-! A posteriori stability in the mechanical seminorm. Neither the
previous error nor the residual needs to be strictly positive. -/
noncomputable section
namespace Kasumi.Reaction.Orbit
open Finset Grid

variable {I R C : Type} [Fintype I] [Fintype R] {g : Grid I R}
  {s r p q : State I C} {w u : I → ℝ}

omit [Fintype I] in
theorem average (hv : p.v = reflect s.v w) (hu : q.v = reflect r.v u) (i : I) :
    2 * |(u-w) i| ≤ |s.v i-r.v i| + |p.v i-q.v i| := by
  have he : |s.v i-r.v i+(p.v i-q.v i)| = 2 * |(u-w) i| := by
    rw [show s.v i-r.v i+(p.v i-q.v i) = -2 * (u-w) i from by
      simp only [hv,hu,reflect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring,
      abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact he.symm.le.trans (abs_add_le _ _)

theorem midpoint (g : Grid I R) (hv : p.v = reflect s.v w)
    (hu : q.v = reflect r.v u) (i : I) :
    |w i-u i| ≤ (distance g s r + distance g p q) / (2 * Real.sqrt g.lower) := by
  rw [abs_sub_comm, div_mul_eq_div_div_swap]
  have he := (average hv hu i).trans (add_le_add (velocity g s r i) (velocity g p q i))
  rw [← add_div] at he
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [mul_comm]
  exact he

theorem midpoint_pair (g : Grid I R) (hv : p.v = reflect s.v w)
    (hu : q.v = reflect r.v u) {f F : I → ℝ} (hb : ∀ i, |f i| ≤ |F i|) :
    2 * (∑ i, f i * (u-w) i) ≤
      size F * ((distance g s r + distance g p q) / Real.sqrt g.lower) := by
  rw [add_div,mul_add]
  refine le_trans ?_ (add_le_add (pairing g s r F) (pairing g p q F))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hf : f i * (u-w) i ≤ |F i| * |(u-w) i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  rw [← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (average hv hu i) (abs_nonneg (F i)))
  linarith only [hf]

def spread (g : Grid I R) (A : R → ℝ) (i : I) :=
  ∑ j, |g.B j i| * A j

omit [Fintype I] in
theorem pull_error {f A : R → ℝ} (hb : ∀ j, |f j| ≤ A j) (i : I) :
    |g.pull f i| ≤ |spread g A i| := by
  refine le_trans ?_ (le_abs_self _)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _))

theorem cancel {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : y^2 - x^2 ≤ z * (x+y)) : y ≤ x+z := by
  rcases (add_nonneg hx hy).eq_or_lt with he|hp
  · linarith
  apply le_of_mul_le_mul_right _ hp
  linarith only [hb]

variable [Fintype C] (a : Coupling I R C) {h : ℝ} (θ : C → ℝ)

def defect (h : ℝ) (r : State I C) (θ : C → ℝ) (u : I → ℝ) (A : R → ℝ) :=
  (size ((a.hot θ).residual h r.x r.v u) + h * size (spread a.g A)) / Real.sqrt a.g.lower

theorem increment (hh : 0 < h)
    (hw : (a.hot s.temp).residual h s.x s.v w = 0)
    (hp : p.x = shift h s.x w) (hv : p.v = reflect s.v w)
    (hq : q.x = shift h r.x u) (hu : q.v = reflect r.v u)
    {A : R → ℝ} (hb : ∀ j, |remainder a h s r θ u j| ≤ A j) :
    distance a.g p q ≤ distance a.g s r + defect a h r θ u A := by
  have hd : 0 ≤ defect a h r θ u A :=
    div_nonneg (add_nonneg (size_nonneg _) (mul_nonneg hh.le (size_nonneg _)))
      (Real.sqrt_nonneg _)
  apply cancel (nonneg _ _ _) (nonneg _ _ _) hd
  refine (work a s r θ w u hh hw hp hv hq hu).trans ?_
  have hr := midpoint_pair a.g hv hu (f := (a.hot θ).residual h r.x r.v u)
    (F := (a.hot θ).residual h r.x r.v u) (fun _ => le_rfl)
  have he := midpoint_pair a.g hv hu (pull_error (g := a.g) hb)
  unfold defect
  simp only [div_eq_mul_inv] at hr he ⊢
  linarith only [hr,mul_le_mul_of_nonneg_left he hh.le]

end Kasumi.Reaction.Orbit
end
#print axioms Kasumi.Reaction.Orbit.average
#print axioms Kasumi.Reaction.Orbit.midpoint
#print axioms Kasumi.Reaction.Orbit.midpoint_pair
#print axioms Kasumi.Reaction.Orbit.pull_error
#print axioms Kasumi.Reaction.Orbit.cancel
#print axioms Kasumi.Reaction.Orbit.increment
