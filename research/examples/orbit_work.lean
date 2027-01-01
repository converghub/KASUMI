import orbit_distance

/-! Subtract the two midpoint equations *before* taking absolute values.
The linear stiffness telescopes. The inlet, the actual viscous force and
the secant at fixed starting strain all have the dissipative sign. -/
noncomputable section
namespace Kasumi.Reaction.Orbit
open Finset Grid

variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
  (a : Coupling I R C) {h : ℝ} (s r : State I C) (θ : C → ℝ) (w u : I → ℝ)

theorem row_work (l : Law) (hh : 0 < h) (x y z v f : ℝ) :
    l.k * ((x+h*z)-(y+h*v))^2 - l.k * (x-y)^2 ≤
      2*h*(f-l.force h x z)*(v-z) +
      2*h*(l.force h x v-f-l.k*(x-y))*(v-z) := by
  let b : Law := { l with k := 0, spring := le_rfl }
  have hp : 0 ≤ (b.force h x v-b.force h x z)*(v-z) := by
    rcases le_total z v with e|e
    · exact mul_nonneg (sub_nonneg.mpr (b.force_mono hh x e)) (sub_nonneg.mpr e)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (b.force_mono hh x e))
        (sub_nonpos.mpr e)
  have hb (t : ℝ) : b.force h x t = l.force h x t - l.k * (x+(x+h*t))/2 := by
    simp only [b,Law.force,Law.secant,Law.load]
    ring
  rw [hb,hb] at hp
  linarith only [mul_nonneg hh.le hp]

def remainder (h : ℝ) (s r : State I C) (θ : C → ℝ) (u : I → ℝ) (j : R) :=
  ((a.hot s.temp).law j).force h (a.g.applyB s.x j) (a.g.applyB u j) -
    ((a.hot θ).law j).force h (a.g.applyB r.x j) (a.g.applyB u j) -
    (a.g.law j).k * (a.g.applyB s.x j - a.g.applyB r.x j)

theorem spring_work (hh : 0 < h) :
    (∑ j, (a.g.law j).k *
      (a.g.applyB (shift h s.x w) j - a.g.applyB (shift h r.x u) j)^2) -
    (∑ j, (a.g.law j).k * (a.g.applyB s.x j - a.g.applyB r.x j)^2) ≤
      2*h * (∑ j, ((a.hot θ).stress h r.x u j - (a.hot s.temp).stress h s.x w j) *
        a.g.applyB (u-w) j) +
      2*h * ∑ j, remainder a h s r θ u j * a.g.applyB (u-w) j := by
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [shift,shift,shift_row,shift_row,difference,← mul_assoc (2*h),← mul_assoc (2*h)]
  exact row_work ((a.hot s.temp).law j) hh (a.g.applyB s.x j) (a.g.applyB r.x j)
    (a.g.applyB w j) (a.g.applyB u j) ((a.hot θ).stress h r.x u j)

theorem kinetic_work (h : ℝ) :
    2 * (∑ i, ((a.hot θ).residual h r.x r.v u i -
      (a.hot s.temp).residual h s.x s.v w i) * (u-w) i) =
    (∑ i, a.g.mass i * (reflect s.v w i - reflect r.v u i)^2) -
    (∑ i, a.g.mass i * (s.v i-r.v i)^2) +
      2*h * (∑ j, ((a.hot θ).stress h r.x u j - (a.hot s.temp).stress h s.x w j) *
        a.g.applyB (u-w) j) := by
  simp only [sub_mul,sum_sub_distrib,← a.g.transpose_work,Grid.residual,
    add_mul,sum_add_distrib,← mul_assoc]
  simp only [mul_assoc,← mul_sum,show (a.hot θ).mass = a.g.mass from rfl,
    show (a.hot s.temp).mass = a.g.mass from rfl,
    show (a.hot θ).pull = a.g.pull from rfl,
    show (a.hot s.temp).pull = a.g.pull from rfl]
  have hk :
      2 * ((∑ i, 2 * (a.g.mass i * ((u i - r.v i) * (u-w) i))) -
      (∑ i, 2 * (a.g.mass i * ((w i - s.v i) * (u-w) i)))) =
      (∑ i, a.g.mass i * (reflect s.v w i - reflect r.v u i)^2) -
      (∑ i, a.g.mass i * (s.v i-r.v i)^2) := by
    rw [← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [reflect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [← mul_sum] at hk
  linarith only [hk]

theorem work (hh : 0 < h)
    (hw : (a.hot s.temp).residual h s.x s.v w = 0)
    {p q : State I C} (hp : p.x = shift h s.x w) (hv : p.v = reflect s.v w)
    (hq : q.x = shift h r.x u) (hu : q.v = reflect r.v u) :
    distance a.g p q ^ 2 - distance a.g s r ^ 2 ≤
      2 * (∑ i, (a.hot θ).residual h r.x r.v u i * (u-w) i) +
      2*h * ∑ i, a.g.pull (remainder a h s r θ u) i * (u-w) i := by
  rw [square,square,hp,hv,hq,hu,transpose_work]
  have hk := kinetic_work a s r θ w u h
  simp only [hw,Pi.zero_apply,sub_zero] at hk
  linarith only [hk,spring_work a s r θ w u hh]

end Kasumi.Reaction.Orbit
end
#print axioms Kasumi.Reaction.Orbit.row_work
#print axioms Kasumi.Reaction.Orbit.spring_work
#print axioms Kasumi.Reaction.Orbit.kinetic_work
#print axioms Kasumi.Reaction.Orbit.work
