import grid_midpoint_solve

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! Testing an equation defect against the velocity of either endpoint.
The mass inverse is diagonal and no contraction factor enters. -/

variable {h : ℝ}

theorem dual_work (r : Field I) (x : State I) :
    pairing r x.2 ≤ g.dual r * g.energyNorm x := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => r i/Real.sqrt (g.mass i)) (fun i => Real.sqrt (g.mass i) * x.2 i)
  have a (i : I) : r i / Real.sqrt (g.mass i) * (Real.sqrt (g.mass i) * x.2 i)
      = r i * x.2 i := by
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos_of_pos (g.positive i)).ne']
  have b (i : I) : (r i / Real.sqrt (g.mass i))^2 = (r i)^2 / g.mass i := by
    rw [div_pow,Real.sq_sqrt (g.positive i).le]
  have d (i : I) : (Real.sqrt (g.mass i) * x.2 i)^2 = g.mass i * (x.2 i)^2 := by
    rw [mul_pow,Real.sq_sqrt (g.positive i).le]
  simp only [a,b,d] at c
  exact c.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mass_le g x))
    (Real.sqrt_nonneg _))

omit [Fintype R] [Fintype I] in
theorem mid_sub (u v w z : Field I) :
    midpoint (u-w) (v-z) = midpoint u v - midpoint w z := by
  funext i
  simp only [midpoint,Pi.sub_apply]
  ring

omit [Fintype R] in
theorem pair_mid (r u v : Field I) :
    2 * pairing r (midpoint u v) = pairing r u + pairing r v := by
  simp only [pairing,midpoint,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype R] [Fintype I] in
theorem kin_sub {x y u v : State I} (a : Kinematic h x y) (b : Kinematic h u v) :
    Kinematic h (x-u) (y-v) := by
  intro i
  have j := a i
  have k := b i
  simp only [Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,midpoint] at *
  linarith only [j,k]

theorem load_sub (d v D V : Field I) :
    g.load (d-D) (v-V) = g.load d v - g.load D V := by
  funext i
  simp only [load,adj,row_sub,Pi.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

theorem residual_sub (h : ℝ) (f : Field I) (x y u v : State I) :
    g.residual h 0 (x-u) (y-v) = g.residual h f x y - g.residual h f u v := by
  funext i
  simp only [residual,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Pi.zero_apply,mid_sub,load_sub]
  ring

theorem error_work {f : Field I} {x y u v : State I} (a : Kinematic h x y)
    (b : g.Step h f u v) :
    let r := g.residual h f x y
    g.square (y-v) - g.square (x-u) +
        2*h*g.power (midpoint x.2 y.2 - midpoint u.2 v.2) =
      pairing r (x-u).2 + pairing r (y-v).2 := by
  have d := balance g 0 (kin_sub a b.1)
  dsimp only at d ⊢
  rw [residual_sub g h f,b.2,sub_zero,pairing_zero,mul_zero,zero_add,pair_mid] at d
  simp only [Prod.snd_sub,mid_sub] at d ⊢
  exact d

theorem increment {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hi : b^2 - a^2 ≤ r*a + r*b) : b ≤ a+r := by
  apply le_of_not_gt
  intro h
  have m := mul_pos (sub_pos.mpr h) (show 0 < b+a by linarith only [ha,hr,h])
  linarith only [hi,m]

theorem funded_step {f : Field I} {x y u v : State I}
    (hh : 0 ≤ h) (a : Kinematic h x y) (b : g.Step h f u v)
    {p : ℝ} (hp : 0 ≤ p) :
    Real.sqrt (g.square (y-v) + (p +
        2*h*g.power (midpoint x.2 y.2 - midpoint u.2 v.2))) ≤
      Real.sqrt (g.square (x-u) + p) + g.dual (g.residual h f x y) := by
  have q := add_nonneg hp (mul_nonneg (show 0 ≤ 2*h by positivity)
    (g.power_nonneg (midpoint x.2 y.2 - midpoint u.2 v.2)))
  refine increment (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (add_nonneg (g.square_nonneg _) q),
    Real.sq_sqrt (add_nonneg (g.square_nonneg _) hp)]
  have k (z : State I) {t : ℝ} (ht : 0 ≤ t) :
      pairing (g.residual h f x y) z.2 ≤
      g.dual (g.residual h f x y) * Real.sqrt (g.square z + t) :=
    (dual_work g _ z).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right ht)) (Real.sqrt_nonneg _))
  have w := error_work g a b
  dsimp only at w
  linarith only [w,k (x-u) hp,k (y-v) q]

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.dual_work
#print axioms Kasumi.Grid.Mesh.Midpoint.mid_sub
#print axioms Kasumi.Grid.Mesh.Midpoint.pair_mid
#print axioms Kasumi.Grid.Mesh.Midpoint.kin_sub
#print axioms Kasumi.Grid.Mesh.Midpoint.load_sub
#print axioms Kasumi.Grid.Mesh.Midpoint.residual_sub
#print axioms Kasumi.Grid.Mesh.Midpoint.error_work
#print axioms Kasumi.Grid.Mesh.Midpoint.increment
#print axioms Kasumi.Grid.Mesh.Midpoint.funded_step
