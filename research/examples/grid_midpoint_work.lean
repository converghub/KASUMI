import grid_system

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! Integrating each momentum row against its midpoint velocity accounts
for every stored mode. In particular, the residual work is signed. -/

variable {h : ℝ} {x y : State I}

omit [Fintype R] in
theorem row_sub (u v : Field I) : g.row (u-v) = g.row u - g.row v := by
  funext r
  simp only [row,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [Fintype R] in
theorem row_add (u v : Field I) : g.row (u+v) = g.row u + g.row v := by
  funext r
  simp only [row,Pi.add_apply,mul_add,sum_add_distrib]

omit [Fintype R] in
theorem row_smul (a : ℝ) (u : Field I) : g.row (a • u) = a • g.row u := by
  funext r
  simp only [row,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype R] in
theorem row_mid (u v : Field I) :
    g.row (midpoint u v) = midpoint (g.row u) (g.row v) := by
  have k {J : Type} (a b : Field J) :
      midpoint a b = ((1:ℝ)/2) • (a+b) := by
    funext j
    simp only [midpoint,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    ring
  rw [k,k,row_smul,row_add]

omit [Fintype R] in
theorem strain_update (hk : Kinematic h x y) (r : R) :
    g.row y.1 r - g.row x.1 r = h * g.row (midpoint x.2 y.2) r := by
  have k : y.1 - x.1 = h • midpoint x.2 y.2 := funext hk
  have z := congrArg g.row k
  rw [row_sub,row_smul] at z
  exact congrFun z r

theorem load_work (hk : Kinematic h x y) :
    let v := midpoint x.2 y.2
    2*h * pairing (g.load (midpoint x.1 y.1) v) v =
    ((∑ r, g.spring r * (g.row y.1 r)^2) - ∑ r, g.spring r * (g.row x.1 r)^2) +
      2*h * g.power v := by
  dsimp only
  rw [load,adjoint,row_mid,power,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have j := eq_add_of_sub_eq (strain_update g hk r)
  unfold midpoint at *
  rw [j]
  ring

theorem momentum_work (h : ℝ) (f : Field I) (x y : State I) :
    let v := midpoint x.2 y.2
    2*h * pairing f v + 2 * pairing (g.residual h f x y) v =
      ((∑ i, g.mass i * (y.2 i)^2) - ∑ i, g.mass i * (x.2 i)^2) +
        2*h * pairing (g.load (midpoint x.1 y.1) v) v := by
  dsimp only
  simp only [pairing,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold residual midpoint
  ring

theorem balance (f : Field I) (hk : Kinematic h x y) :
    let v := midpoint x.2 y.2
    g.square y - g.square x + 2*h*g.power v =
      2*h * pairing f v + 2 * pairing (g.residual h f x y) v := by
  dsimp only
  rw [momentum_work,load_work g hk,square,square]
  ring

theorem mass_le (x : State I) :
    (∑ i, g.mass i * (x.2 i)^2) ≤ g.square x :=
  le_add_of_nonneg_right (sum_nonneg fun r _ =>
    mul_nonneg (g.elastic r) (sq_nonneg _))

theorem square_zero : g.square 0 = 0 := by
  simp [square,row]

theorem velocity_zero (hz : g.square x = 0) : x.2 = 0 := by
  have h : ∀ i ∈ (univ : Finset I), 0 ≤ g.mass i * (x.2 i)^2 :=
    fun i _ => mul_nonneg (g.positive i).le (sq_nonneg _)
  have z := (sum_eq_zero_iff_of_nonneg h).mp
    (le_antisymm ((mass_le g x).trans hz.le) (sum_nonneg h))
  funext i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (z i (mem_univ _))).resolve_left
    (g.positive i).ne')

omit [Fintype R] in
theorem pairing_zero (v : Field I) : pairing 0 v = 0 := by simp [pairing]

theorem homogeneous_zero (hh : 0 ≤ h) (p : g.Step h 0 0 y) : y = 0 := by
  have z := balance g 0 p.1
  dsimp only at z
  rw [square_zero,p.2,pairing_zero] at z
  have l := mul_nonneg (show 0 ≤ 2*h by positivity)
    (g.power_nonneg (midpoint (0:State I).2 y.2))
  have hz : g.square y = 0 :=
    le_antisymm (by linarith only [z,l]) (g.square_nonneg y)
  have u := velocity_zero g hz
  refine Prod.ext ?_ u
  funext i
  simpa [Kinematic,u,midpoint] using p.1 i

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.row_sub
#print axioms Kasumi.Grid.Mesh.Midpoint.row_add
#print axioms Kasumi.Grid.Mesh.Midpoint.row_smul
#print axioms Kasumi.Grid.Mesh.Midpoint.row_mid
#print axioms Kasumi.Grid.Mesh.Midpoint.strain_update
#print axioms Kasumi.Grid.Mesh.Midpoint.load_work
#print axioms Kasumi.Grid.Mesh.Midpoint.momentum_work
#print axioms Kasumi.Grid.Mesh.Midpoint.balance
#print axioms Kasumi.Grid.Mesh.Midpoint.mass_le
#print axioms Kasumi.Grid.Mesh.Midpoint.square_zero
#print axioms Kasumi.Grid.Mesh.Midpoint.velocity_zero
#print axioms Kasumi.Grid.Mesh.Midpoint.pairing_zero
#print axioms Kasumi.Grid.Mesh.Midpoint.homogeneous_zero
