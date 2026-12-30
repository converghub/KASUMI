import ImpactPortOptimalTriple

/-! A pair of one-step increments separates drag and solid viscosity. A third increment prices the liquid contribution. These constraints certify the whole design at once. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

def U (n : ℕ) := (1-1/(n:ℝ))/4
def V (n : ℕ) := (1+1/(n:ℝ))/28

structure Stable (b c z u v : ℝ) : Prop where
  pos : 0 ≤ b
  neg : 0 ≤ c
  spread : 1/4 ≤ b+c
  liquid : 0 < u
  solid : 0 ≤ v
  scale : 2*u+14*v = 1
  left : -(14*(u-v))*b ≤ u+z
  right : u+z ≤ 14*(u-v)*c
  limit : 1 + 14*v + 2*|z|/(b+c) ≤ 16*u

theorem normalize (n : ℕ) : 2*U n+14*V n = 1 := by
  unfold U V
  ring

theorem step_coeffs (hn : 8 ≤ n) :
    7/32 ≤ U n ∧ U n ≤ 1/4 ∧ 0 < V n ∧ V n ≤ 9/224 ∧ 5/2 ≤ 14*(U n-V n) := by
  have hl : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ : 0 < 1/(n:ℝ) := by positivity
  have h₂ : 1/(n:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  unfold U V
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

def tripleRead (b c z u v : ℝ) (x : Heat) : Triple :=
  ![b*x 1-x 3/14,-c*x 1-x 3/14,z*x 1-u*x 2-v*x 3]

def tripleBack (b c z u v : ℝ) (w : Triple) : Triple :=
  let D := (w 0-w 1)/(b+c)
  let S := -14*(w 1+c*D)
  let F := (z*D-w 2-v*S)/u
  ![D,F,S]

theorem invert (H : Stable b c z u v) (x : Heat) :
    tripleBack b c z u v (tripleRead b c z u v x) = ![x 1,x 2,x 3] := by
  have ha : 0 < b+c := lt_of_lt_of_le (by norm_num) H.spread
  have h₁ : (b*x 1-x 3/14-(-c*x 1-x 3/14))/(b+c) = x 1 :=
    (div_eq_iff ha.ne').mpr (by ring)
  have h₂ : -(14:ℝ)*(-c*x 1-x 3/14+c*x 1) = x 3 := by ring
  have h₃ : (z*x 1-(z*x 1-u*x 2-v*x 3)-v*x 3)/u = x 2 :=
    (div_eq_iff H.liquid.ne').mpr (by ring)
  let w := tripleRead b c z u v x
  change tripleBack b c z u v w = _
  dsimp only [tripleBack]
  rw [show (w 0-w 1)/(b+c) = x 1 from h₁,show -14*(w 1+c*x 1) = x 3 from h₂,
    show (z*x 1-w 2-v*x 3)/u = x 2 from h₃]

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.normalize
#print axioms Kasumi.Impact.Port.Design.step_coeffs
#print axioms Kasumi.Impact.Port.Design.invert
