import ImpactDesignAccess

/-! Five scalar readings define an isomorphism of the heat space. Each noisy input also has a unique algebraic inverse, which need not be physically admissible. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

def solve (T p : ℝ) (y : Heat) : Heat :=
  let w := tripleBack (net T 1 (sweeps T)) (cut T)
    (net (meshStep T (count T)) (count T) (last T)) (U (count T)) (V (count T)) (side y)
  let s := (y 1-y 0)/p
  ![y 0-s,w 0,w 1,w 2,s-(w 0+w 1+w 2)]

theorem decode_sum (hp : 0 < p) (T : ℝ) (x : Heat) :
    ((system T p x) 1-(system T p x) 0)/p = distribution x := by
  apply (div_eq_iff hp.ne').mpr
  change x 0 + (1+p)*distribution x - (x 0+distribution x) = _
  ring

theorem solve_system (hT : 0 < T) (hp : 0 < p) (x : Heat) : solve T p (system T p x) = x := by
  dsimp only [solve]
  rw [on_trial hT,trial,invert (schedule hT),decode_sum hp]
  funext i
  fin_cases i
  · exact add_sub_cancel_right (x 0) (distribution x)
  · rfl
  · rfl
  · rfl
  exact add_sub_cancel_left (x 1+x 2+x 3) (x 4)

theorem all_data (hT : 0 < T) (hp : 0 < p) : Function.Bijective (system T p) := by
  have hi : Function.LeftInverse (solve T p) (system T p) := solve_system hT hp
  exact ⟨hi.injective,LinearMap.injective_iff_surjective.mp hi.injective⟩

theorem system_solve (hT : 0 < T) (hp : 0 < p) (y : Heat) : system T p (solve T p y) = y := by
  obtain ⟨x,rfl⟩ := (all_data hT hp).surjective y
  rw [solve_system hT hp]

def result (T p : ℝ) (y : Heat) (d : Grid) := lift (meshStep T d.n) d.m d.n d.j (solve T p y)

def ceiling (p t r : ℝ) := max (t+2*t/p) (2*t/p+16*r)

theorem entry_le (hp : 0 < p) (ht : 0 ≤ t) (r : ℝ) : 16*r ≤ ceiling p t r :=
  le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)

structure Control (p t r : ℝ) (x : Heat) : Prop where
  shock : |x 0| ≤ t+2*t/p
  drag : |x 1| ≤ 8*r
  fluid : |x 2| ≤ 16*r
  solid : |x 3| ≤ 14*r
  slip : |x 4| ≤ 2*t/p+16*r

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.decode_sum
#print axioms Kasumi.Impact.Port.Design.solve_system
#print axioms Kasumi.Impact.Port.Design.all_data
#print axioms Kasumi.Impact.Port.Design.system_solve
#print axioms Kasumi.Impact.Port.Design.entry_le
