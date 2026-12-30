import ImpactDesignControl

/-! The same five numbers control a family of eight-component targets on every mesh. Large time steps cost no extra factor. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

theorem discretization (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (j : ℕ)
    (H : Control p t r x) :
    |space m (x 2) (x 3)| ≤ 9/2*r ∧
    |time h m n (x 1) (x 2) (x 3)| ≤ 25/2*r ∧
    |damping h n j*x 1| ≤ 8*r := by
  have hf := H.fluid
  have hs := H.solid
  have hc := (speed_bounds hh hn).2.trans_le (min_le_right _ _)
  have hq := signed_bound (weight_abs ⟨speed_pos hh hn,hc.le⟩) H.drag
  rw [abs_le] at hf hs
  refine ⟨signed_bound (by rw [abs_neg]; exact weight_abs (face_bounds hm)) ?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hf.1,hf.2,hs.1,hs.2]
  · have hw : |weight m n * (x 2/4-x 3/28)| ≤ 9/2*r := by
      apply signed_bound (weight_abs (weight_bounds hm hn))
      rw [abs_le]
      constructor <;> linarith only [hf.1,hf.2,hs.1,hs.2]
    exact (abs_add_le _ _).trans (by linarith only [hq,hw])
  refine signed_bound ?_ H.drag
  rw [abs_of_neg (damping_bounds hh hn j).2]
  linarith only [(damping_bounds hh hn j).1,(eps_bounds hh j).2.1]

theorem all_eight (hp : 0 < p) (ht : 0 ≤ t) (hr : 0 ≤ r) (hh : 0 < h)
    (hm : 0 < m) (hn : 0 < n) (j : ℕ) (H : Control p t r x) (i : Fin 8) :
    |lift h m n j x i| ≤ ceiling p t r := by
  obtain ⟨h₅,h₆,h₇⟩ := discretization hh hm hn j H
  have h₁ := entry_le hp ht r
  fin_cases i
  · exact H.shock.trans (le_max_left _ _)
  · exact H.drag.trans (by linarith only [h₁,hr])
  · exact H.fluid.trans h₁
  · exact H.solid.trans (by linarith only [h₁,hr])
  · exact H.slip.trans (le_max_right _ _)
  · exact h₅.trans (by linarith only [h₁,hr])
  · exact h₆.trans (by linarith only [h₁,hr])
  exact h₇.trans (by linarith only [h₁,hr])

theorem any_grid (hT : 0 < T) (hp : 0 < p) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hy : ∀ i, |y i-design T p x i| ≤ charge t r (plan T i)) (d : Grid) (i : Fin 8) :
    |result T p y d i - lift (meshStep T d.n) d.m d.n d.j x i| ≤ ceiling p t r := by
  let M := projection (meshStep T d.n) d.m d.n d.j
  change |(M (solve T p y) - M x) i| ≤ _
  rw [←map_sub]
  exact all_eight hp ht hr (div_pos hT (Nat.cast_pos.mpr d.steps)) d.layers d.steps d.j
    (controlled_error hT hp hr hy) i

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.discretization
#print axioms Kasumi.Impact.Port.Design.all_eight
#print axioms Kasumi.Impact.Port.Design.any_grid
