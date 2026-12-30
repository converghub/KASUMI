import ImpactPortCell

/-! Spatial error before time discretization. Each layer uses the actual midpoint sum of squared shear. The through-flow can contain any additional matching source. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def moment (m : ℕ) (a : ℝ) : ℝ :=
  (∑ i ∈ Finset.range m, (a+((i:ℝ)+1/2)/m)^2) / m

theorem scaled_sum (a : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a+(i:ℝ)+1/2)^2) =
    ((a+n)^3-a^3)/3-n/12 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem midpoint_rule (hm : 0 < m) (a : ℝ) :
    moment m a = ((a+1)^3-a^3)/3-1/(12*(m:ℝ)^2) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h : (∑ i ∈ Finset.range m, (a+((i:ℝ)+1/2)/m)^2) =
      (∑ i ∈ Finset.range m, ((a*m+(i:ℝ)+1/2)^2))/(m:ℝ)^2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [moment,h,scaled_sum]
  field_simp
  ring

def cells (m : ℕ) (C ν k t : ℝ) := C*(ν*moment m 0+(ν-k*t)*moment m 1)
def layers (C ν k t : ℝ) := C*(ν/3+(ν-k*t)*7/3)
def mesh (m : ℕ) (C : ℝ) := C/(12*(m:ℝ)^2)

theorem spatial_gap (hm : 0 < m) (C ν k t : ℝ) :
    layers C ν k t - cells m C ν k t = mesh m C*(2*ν-k*t) := by
  rw [layers,cells,midpoint_rule hm,midpoint_rule hm,mesh]
  ring

theorem room (hm : 0 < m) (hc : 0 < x) : 0 < mesh m x := by
  unfold mesh
  positivity

theorem mesh_refinement (m : ℕ) (x : ℝ) :
    mesh (2*m) x = mesh m x / 4 := by
  unfold mesh
  push_cast
  ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.scaled_sum
#print axioms Kasumi.Impact.Port.midpoint_rule
#print axioms Kasumi.Impact.Port.spatial_gap
#print axioms Kasumi.Impact.Port.room
#print axioms Kasumi.Impact.Port.mesh_refinement
