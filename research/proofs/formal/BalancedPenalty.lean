import BalancedMonotone
import BalancedBarrier

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def raise (F G : ℝ → ℝ) (k : ℝ) (p : ℝ) := F p+k*G p

theorem raise_regular (hf : Regular F f) (hg : Regular G g) (k : ℝ) :
    Regular (raise F G k) (raise f g k) :=
  fun p => (hf p).add ((hg p).const_mul k)

theorem force_raise (S : Train a) (q : ℝ) (f g : ℝ → ℝ) (k : ℝ) :
    force S q (raise f g k)=force S q f+k*force S q g := by
  unfold raise
  rw [force_add,force_scale]

theorem energy_raise (S T : Train a) (F G f g : ℝ → ℝ) (k : ℝ) :
    energy S T (raise F f k) (raise G g k)=energy S T F G+k*energy S T f g := by
  unfold energy raise
  rw [test_add,test_add,test_scale,test_scale];ring

theorem combined_raise (r : Coords N) (F G f g : ℝ → ℝ) (k : ℝ) :
    combined (raise F f k) (raise G g k) r=combined F G r+k*combined f g r := by
  unfold combined raise
  simp only [masked,test_add,test_scale]
  ring

theorem harmless (S : Train a) : testSum S.points (wall a)=0 := by
  have he : testSum S.points (wall a)=testSum S.points (fun _ => 0) :=
    congrArg List.sum (List.map_congr_left (fun p hp => clear (S.valid p hp)))
  rw [he,test_constant,mul_zero]

theorem wall_sum (a : Range) (r : Coords N) : 0≤combined (wall a) (wall a) r := by
  rw [combined,masked,masked]
  exact add_nonneg (test_nonneg _ (fun _ _ => wall_nonneg ..))
    (test_nonneg _ (fun _ _ => wall_nonneg ..))

theorem boundary (hr : ∀ j, Admits (ambient a) (r j))
    (h : combined (wall a) (wall a) r<margin a^2) : Inside (ambient a) r := by
  intro j
  apply wall_inside (hr j)
  apply lt_of_le_of_lt _ h
  rw [combined,masked,masked]
  have hj := (joint_mem r (r j)).mpr ⟨j,rfl⟩
  rcases List.mem_append.mp hj with ht|ht
  · exact le_add_of_le_of_nonneg (single _ (wall_nonneg a) ht)
      (test_nonneg _ (fun _ _ => wall_nonneg ..))
  exact le_add_of_nonneg_of_le (test_nonneg _ (fun _ _ => wall_nonneg ..))
    (single _ (wall_nonneg a) ht)

theorem obtain_weight {C L : ℝ} (a : Range) :
    ∃ k : ℝ, 0<k ∧ C<L+k*margin a^2 := by
  have hp := margin_pos a
  refine ⟨(|C-L|+1)/margin a^2,by positivity,?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  linarith only [le_abs_self (C-L)]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.raise_regular
#print axioms Kasumi.Buried.Moment.Balanced.force_raise
#print axioms Kasumi.Buried.Moment.Balanced.energy_raise
#print axioms Kasumi.Buried.Moment.Balanced.combined_raise
#print axioms Kasumi.Buried.Moment.Balanced.harmless
#print axioms Kasumi.Buried.Moment.Balanced.wall_sum
#print axioms Kasumi.Buried.Moment.Balanced.boundary
#print axioms Kasumi.Buried.Moment.Balanced.obtain_weight
