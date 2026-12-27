import HermiteSystem
import CutTransport

noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
open Cut
open Set
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {v : ℕ → ℝ}
  {x y c d r : ℝ}
variable {l u : ℝ} (h : Limits a N s ε R l u) (hn : 0 < N) (hs : 0 ≤ s)

def find (a : Range) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) (upper : Bool) (k : ℕ) :=
  bisect (group (system a N (computed a N s R))) upper k (start a N s ε R)

include h hn hs
theorem ordering :
    Resolves (group (system a N (computed a N s R))) (start a N s ε R) l u := by
  have hl := (restrict hn hs).mp ((h.exact l).mpr (left_mem_Icc.mpr h.ordered))
  have hu := (restrict hn hs).mp ((h.exact u).mpr (right_mem_Icc.mpr h.ordered))
  refine ⟨hl.1.1,h.ordered,hu.1.2,?_⟩
  intro x hx hy
  have hk := group_exact x (system a N (computed a N s R))
  cases he : group (system a N (computed a N s R)) x <;> rw [he] at hk
  · exact hk l (system_iff.mpr hl.2)
  · exact (h.exact x).mp ((restrict hn hs).mpr ⟨⟨hx,hy⟩,system_iff.mp hk⟩)
  exact hk u (system_iff.mpr hu.2)

theorem search_left (k : ℕ) :
    Bracket (start a N s ε R) l k (find a N s ε R false k) :=
  located (ordering h hn hs) k false

theorem search_right (k : ℕ) :
    Bracket (start a N s ε R) u k (find a N s ε R true k) :=
  located (ordering h hn hs) k true

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.ordering
#print axioms Kasumi.Buried.Hermite.search_left
#print axioms Kasumi.Buried.Hermite.search_right
