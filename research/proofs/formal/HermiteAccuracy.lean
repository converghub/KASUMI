import HermiteSearch

noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
open Cut
open Set
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {v : ℕ → ℝ}
  {x y c d r : ℝ}
variable {l u : ℝ} (h : Limits a N s ε R l u) (hn : 0 < N) (hs : 0 ≤ s)
variable {t : ℝ} (ht : 0 ≤ t)

def gain (a : Range) (N : ℕ) (s t : ℝ) (R : ℕ → ℝ) :=
  numerator a N s t R/(floorP a N)^2
def resolutionCost (a : Range) (N : ℕ) (s t ε : ℝ) (R : ℕ → ℝ) :=
  gain a N s t R*(right a N s ε R-left a N s ε R)
def enclosure (a : Range) (N : ℕ) (s t ε : ℝ) (R : ℕ → ℝ) (k : ℕ) : Box ℝ :=
  (heat a N s t R (find a N s ε R true k).2,heat a N s t R (find a N s ε R false k).1)

include h ht hn
theorem heat_slope (hx : floorP a N ≤ x) (hy : x ≤ y) :
    heat a N s t R x-heat a N s t R y ≤ gain a N s t R*(y-x) := by
  have hp := limits_factor h ht hn
  have hf := floor_pos a N
  have hh := hf.trans_le hx
  rw [heat_span hh (hh.trans_le hy),gain,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg hp (sub_nonneg.mpr hy))
    (sq_pos_of_pos hf) (by rw [pow_two]; exact mul_le_mul hx (hx.trans hy) hf.le hh.le)

theorem controlled {k : ℕ} {B : Box ℝ} (hh : Bracket (start a N s ε R) c k B) :
    heat a N s t R B.1-heat a N s t R B.2 ≤ resolutionCost a N s t ε R/2^k := by
  have hx : floorP a N ≤ B.1 := (le_max_left _ _).trans hh.left
  refine (heat_slope h hn ht hx (hh.lower.trans hh.upper)).trans_eq ?_
  rw [hh.width,resolutionCost,←mul_div_assoc]
  rfl

include hs
theorem endpoints (k : ℕ) :
    let E := enclosure a N s t ε R k
    heat a N s t R u-E.1 ∈ Icc 0 (resolutionCost a N s t ε R/2^k) ∧
    E.2-heat a N s t R l ∈ Icc 0 (resolutionCost a N s t ε R/2^k) := by
  have hl := search_left h hn hs k
  have hu := search_right h hn hs k
  have hp := limits_factor h ht hn
  have hx : 0 < (start a N s ε R).1 :=
    (floor_pos a N).trans_le (le_max_left _ _)
  have he := controlled h hn ht hl
  have hf := controlled h hn ht hu
  refine ⟨⟨sub_nonneg.mpr (decreasing ((limits_first h).trans_le h.ordered) hu.upper hp),?_⟩,
    ⟨sub_nonneg.mpr (decreasing (hx.trans_le hl.left) hl.lower hp),?_⟩⟩
  · exact (sub_le_sub_right (decreasing (hx.trans_le hu.left) hu.lower hp) _).trans hf
  exact (sub_le_sub_left (decreasing (limits_first h) hl.upper hp) _).trans he

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.heat_slope
#print axioms Kasumi.Buried.Hermite.controlled
#print axioms Kasumi.Buried.Hermite.endpoints
