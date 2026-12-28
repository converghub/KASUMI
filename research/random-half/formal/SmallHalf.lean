import GridSample
import FourLower

/-! Exact randomized and deterministic thresholds on the first two squares. -/
noncomputable section
namespace Kasumi.Grid

theorem two_exact :
    IsLeast {k | RandomCan (unitGrid 2 2) (slab 2 2 1) k 1} 1 := by
  have hu := (random_one (m := 1) (by decide)).1
  simp only [Set.mem_setOf_eq] at hu
  norm_num [shrink] at hu
  refine ⟨hu,?_⟩
  intro k hk
  by_contra! ht
  obtain rfl : k = 0 := by omega
  have := zero_lower (m := 1) (D := 1) (by decide) hk
  norm_num at this

theorem four_risk :
    IsLeast {D | RandomCan (unitGrid 4 4) (slab 4 4 2) 2 D} (20/9) :=
  ⟨four_risk_upper.random,fun _ h => four_risk_lower le_rfl h⟩

theorem four_exact :
    IsLeast {k | RandomCan (unitGrid 4 4) (slab 4 4 2) k 2} 3 :=
  ⟨four_upper.random,fun _ h => four_lower h⟩

end Kasumi.Grid
#print axioms Kasumi.Grid.two_exact
#print axioms Kasumi.Grid.four_risk
#print axioms Kasumi.Grid.four_exact
