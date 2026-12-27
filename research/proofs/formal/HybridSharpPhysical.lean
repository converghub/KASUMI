import HybridSharpClock
import HybridSharpMesh

/-! Exact best width ratios on the physical schedules. Equality requires a single positive step occupying the full window of the critical pressure band. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {a : Buried.Range} {H : List ℝ} {n : ℕ}

theorem time_member (a : Buried.Range) (H : List ℝ) :
    (increments a H).sum∈increments a H ↔ H.sum∈H := by
  have hm : StrictMono (BuriedFV.scale a) := by
    intro x y h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h kappa_pos) (density_pos a)
  rw [increment_sum,increments,List.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    exact (hm.injective he) ▸ hx
  exact fun h => ⟨H.sum,h,rfl⟩

theorem physical_ratio (w : Schedule a H) (ht : 0<H.sum) (hn : 1≤n) :
    share n (increments a H) ≤ (increments a H).sum * |stepDiff n| ∧
    (share n (increments a H) = (increments a H).sum * |stepDiff n| ↔ H.sum∈H) := by
  have hp : 0<(increments a H).sum := by rw [increment_sum]; exact scale_pos a ht
  rw [←time_member a H]
  exact share_bound (small_increments w) hp hn

theorem physical_upper (w : Schedule a H) (ht : 0<H.sum) (hn : 1≤n) :
    share n (increments a H) ≤ cap * |stepDiff n| ∧
    (share n (increments a H) = cap * |stepDiff n| ↔
      H.sum∈H ∧ H.sum=Buried.window a ∧ a.lo=critical ∧ a.hi=a.lo) := by
  obtain ⟨hu,he⟩ := physical_ratio w ht hn
  obtain ⟨hc,ha⟩ := schedule_max w
  have hd := abs_pos.mpr (difference_ne hn)
  have h₁ := mul_le_mul_of_nonneg_right hc hd.le
  refine ⟨hu.trans h₁,?_⟩
  constructor
  · intro h
    have h₂ := le_antisymm h₁ (h ▸ hu)
    exact ⟨he.mp (h.trans h₂.symm),ha.mp (mul_right_cancel₀ hd.ne' h₂)⟩
  rintro ⟨ht',h'⟩
  rw [he.mpr ht',ha.mpr h']

theorem peak_positive : 0 < [Buried.window peak].sum := by
  simpa using Buried.window_pos peak

theorem physical_attains (hn : 1≤n) :
    share n (increments peak [Buried.window peak]) = cap * |stepDiff n| := by
  apply (physical_upper peak_valid peak_positive hn).2.mpr
  exact ⟨by simp,by simp,rfl,rfl⟩

def PhysicalBound (n : ℕ) (y : ℝ) :=
  ∀ (a : Buried.Range) (H : List ℝ), Schedule a H → 0<H.sum → share n (increments a H) ≤ y

theorem physical_best (hn : 1≤n) (y : ℝ) : PhysicalBound n y ↔ cap * |stepDiff n| ≤ y := by
  constructor
  · intro h
    rw [←physical_attains hn]
    exact h peak _ peak_valid peak_positive
  intro h _ _ w ht
  exact (physical_upper w ht hn).1.trans h

theorem best_all (y : ℝ) :
    (∀ n, 1≤n → PhysicalBound n y) ↔ cap * (2/3) ≤ y := by
  constructor
  · intro h
    have he : |stepDiff 1| = 2/3 := by norm_num [stepDiff,c]
    rw [←he]
    exact (physical_best (le_refl 1) _).mp (h 1 le_rfl)
  intro h n hn
  exact (physical_best hn _).mpr ((mul_le_mul_of_nonneg_left (diff_bound hn) cap_pos.le).trans h)

theorem best_late (y : ℝ) :
    (∀ n, 8≤n → PhysicalBound n y) ↔ cap * (16/14175) ≤ y := by
  constructor
  · intro h
    have he : |stepDiff 8| = 16/14175 := by norm_num [stepDiff,c]
    rw [←he]
    exact (physical_best (n:=8) (by decide) _).mp (h 8 le_rfl)
  intro h n hn
  exact (physical_best (by omega) _).mpr
    ((mul_le_mul_of_nonneg_left (late_bound hn) cap_pos.le).trans h)

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.time_member
#print axioms Kasumi.HybridSharp.physical_ratio
#print axioms Kasumi.HybridSharp.physical_upper
#print axioms Kasumi.HybridSharp.peak_positive
#print axioms Kasumi.HybridSharp.physical_attains
#print axioms Kasumi.HybridSharp.physical_best
#print axioms Kasumi.HybridSharp.best_all
#print axioms Kasumi.HybridSharp.best_late
