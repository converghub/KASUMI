import ImpactOpticsDevice

/-! Conversion from zero-width row tests to a positive span. The shock row changes with the span, all other rows including the sixth keep their zero-width values. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

open Filter
open scoped Topology


theorem price (hp : 0 < p) : max (p+2) (2/contrast) / p = globalFloor p := by
  rw [globalFloor,dragFloor,div_eq_mul_inv,max_mul_of_nonneg _ _ (inv_nonneg.mpr hp.le),←div_eq_mul_inv,←div_eq_mul_inv]
  congr 1
  · rw [add_div,div_self hp.ne']
  rw [div_div,mul_comm]

theorem budget {u a : Modes ℝ} (hp : 0 < p)
    (hu : safeRows (adjusted u a 0) R) : safeRows (adjusted u a p) (max (p+2) R) := by
  have hc : combination (adjusted u a p) = combination (adjusted u a 0) := by
    funext k
    rw [combination,same_row u a p _ (by decide),same_row u a p 2 (by decide),
      same_row u a p 3 (by decide)]
    rfl
  refine ⟨?_,?_⟩
  · intro i
    by_cases hi : i = 0
    · rw [hi,shock_adjusted]
      refine le_trans (b:=p+2) ?_ (le_max_left _ _)
      simp [rowSize,shockRow,Fin.sum_univ_five,abs_of_pos (by positivity : 0 < p+1)]
      linarith
    rw [same_row u a p _ hi]
    exact (hu.1 i).trans (le_max_right _ _)
  rw [hc]
  exact hu.2.trans (le_max_right _ _)

theorem boundary_risk (hp : 0 < p) (hT : 0 < T)
    (hy : ∀ j, |y j-measureFive limitMatrix (extra 0) p x j| ≤ ε)
    (d : Grid) (i : Fin 8) :
    |lift (meshStep T d.n) d.m d.n d.j (recoverHeat (adjusted limitMatrix (extra 0) p) p y) i -
      lift (meshStep T d.n) d.m d.n d.j x i| ≤ globalFloor p*ε := by
  have h := all_runs hp hT (budget hp limit_safe) hy d i
  rwa [price hp,restored _ _ hp det_limit_ne pivot_nonzero] at h

theorem device_risk (hp : 0 < p) (hT : 0 < T)
    (hn : Fits n) (hs : safeRows (sequence n) R) {c : Atlas.Rim.Arc}
    (hy : ∀ j, |y j-lensDesign c (optics hn hp) x j| ≤ ε)
    (d : Grid) (i : Fin 8) :
    |lift (meshStep T d.n) d.m d.n d.j (recoverHeat (adjusted (original n) (addon n) p) p y) i -
      lift (meshStep T d.n) d.m d.n d.j x i| ≤ max (p+2) R/p*ε := by
  have h := all_runs hp hT (budget hp hs) hy d i
  rwa [inverse hn hp] at h

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.price
#print axioms Kasumi.Impact.Port.Optics.budget
#print axioms Kasumi.Impact.Port.Optics.boundary_risk
#print axioms Kasumi.Impact.Port.Optics.device_risk
