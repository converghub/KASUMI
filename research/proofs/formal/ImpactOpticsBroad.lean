import ImpactOpticsRows

/-! A concrete width budget of three. The sixth row of this test is the liquid/solid coupling that would otherwise force a time-step restriction. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

def castRows (M : Matrix5 ℚ) : Matrix5 ℝ := fun i j => M i j

theorem cast_size (u : Fin 5 → ℚ) : rowSize (fun j => (u j:ℝ)) = ((rowSize u : ℚ) : ℝ) := by
  simp [rowSize]

theorem transfer {M : Matrix5 ℚ} {a : ℚ} (hs : safeRows M a) :
    safeRows (castRows M) (a:ℝ) := by
  have hc : combination (castRows M) = fun j => ((combination M j : ℚ):ℝ) := by
    funext j
    simp [combination,castRows]
  refine ⟨fun i => ?_,?_⟩
  · change rowSize (fun j => (M i j:ℝ)) ≤ _
    rw [cast_size]
    exact_mod_cast hs.1 i
  rw [hc,cast_size]
  exact_mod_cast hs.2

theorem combined_exact :
    rowSize (combination broadRows) = 595786628/123044589 := by decide +kernel

theorem broad_guard : safeRows (castRows broadRows) 5 := by
  have h : safeRows broadRows 5 := by
    unfold safeRows
    decide +kernel
  exact_mod_cast transfer h

theorem broad_cast (p : ℝ) (hp : p = 3) :
    castRows broadRows = decodeRows (embed (geometry broad)) p := by
  subst p
  funext i j
  rw [castRows,←broad_inverse,cast_rows,Rat.cast_ofNat]

theorem undo_broad (x : Heat) :
    recoverHeat (castRows broadRows) 3 (simulate (embed (geometry broad)) 3 x) = x := by
  rw [broad_cast 3 rfl,←shape_modes broad_legal]
  exact invert (by norm_num) (shape_det broad_legal) _

theorem all_broad (hT : 0 < T)
    (hy : ∀ j, |y j-simulate (embed (geometry broad)) 3 x j| ≤ ε) (d : Grid) (i : Fin 8) :
    |lift (meshStep T d.n) d.m d.n d.j (recoverHeat (castRows broadRows) 3 y) i -
      lift (meshStep T d.n) d.m d.n d.j x i| ≤ 5/3*ε := by
  have he := all_runs (by norm_num : (0:ℝ) < 3) hT broad_guard hy d i
  rwa [undo_broad] at he

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.cast_size
#print axioms Kasumi.Impact.Port.Optics.transfer
#print axioms Kasumi.Impact.Port.Optics.combined_exact
#print axioms Kasumi.Impact.Port.Optics.broad_guard
#print axioms Kasumi.Impact.Port.Optics.broad_cast
#print axioms Kasumi.Impact.Port.Optics.undo_broad
#print axioms Kasumi.Impact.Port.Optics.all_broad
