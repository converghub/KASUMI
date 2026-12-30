import ImpactOpticsLimit
import ImpactLensExactSearch

/-! The pivot stays separated from zero in the limiting experiment. Every response row converges along one explicit rational sequence. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

open Filter
open scoped Topology


def original (n : ℕ) := atPoints (atTrial n)
def addon (n : ℕ) := extra (width n:ℝ)
def sequence (n : ℕ) := adjusted (original n) (addon n) 0
def boundary := adjusted limitMatrix (extra 0) 0

theorem ordinary (i j : Fin 5) :
    Tendsto (fun n => decodeRows (original n) 0 i j) atTop
      (𝓝 (decodeRows limitMatrix 0 i j)) := by
  rw [←show atPoints ideal = limitMatrix from parameter_limit]
  exact (continuous_rows i j).tendsto.comp converge

theorem projected (j : Fin 5) :
    Tendsto (fun n => reimage (decodeRows (original n) 0) (addon n) j) atTop
      (𝓝 (reimage (decodeRows limitMatrix 0) (extra 0) j)) := by
  have ha : Continuous (fun t : ℝ => (extra t).a) := by simp only [extra,coeff]; fun_prop
  have hb : Continuous (fun t : ℝ => (extra t).b) := by simp only [extra,coeff]; fun_prop
  have hc : Continuous (fun t : ℝ => (extra t).c) := by simp only [extra,coeff]; fun_prop
  have h₁ := (ha.tendsto 0).comp width_limit
  have h₂ := (hb.tendsto 0).comp width_limit
  have h₃ := (hc.tendsto 0).comp width_limit
  exact ((tendsto_const_nhds.add (h₁.mul (ordinary 1 j))).add
    (h₂.mul (ordinary 2 j))).add (h₃.mul (ordinary 3 j))

theorem pivot_nonzero : pivot limitMatrix (extra 0) ≠ 0 := by
  rw [pivot_limit]
  norm_num

theorem approach (i j : Fin 5) :
    Tendsto (fun n => sequence n i j) atTop (𝓝 (boundary i j)) := by
  have ha := tendsto_const_nhds (x:=(basis 4 j:ℝ)) (f:=atTop (α:=ℕ))
  exact (ordinary i j).add ((ordinary i 4).mul
    ((ha.sub (projected j)).div (projected 4) pivot_nonzero))

theorem row_limit (i : Fin 5) :
    Tendsto (fun n => rowSize (sequence n i)) atTop (𝓝 (rowSize (boundary i))) :=
  tendsto_finset_sum _ fun j _ => (approach i j).abs

theorem combo_limit :
    Tendsto (fun n => rowSize (combination (sequence n))) atTop
      (𝓝 (rowSize (combination boundary))) :=
  tendsto_finset_sum _ fun j _ =>
    (((approach 1 j).add ((approach 2 j).div_const 4)).sub ((approach 3 j).div_const 28)).abs

theorem eventually_safe (hR : 2/contrast < R) :
    ∀ᶠ n in atTop, safeRows (sequence n) R := by
  have h : ∀ᶠ n in atTop, ∀ i, rowSize (sequence n i) < R :=
    eventually_all.mpr fun i => (row_limit i).eventually_lt_const ((limit_safe.1 i).trans_lt hR)
  filter_upwards [h,combo_limit.eventually_lt_const (limit_safe.2.trans_lt hR)] with n hn he
  exact ⟨fun i => (hn i).le,he.le⟩

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.ordinary
#print axioms Kasumi.Impact.Port.Optics.projected
#print axioms Kasumi.Impact.Port.Optics.pivot_nonzero
#print axioms Kasumi.Impact.Port.Optics.approach
#print axioms Kasumi.Impact.Port.Optics.row_limit
#print axioms Kasumi.Impact.Port.Optics.combo_limit
#print axioms Kasumi.Impact.Port.Optics.eventually_safe
