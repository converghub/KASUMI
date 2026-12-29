import ImpactCylinderRimEnvelope

/-! The countable decoder uses only the known chamber design and the
terminal weight. No information about initial amplitude enters it. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p T a b ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

def limitBook (hp : 0 < p) (hb : Band c a b) (T : ℝ) (N : ℕ) (s : ℝ)
    (y : CappedView c p a b → ℝ) :=
  liftHeat T N s (idealDecode p (limitSignal v hp hb y))

theorem row_ceiling (hp : 0 < p) (i : Fin 5) : rowCost p i ≤ globalFloor p := by
  by_cases hi : i = 0
  · subst i
    exact le_max_left _ _
  exact (row_dominated hp i hi).trans (le_max_right _ _)

theorem ideal_error (hp : 0 < p) (x y : Channels) (hε : 0 ≤ ε)
    (hy : ∀ j, |y j - idealSignal p x j| ≤ ε) (i : Fin 5) :
    |idealDecode p y i - x i| ≤ globalFloor p * ε := by
  have he := congrFun (ideal_inverse hp x) i
  rw [← he,idealDecode,idealDecode,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_ceiling hp i) hε)
  rw [← ideal_norm hp i,div_mul_eq_mul_div,Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)

theorem global_upper (hp : 0 < p) (hb : Band c a b) (hε : 0 ≤ ε)
    (hn : 0 < N) (hw : Relax.Admissible 1 w N) (hs : implicitUnit T N ≤ |w N|) :
    globalRisk r f c v p T a b ε N w (limitBook v hp hb T N (w N)) (globalFloor p*ε) := by
  intro q g hq y hy
  have hh := hq.admissible
  rw [(solver_book g v hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _)) hn hw).2]
  exact (lift_distance hh.start hn hs (hw.2 N le_rfl) _ _).mpr
    (ideal_error hp _ _ hε (limit_error g v hp hb hh hy))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.row_ceiling
#print axioms Kasumi.Impact.Atlas.Cylinder.ideal_error
#print axioms Kasumi.Impact.Atlas.Cylinder.global_upper
