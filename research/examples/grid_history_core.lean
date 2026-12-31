import grid_system
import EvolveMotionFlow

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- One-sided rates at both ends of a closed time step. -/
def Trace (g : Mesh I R) (h : ℝ) (f : ℝ → Field I) (x : ℝ → State I) : Prop :=
  ∀ t ∈ Icc 0 h, HasDerivWithinAt x (g.rate (f t) (x t)) (Icc 0 h) t

/-- The first component of the defect may be nonzero. -/
def Trial (g : Mesh I R) (h : ℝ) (f : ℝ → Field I) (x z : ℝ → State I) : Prop :=
  ContinuousOn z (Icc 0 h) ∧
  ∀ t ∈ Icc 0 h, HasDerivWithinAt x (g.rate (f t) (x t) + z t) (Icc 0 h) t

def spend (g : Mesh I R) (h : ℝ) (z : ℝ → State I) :=
  ∫ t in (0 : ℝ)..h, g.energyNorm (z t)

def dose (g : Mesh I R) (h : ℝ) (k : Fin 4) (x : ℝ → State I) :=
  ∫ t in (0 : ℝ)..h, g.heat k (x t).2

def loss (g : Mesh I R) (h : ℝ) (x : ℝ → State I) :=
  ∫ t in (0 : ℝ)..h, g.power (x t).2

theorem trace_continuous (hx : Trace g h f x) : ContinuousOn x (Icc 0 h) :=
  fun t ht => (hx t ht).continuousWithinAt

theorem trial_continuous (hy : Trial g h f y z) : ContinuousOn y (Icc 0 h) :=
  fun t ht => (hy.2 t ht).continuousWithinAt

variable (g)

omit [Fintype R] in
theorem combine_row (u v : Field I) (a b : ℝ) (r : R) :
    g.row (a • u + b • v) r = a * g.row u r + b * g.row v r := by
  simp only [row, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem combine_load (u v : State I) (a b : ℝ) (i : I) :
    g.load (a • u + b • v).1 (a • u + b • v).2 i =
      a * g.load u.1 u.2 i + b * g.load v.1 v.2 i := by
  simp only [load, adj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    combine_row, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem combine_rate (u v : State I) (a b : ℝ) :
    g.rate 0 (a • u + b • v) = a • g.rate 0 u + b • g.rate 0 v := by
  refine Prod.ext rfl ?_
  funext i
  change ((0 : Field I) i - g.load _ _ i) / g.mass i = _
  rw [combine_load]
  simp only [rate, Pi.zero_apply, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def homogeneous : State I →ₗ[ℝ] State I where
  toFun := g.rate 0
  map_add' u v := by simpa using combine_rate g u v 1 1
  map_smul' a u := by simpa using combine_rate g u u a 0

theorem rate_sub (p : Field I) (u v : State I) :
    g.rate p u - g.rate p v = g.rate 0 (u-v) := by
  refine Prod.ext rfl ?_
  funext i
  have j := combine_load g u v 1 (-1) i
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at j
  simp only [rate, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.zero_apply]
  simp only [Prod.fst_sub, Prod.snd_sub] at j
  rw [j]
  ring

theorem spatial (q : ℝ → Field I) (d : ℝ) :
    EvolveMotion.Spatial (fun t => g.rate (q t))
      ‖(homogeneous g).toContinuousLinearMap‖₊ 0 d := by
  intro t _
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm, rate_sub, dist_eq_norm]
  exact (homogeneous g).toContinuousLinearMap.le_opNorm _

theorem exists_trace (hh : 0 ≤ h) (hf : ContinuousOn f (Icc 0 h)) (p : State I) :
    ∃ x, x 0 = p ∧ Trace g h f x := by
  have hv : EvolveMotion.Temporal (fun t => g.rate (f t)) 0 h := by
    intro u
    refine continuousOn_const.prodMk (continuousOn_pi.mpr ?_)
    intro i
    exact ((continuousOn_pi.mp hf i).sub continuousOn_const).div_const _
  exact EvolveMotion.exists_track hh (spatial g f h) hv p

variable {g}

theorem trace_unique (hx : Trace g h f x) (hy : Trace g h f y) (hi : x 0 = y 0) :
    EqOn x y (Icc 0 h) :=
  EvolveMotion.unique (spatial g f h) hx hy hi

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.trace_continuous
#print axioms Kasumi.Grid.Mesh.History.trial_continuous
#print axioms Kasumi.Grid.Mesh.History.combine_row
#print axioms Kasumi.Grid.Mesh.History.combine_load
#print axioms Kasumi.Grid.Mesh.History.combine_rate
#print axioms Kasumi.Grid.Mesh.History.rate_sub
#print axioms Kasumi.Grid.Mesh.History.spatial
#print axioms Kasumi.Grid.Mesh.History.exists_trace
#print axioms Kasumi.Grid.Mesh.History.trace_unique
