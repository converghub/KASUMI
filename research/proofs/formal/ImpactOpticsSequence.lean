import ImpactOpticsBudget

/-! A fixed countable list of five-channel scans realizes the optimal continuous-limit error even if the observation errors oscillate without converging. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

open Filter
open scoped Topology


def first := eventually_atTop.1 eventually_fits |>.choose
def depth (k : ℕ) := k + first

theorem deep (k : ℕ) : Fits (depth k) :=
  (eventually_atTop.1 eventually_fits).choose_spec (depth k) (Nat.le_add_left _ _)

theorem deeper : Tendsto depth atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_add_right k first) tendsto_id

def finalSignal (p : ℝ) := measureFive limitMatrix (extra 0) p

theorem bounded_shape (p : ℝ) (x : Heat) (j : Fin 5) :
    Continuous (fun z : LensExact.Triple =>
      measureFive (atPoints z) (extra z.1) p x j) := by
  fin_cases j <;> simp [measureFive,replaceLast,simulate,extra,atPoints,coeff] <;> fun_prop

theorem signal_limit (hp : 0 < p) (c : Atlas.Rim.Arc) (x : Heat) (j : Fin 5) :
    Tendsto (fun k => lensDesign c (optics (deep k) hp) x j) atTop
      (𝓝 (finalSignal p x j)) := by
  simp only [sees,finalSignal,←show atPoints ideal = limitMatrix from parameter_limit]
  exact ((bounded_shape p x j).tendsto ideal).comp (converge.comp deeper)

def longHeat (p : ℝ) (z : ℕ → Heat) :=
  recoverHeat (adjusted limitMatrix (extra 0) p) p (fun j => limsup (fun k => z k j) atTop)

theorem long_bound (hp : 0 < p) (hT : 0 < T) {z : ℕ → Heat} {c : Atlas.Rim.Arc}
    (hy : ∀ k j, |z k j-lensDesign c (optics (deep k) hp) x j| ≤ ε) (d : Grid) (i : Fin 8) :
    |lift (meshStep T d.n) d.m d.n d.j (longHeat p z) i -
      lift (meshStep T d.n) d.m d.n d.j x i| ≤ globalFloor p*ε :=
  boundary_risk hp hT (fun j =>
    limsup_accuracy (signal_limit hp c x j) (fun k => hy k j)) d i

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.deep
#print axioms Kasumi.Impact.Port.Optics.deeper
#print axioms Kasumi.Impact.Port.Optics.bounded_shape
#print axioms Kasumi.Impact.Port.Optics.signal_limit
#print axioms Kasumi.Impact.Port.Optics.long_bound
