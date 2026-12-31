import ImpactOpticsApproach

/-! Five ordinary C1 lenses. No singular measurement of a one-sided band limit is required on any device. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

open Filter
open scoped Topology


def Fits (n : ℕ) : Prop :=
  legal (LensExact.trial n) ∧ (width n:ℝ) ≤ 1/16 ∧ pivot (original n) (addon n) ≠ 0

theorem eventually_fits : ∀ᶠ n in atTop, Fits n := by
  have hd : Tendsto (fun n => pivot (original n) (addon n)) atTop
      (𝓝 (pivot limitMatrix (extra 0))) := projected 4
  filter_upwards [eventually_legal,width_limit.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/16),hd.eventually_ne pivot_nonzero] with n hn hq he
  exact ⟨hn,hq.le,he⟩

variable (hn : Fits n)

def supplement (hn : Fits n) : Shape where
  h := width n
  a := 1-3*(width n:ℝ)/2
  b := 9/8
  pos := by exact_mod_cast width_pos n
  floor := by rw [start]; linarith only [hn.2.1]
  left := by simp only [start,finish,low]; linarith
  right := by simp only [start,finish,high]; linarith only [hn.2.1]
  roof := by rw [finish]; linarith only [hn.2.1]

theorem geometry_eq : modes (shape hn.1) = original n := by
  rw [shape_modes,original,param]

theorem supplement_eq : modes (supplement hn) = addon n := rfl

include hn in
theorem original_ne : determinant (original n) ≠ 0 := by
  rw [←geometry_eq hn]
  exact shape_det hn.1

def optics (hn : Fits n) (hp : 0 < p) (i : Fin 5) :=
  if i = 4 then layout (supplement hn) hp 2 else layout (shape hn.1) hp i

theorem admissible (hp : 0 < p) (i : Fin 5) : withinCap p (optics hn hp i) := by
  unfold optics
  split <;> exact capped _ _ _

theorem sees (hp : 0 < p) (c : Atlas.Rim.Arc) (x : Heat) :
    lensDesign c (optics hn hp) x = measureFive (original n) (addon n) p x := by
  change _ = measureFive (modes (shape hn.1)) (modes (supplement hn)) p x
  rw [measureFive,←forward _ hp c,←forward _ hp c]
  funext i
  change lensForm c (optics hn hp i) x = _
  rw [optics,replaceLast]
  split <;> rfl

theorem inverse (hp : 0 < p) (c : Atlas.Rim.Arc) (x : Heat) :
    recoverHeat (adjusted (original n) (addon n) p) p (lensDesign c (optics hn hp) x) = x := by
  rw [sees hn hp]
  exact restored _ _ hp (original_ne hn) hn.2.2 x

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.eventually_fits
#print axioms Kasumi.Impact.Port.Optics.geometry_eq
#print axioms Kasumi.Impact.Port.Optics.supplement_eq
#print axioms Kasumi.Impact.Port.Optics.original_ne
#print axioms Kasumi.Impact.Port.Optics.admissible
#print axioms Kasumi.Impact.Port.Optics.sees
#print axioms Kasumi.Impact.Port.Optics.inverse
