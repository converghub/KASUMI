import ImpactGridBoxRatio
import ImpactGridBoxBarrier

/-!
All six weights of the open-cell comparator. The duration check is the full domain
of the certificate. The positive time coefficient uses its own lower barrier.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Factors where
  cut : Box
  exact : Box
  gain : Box
  speed : Box
  damping : Box
  net : Box
  deriving DecidableEq

structure Covers (T : ℚ) (d : Grid) (s : Factors) : Prop where
  cut : Holds s.cut (Port.cut (meshStep T d.n))
  exact : Holds s.exact (Port.exactGain (meshStep T d.n) d.n)
  gain : Holds s.gain (Port.gain (meshStep T d.n) d.n d.j)
  speed : Holds s.speed (Port.speed (meshStep T d.n) d.n)
  damping : Holds s.damping (Port.damping (meshStep T d.n) d.n d.j)
  net : Holds s.net (Port.net (meshStep T d.n) d.n d.j)

def gridCut (p : ℕ) (T : ℚ) (d : Grid) (ht : 0 < T) :=
  cutAt p (step T d) (step_pos ht d)

def minimumRate (T : ℚ) (d : Grid) : ℚ := step T d / (2*(1+step T d)^2)

def netFactor (p : ℕ) (T : ℚ) (d : Grid) (ht : 0 < T) :=
  let v := sub (finiteGain p T d) (gridCut p T d ht)
  if 2 ≤ d.j then (⟨max (minimumRate T d) v.lo,v.hi⟩ : Box) else v

def timeFactor (p : ℕ) (T : ℚ) (d : Grid) (ht : 0 < T) : Box :=
  let c := gridCut p T d ht
  restrict (max (minimumRate T d) (step T d/2*c.lo)) (min (step T d) 1) (sub (implicitGain p T d) c)

def weights (p : ℕ) (T : ℚ) (d : Grid) (ht : 0 < T) : Factors :=
  ⟨gridCut p T d ht, implicitGain p T d, finiteGain p T d,
    timeFactor p T d ht, attenuation p T d ht, netFactor p T d ht⟩

def factors (p : ℕ) (T : ℚ) (d : Grid) : Option Factors :=
  if h : 0 < T ∧ T ≤ 100 then some (weights p T d h.1) else none

theorem gridCut_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (gridCut p T d ht) (Port.cut (meshStep T d.n)) := by
  rw [←cast_step]
  exact cutAt_holds p _ (step_max ht hu d)

theorem rate_eq (T : ℚ) (d : Grid) : (minimumRate T d:ℝ) = margin (meshStep T d.n) := by
  simp [minimumRate,margin,cast_step]

theorem rate_pos (ht : 0 < T) (d : Grid) : 0 < minimumRate T d := by
  have h := step_pos ht d
  unfold minimumRate
  positivity

theorem netFactor_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (netFactor p T d ht) (Port.net (meshStep T d.n) d.n d.j) := by
  have he := sub_holds (finiteGain_holds p ht hu d) (gridCut_holds p ht hu d)
  have eq : Port.gain (meshStep T d.n) d.n d.j - cut (meshStep T d.n) =
      net (meshStep T d.n) d.n d.j := (net_eq _ _ _).symm
  rw [eq] at he
  simp only [netFactor]
  split
  · rename_i hj
    refine ⟨?_,he.2⟩
    rw [Rat.cast_max,rate_eq]
    exact max_le (all_steps (cast_pos ht d) d.steps hj) he.1
  exact he

theorem timeFactor_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (timeFactor p T d ht) (Port.speed (meshStep T d.n) d.n) := by
  have hh := cast_pos ht d
  have hc := gridCut_holds p ht hu d
  obtain ⟨hl,hu'⟩ := speed_bounds hh d.steps
  have he := sub_holds (implicitGain_holds p ht hu d) hc
  rw [exactGain,add_sub_cancel_right] at he
  refine restrict_holds he ?_ (hu'.le.trans ?_)
  · rw [Rat.cast_max,rate_eq]
    refine max_le (speed_margin hh d.steps) (le_trans ?_ hl)
    rw [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,cast_step]
    exact mul_le_mul_of_nonneg_left hc.1 (by positivity)
  rw [Rat.cast_min,cast_step,Rat.cast_one]

theorem weights_cover (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Covers T d (weights p T d ht) := by
  refine ⟨gridCut_holds p ht hu d,implicitGain_holds p ht hu d,finiteGain_holds p ht hu d,
    timeFactor_holds p ht hu d,attenuation_holds p ht hu d,netFactor_holds p ht hu d⟩

theorem factors_some (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    factors p T d = some (weights p T d ht) := by
  rw [factors,dif_pos ⟨ht,hu⟩]

theorem factors_iff (p : ℕ) (T : ℚ) (d : Grid) :
    (∃ s, factors p T d = some s) ↔ 0 < T ∧ T ≤ 100 := by
  unfold factors
  split <;> simp_all

theorem factors_holds {s : Factors} (ht : 0 < T) (hu : T ≤ 100)
    (he : factors p T d = some s) : Covers T d s := by
  rw [factors_some p ht hu d,Option.some.injEq] at he
  exact he ▸ weights_cover p ht hu d

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.gridCut_holds
#print axioms Kasumi.Impact.Port.GridBox.rate_eq
#print axioms Kasumi.Impact.Port.GridBox.rate_pos
#print axioms Kasumi.Impact.Port.GridBox.netFactor_holds
#print axioms Kasumi.Impact.Port.GridBox.timeFactor_holds
#print axioms Kasumi.Impact.Port.GridBox.weights_cover
#print axioms Kasumi.Impact.Port.GridBox.factors_some
#print axioms Kasumi.Impact.Port.GridBox.factors_iff
#print axioms Kasumi.Impact.Port.GridBox.factors_holds
