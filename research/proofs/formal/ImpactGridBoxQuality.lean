import ImpactGridBoxFactors
import ImpactGridBoxSharp

/-!
Every valid duration is accepted. At every working precision the gain of an active
trial and the time error are strictly positive. The direct damping interval is
strictly negative through 32 sweeps. The net is strictly positive from the second
sweep onward.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Signed (d : Grid) (s : Factors) : Prop where
  cut : 0 < s.cut.lo
  exact : 0 < s.exact.lo
  active : 0 < d.j → 0 < s.gain.lo
  frozen : d.j = 0 → s.gain = point 0 ∧ s.net.hi < 0
  speed : 0 < s.speed.lo
  iteration : d.j ≤ 32 → s.damping.hi < 0
  net : 2 ≤ d.j → 0 < s.net.lo

theorem gridCut_positive (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    0 < (gridCut p T d ht).lo :=
  cutAt_pos p (step_pos ht d) (step_max ht hu d)

theorem gridCut_max (p : ℕ) (ht : 0 < T) (d : Grid) : (gridCut p T d ht).hi ≤ 1 :=
  (min_le_left _ _).trans (implicit_range (step_pos ht d)).2.le

theorem timeFactor_floor (p : ℕ) (ht : 0 < T) (d : Grid) :
    minimumRate T d ≤ (timeFactor p T d ht).lo :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem netFactor_floor (p : ℕ) (ht : 0 < T) (d : Grid) (hj : 2 ≤ d.j) :
    minimumRate T d ≤ (netFactor p T d ht).lo := by
  simp only [netFactor, if_pos hj]
  exact le_max_left _ _

theorem netFactor_frozen (p : ℕ) (ht : 0 < T) (d : Grid) (hj : d.j = 0) :
    netFactor p T d ht = neg (gridCut p T d ht) := by
  have h : ¬2 ≤ d.j := by omega
  simp only [netFactor,if_neg h,frozen_gain p T d hj,sub,point,zero_sub,neg]

theorem factors_signed {s : Factors} (ht : 0 < T) (hu : T ≤ 100)
    (he : factors p T d = some s) : Signed d s := by
  rw [factors_some p ht hu d,Option.some.injEq] at he
  subst s
  have hc := gridCut_positive p ht hu d
  refine ⟨hc,implicitGain_pos p ht hu d,finiteGain_pos p ht hu d,?_,
    (rate_pos ht d).trans_le (timeFactor_floor p ht d),attenuation_negative p ht hu d,
    fun hj => (rate_pos ht d).trans_le (netFactor_floor p ht d hj)⟩
  intro hj
  refine ⟨frozen_gain _ _ _ hj,?_⟩
  change (netFactor p T d ht).hi < 0
  rw [netFactor_frozen p ht d hj]
  exact neg_neg_of_pos hc

theorem total_factors (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    ∃ s, factors p T d = some s ∧ Covers T d s ∧ Signed d s := by
  have he := factors_some p ht hu d
  exact ⟨_,he,factors_holds ht hu he,factors_signed ht hu he⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.gridCut_positive
#print axioms Kasumi.Impact.Port.GridBox.gridCut_max
#print axioms Kasumi.Impact.Port.GridBox.timeFactor_floor
#print axioms Kasumi.Impact.Port.GridBox.netFactor_floor
#print axioms Kasumi.Impact.Port.GridBox.netFactor_frozen
#print axioms Kasumi.Impact.Port.GridBox.factors_signed
#print axioms Kasumi.Impact.Port.GridBox.total_factors
