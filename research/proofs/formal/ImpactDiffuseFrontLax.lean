import ImpactDiffuseFrontSpectrum

/-!
The incident branch is strictly supersonic relative to the front. The outgoing branch admits
exactly one characteristic below it, with a single longitudinal polarization. Speeds are
Eulerian.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Interface (Caloric)
open Interface.Germ (Agrees)

variable (D : Regime) (j : Bool) {u : Caloric} (s S : ℝ)

def acousticSpeed := stretchX D j * Real.sqrt (normalStiffness D (columnX D j))
def leading := velocity D j 0 - acousticSpeed D j
def speedRatio := (velocity D j 0 - D.speed)/acousticSpeed D j

theorem acoustic_pos : 0 < acousticSpeed D j :=
  mul_pos (stretch_pos D j) (Real.sqrt_pos.mpr (normal_positive D _ (stretch_pos D j)))

theorem leading_rate :
    crossingX (columnX D j) (velocity D j) (leading D j) =
      Real.sqrt (normalStiffness D (columnX D j)) := by
  rw [crossingX,leading,sub_sub_cancel,acousticSpeed]
  exact mul_div_cancel_left₀ _ (stretch_pos D j).ne'

theorem leading_mode (hg : Agrees (caloric D) u (columnX D j 0) s) :
    characteristic D u (columnX D j) (velocity D j) s (leading D j) := by
  rw [spectrum D _ _ _ _ (stretch_pos D j) hg,leading_rate]
  exact .inr (.inl (Real.sq_sqrt (normal_positive D _ (stretch_pos D j)).le))

theorem trace_relative :
    velocity D j 0 - D.speed = D.m*stretchX D j := add_sub_cancel_left _ _

theorem slower_iff : S ≤ D.speed ↔
    D.m ≤ crossingX (columnX D j) (velocity D j) S := by
  rw [crossingX,le_div_iff₀ (show 0 < columnX D j 0 from stretch_pos D j)]
  change _ ↔ D.m*stretchX D j ≤ _
  rw [← trace_relative]
  exact (sub_le_sub_iff_left _).symm

theorem incoming : normalStiffness D (columnX D false) = (3*D.c)^2 := by
  change D.k + 2*D.A/(1:ℝ)^3 = _
  rw [one_pow,div_one,D.acoustic]

theorem outgoing : D.m^2 < normalStiffness D (columnX D true) := D.downstream

theorem incident_speed : acousticSpeed D false = 3*D.c := by
  rw [acousticSpeed,incoming,Real.sqrt_sq (mul_pos (by norm_num) D.c_pos).le]
  exact one_mul _

theorem mach_identity : speedRatio D false = D.mach := by
  rw [speedRatio,trace_relative,incident_speed]
  rw [D.mass]
  change 3*D.c*D.mach * 1 / (3*D.c) = _
  rw [mul_one,mul_div_cancel_left₀ _ (mul_pos (by norm_num) D.c_pos).ne']

theorem subsonic : speedRatio D true < 1 := by
  have ht := Real.sqrt_lt_sqrt (sq_nonneg D.m) (outgoing D)
  rw [Real.sqrt_sq D.m_pos.le] at ht
  rw [speedRatio,trace_relative,div_lt_one (acoustic_pos D true),mul_comm D.m]
  exact mul_lt_mul_of_pos_left ht (stretch_pos D true)

theorem upstream_order (hg : Agrees (caloric D) u (columnX D false 0) s)
    (hm : characteristic D u (columnX D false) (velocity D false) s S) : D.speed < S := by
  by_contra! hn
  have hr := (slower_iff D false S).mp hn
  have ht : normalStiffness D (columnX D false) < D.m^2 :=
    (incoming D).trans_lt D.supersonic
  have hq := pow_le_pow_left₀ D.m_pos.le hr 2
  rcases (spectrum D _ _ _ _ (stretch_pos D false) hg).mp hm with h|h|h
  · linarith only [h,hr,D.m_pos]
  · exact (not_le.mpr ht) (h ▸ hq)
  exact (not_le.mpr D.shear) (h ▸ hq)

theorem behind : leading D true < D.speed := by
  have ht := (div_lt_one (acoustic_pos D true)).mp (subsonic D)
  unfold leading
  linarith only [ht]

theorem downstream_order (hg : Agrees (caloric D) u (columnX D true 0) s)
    (hm : characteristic D u (columnX D true) (velocity D true) s S) :
    S = leading D true ∨ D.speed < S := by
  by_cases hn : S ≤ D.speed
  · left
    have hr := (slower_iff D true S).mp hn
    have hq := pow_le_pow_left₀ D.m_pos.le hr 2
    rcases (spectrum D _ _ _ _ (stretch_pos D true) hg).mp hm with h|h|h
    · linarith only [h,hr,D.m_pos]
    · have hw := Real.sqrt_sq (D.m_pos.le.trans hr)
      rw [h,← leading_rate,crossingX,crossingX] at hw
      exact (sub_right_inj.mp (div_left_inj' (stretch_pos D true).ne' |>.mp hw)).symm
    exact False.elim ((not_le.mpr D.shear) (h ▸ hq))
  exact Or.inr (lt_of_not_ge hn)

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.acoustic_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.leading_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.leading_mode
#print axioms Kasumi.Impact.Atlas.DiffuseFront.trace_relative
#print axioms Kasumi.Impact.Atlas.DiffuseFront.slower_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.incoming
#print axioms Kasumi.Impact.Atlas.DiffuseFront.outgoing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.incident_speed
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mach_identity
#print axioms Kasumi.Impact.Atlas.DiffuseFront.subsonic
#print axioms Kasumi.Impact.Atlas.DiffuseFront.upstream_order
#print axioms Kasumi.Impact.Atlas.DiffuseFront.behind
#print axioms Kasumi.Impact.Atlas.DiffuseFront.downstream_order
