import PressureExactBlock

/-! Use the doubled block system only at singularity-prone endpoints. Clipping the parameter or regularizing the storages would change the question. -/
namespace Kasumi.PressureExact
open PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (c : Engine a) {t : ℚ}

def pressure (t : ℚ) :=
  if t=0 then adjustedQ c a.s₀ a.s₁
  else if t=1 then adjustedQ c a.s₁ a.s₀
  else solveQ c.cache (action c (storage a t)) (netQ c a.u)

theorem left_pressure :
    embed (pressure c 0)=adjusted (first a) (last a) (embed a.u) := by
  rw [pressure,if_pos rfl,adjusted_embed c (left_data a) (right_data a)]

theorem right_pressure :
    embed (pressure c 1)=adjusted (last a) (first a) (embed a.u) := by
  rw [pressure,if_neg one_ne_zero,if_pos rfl,adjusted_embed c (right_data a) (left_data a)]

theorem open_pressure (h₀ : (0:ℝ)<t) (h₁ : (t:ℝ)<1) :
    embed (pressure c t)=exactTrial (first a) (last a) (embed a.u) t := by
  have ht : (t:ℝ) ∈ Domain := ⟨h₀.le,h₁.le⟩
  have hl : t≠0 := by exact_mod_cast h₀.ne'
  have hr : t≠1 := by exact_mod_cast h₁.ne
  rw [pressure,if_neg hl,if_neg hr,solve_embed c (path_data a t ht),exactTrial,dif_pos ht]

theorem pressure_solves (ht : (t:ℝ) ∈ Domain) :
    Solves (interpolate (first a) (last a) ht) (embed a.u) (embed (pressure c t)) := by
  by_cases h₀ : t=0
  · subst t
    have hg : interpolate (first a) (last a) ht=first a := by simp [interpolate,convex]
    rw [left_pressure,hg]
    exact (adjusted_correct (first a) (last a) (embed a.u) (layouts a)).1
  by_cases h₁ : t=1
  · subst t
    have hg : interpolate (first a) (last a) ht=last a := by
      simp [interpolate,convex,first,last]
    rw [right_pressure,hg]
    exact (adjusted_correct (last a) (first a) (embed a.u) ⟨rfl,rfl⟩).1
  rw [pressure,if_neg h₀,if_neg h₁,solve_embed c (path_data a t ht)]
  exact solved ..

theorem supporting_pressure (ht : (t:ℝ) ∈ Domain) (hp : PeakAt (objective a) t)
    (b : ℝ) (hb : b ∈ Domain) :
    (b-t)*rate (first a) (last a) (embed a.p) (embed (pressure c t)) ≤ 0 := by
  by_cases h₀ : t=0
  · subst t
    rw [Rat.cast_zero] at hp
    rw [Rat.cast_zero,sub_zero,left_pressure]
    exact mul_nonpos_of_nonneg_of_nonpos hb.1
      ((left_maximum _ _ (layouts a) (weights a) _ _
        (adjusted_correct (first a) (last a) (embed a.u) (layouts a))).mp hp)
  by_cases h₁ : t=1
  · subst t
    rw [Rat.cast_one] at hp
    rw [Rat.cast_one,right_pressure]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.2)
      ((right_maximum _ _ (layouts a) (weights a) _ _
        (adjusted_correct (last a) (first a) (embed a.u) ⟨rfl,rfl⟩)).mp hp)
  have hl := lt_of_le_of_ne ht.1 (by exact_mod_cast Ne.symm h₀)
  have hr := lt_of_le_of_ne ht.2 (by exact_mod_cast h₁)
  rw [open_pressure c hl hr]
  have hz := (zero_iff_peak _ _ (layouts a) (weights a) _ _ hl hr).mpr hp
  rw [directionAt] at hz
  rw [hz,mul_zero]

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.left_pressure
#print axioms Kasumi.PressureExact.right_pressure
#print axioms Kasumi.PressureExact.open_pressure
#print axioms Kasumi.PressureExact.pressure_solves
#print axioms Kasumi.PressureExact.supporting_pressure
