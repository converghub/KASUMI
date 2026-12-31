import ImpactReinforcedLaboratory
import ImpactReinforcedInterpolation

/-! The exact shear experiments can be infinite and nonadaptive in
addition to the finite adaptive survey. Only accumulation at zero shear
breaks the ambiguity. Equality of a single traction component then
suffices. Away from zero even the complete constitutive germs agree. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig tilt stretchJ angle)

def shearTests (T : Set ℝ) :=
  {F | ∃ J G t, t ∈ T ∧ testShear (tilt J G) t = F}

theorem shear_level (k J G t : ℝ) :
    (discrepancy k).W (testShear (tilt J G) t) = k*t^2 + k/2*t^4 := by
  rw [discrepancy_value,shear_mismatch]
  simp [contract,Fin.sum_univ_three]
  ring

variable {T : Set ℝ} {r : Rig} {S : Material} {w ε : ℝ} {α : Type}

theorem shear_separated {k : ℝ} (hk : 0 < k) (ht : ¬ Accumulates T 0) :
    Separated (discrepancy k) (shearTests T) := by
  rw [Accumulates,Metric.mem_closure_iff] at ht
  push_neg at ht
  obtain ⟨d,hd,hs⟩ := ht
  refine ⟨k*d^2,by positivity,?_⟩
  rintro _ ⟨J,G,t,ht,rfl⟩ hn
  rw [shear_level] at hn ⊢
  have h₀ : t ≠ 0 := by rintro rfl; simp at hn
  have h₁ := hs t ⟨ht,h₀⟩
  rw [dist_comm,Real.dist_eq,sub_zero] at h₁
  have h₂ := sq_le_sq.mpr (show |d| ≤ |t| by rw [abs_of_pos hd]; exact h₁)
  exact (mul_le_mul_of_nonneg_left h₂ hk.le).trans (le_add_of_nonneg_right (by positivity))

def SameShear (r : Rig) (T : Set ℝ) (S : Material) :=
  ∀ J G t, t ∈ T → reply r S (testShear (tilt J G) t) =
    reply r (baseline r) (testShear (tilt J G) t)

theorem calibration_preserves (plan : Laboratory r → Survey α) (ht : ¬ Accumulates T 0)
    (hw : weight r ≤ w) (hε : 0 < ε) :
    ∃ S, Twin r w S ∧ Close S (baseline r) ε ∧ SameShear r T S ∧
      laboratory r S = laboratory r (baseline r) ∧ report r plan S = report r plan (baseline r) := by
  rcases hw.eq_or_lt with he|he
  · subst w
    refine ⟨baseline r,base_twin r,fun X => ?_,fun _ _ _ _ => rfl,rfl,rfl⟩
    simpa only [sub_self,abs_zero,norm_zero,add_zero] using hε
  obtain ⟨U,hu,h₀⟩ := support_finite r (baseline r) (plan (laboratory r (baseline r)))
  have hs := separated_union (separated_finite (discrepancy_physical r.d.stiffness) hu)
    (shear_separated r.d.stiffness ht)
  obtain ⟨A,ha,hc⟩ := calibrate_gap r he hε hs
  refine ⟨A,ha,hc.close,fun J G t h => reply_eq hc (.inr ⟨J,G,t,h,rfl⟩),laboratory_eq ha,?_⟩
  rw [report,report,laboratory_eq ha]
  exact h₀ _ (fun _ h => reply_eq hc (.inl h))

theorem shear_recovery (h : Twin r w S) (ht : Accumulates T 0)
    {x : X} (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (j : Bool)
    (hp : ∀ t ∈ T, probe S (tilt (stretchJ r j) (angle r.d x)) t =
      probe (baseline r) (tilt (stretchJ r j) (angle r.d x)) t) : w = weight r := by
  have hd : UniqueDiffWithinAt ℝ T 0 := uniqueDiffWithinAt_iff_accPt.mpr
    (accPt_principal_iff_nhdsWithin.mpr (mem_closure_iff_nhdsWithin_neBot.mp ht))
  let F := tilt (stretchJ r j) (angle r.d x)
  have hz : probe S F 0 = probe (baseline r) F 0 := by
    rw [(probe_germ h hx hy j).eq_of_nhds,(probe_germ (base_twin r) hx hy j).eq_of_nhds]
    simp [gain]
  have h₀ := (tangent_reading h hx hy j).hasDerivWithinAt.derivWithin hd
  have h₁ := ((tangent_reading (base_twin r) hx hy j).hasDerivWithinAt.congr hp hz).derivWithin hd
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (mul_right_cancel₀ r.d.stiffness.ne' (h₀.symm.trans h₁))


theorem shear_forced (h : Twin r w S) (ht : Accumulates T 0) (hs : SameShear r T S) :
    w = weight r := by
  have hx : station r ∈ Rail.domain r.d :=
    (rail_window (r := r)).inside (Rail.contains (window_pos r) (by norm_num) (by norm_num))
  refine shear_recovery h ht hx (station_solid r).le false ?_
  intro t h₀
  exact congrArg (fun u : Reply => u.1.2 1 0)
    (hs (stretchJ r false) (angle r.d (station r)) t h₀)

theorem shear_criterion (plan : Laboratory r → Survey α) (hε : 0 < ε) :
    (∃ S, Twin r w S ∧ Close S (baseline r) ε ∧ SameShear r T S ∧
      laboratory r S = laboratory r (baseline r) ∧ report r plan S = report r plan (baseline r)) ↔
      weight r ≤ w ∧ (Accumulates T 0 → w = weight r) := by
  constructor
  · rintro ⟨A,h,_,hs,_⟩
    exact ⟨h.lower,fun ht => shear_forced h ht hs⟩
  rintro ⟨hw,h⟩
  by_cases ht : Accumulates T 0
  · rw [h ht]
    refine ⟨baseline r,base_twin r,fun X => ?_,fun _ _ _ _ => rfl,rfl,rfl⟩
    simpa only [sub_self,abs_zero,norm_zero,add_zero] using hε
  exact calibration_preserves plan ht hw hε

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_level
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_separated
#print axioms Kasumi.Impact.Atlas.Reinforced.calibration_preserves
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_recovery
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_forced
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_criterion
