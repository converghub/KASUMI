import release_loss
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Full axial energy change per unit reference area. The test is one
on every moving front and ray, so all intermediate fluxes cancel. -/
noncomputable section
namespace Kasumi.Antiplane
open Kasumi.Transmission Kasumi.Release Set

def powerOnly : Mix := ⟨0,0,1⟩

def axialChange (b : Branch) (z : Probe) :=
  afterPair b powerOnly z (1-hit b) - pairing powerOnly z (start edge) 0

def axialSupply := -(P x * U)

structure Covers (b : Branch) (z : Probe) : Prop where
  core : ∀ X, X ≤ 1 → z.φ X = 1
  early : ∀ t ∈ Icc (0:ℝ) (hit b), ∀ f ∈ pattern b edge, z.φ (point f t) = 1
  gas : ∀ s ∈ Icc (0:ℝ) (1-hit b), ∀ f ∈ gasWaves b edge, z.φ (point f s) = 1
  body : ∀ t ∈ Icc (hit b) 1, ∀ f ∈ solidWaves b, z.φ (point f t) = 1

theorem plateau (M : ℝ) : ∃ z : Probe, ∀ X ≤ M, z.φ X = 1 := by
  let g := fun t : ℝ => 2 * max (t-M) 0
  have hc : Continuous g := by unfold g; fun_prop
  refine ⟨⟨fun X => ∫ t in X..(M+1), g t, fun X => -g X, M+1, hc.neg,
    fun X => intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable X (M+1))
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt,
    intervalIntegral.integral_same⟩, ?_⟩
  intro X hX
  change (∫ t in X..(M+1), g t) = 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable X M) (hc.intervalIntegrable M (M+1))]
  have hzero : (∫ t in X..M, g t) = 0 := by
    rw [intervalIntegral.integral_of_le hX]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [g,max_eq_right (sub_nonpos.mpr ht.2)]
  have hd : ∀ t ∈ uIcc M (M+1),
      HasDerivAt (fun s : ℝ => (s-M)^2) (g t) t := by
    rw [uIcc_of_le (show M ≤ M+1 by linarith)]
    intro t ht
    simpa [g,max_eq_left (sub_nonneg.mpr ht.1)] using
      (((hasDerivAt_id' t).sub_const M).pow 2)
  rw [hzero,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

theorem bound_tracks (fs : List Front) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ f ∈ fs, point f t ≤ M := by
  induction fs with
  | nil => exact ⟨1,le_rfl,by simp⟩
  | cons f fs ih =>
    obtain ⟨M,hM,h⟩ := ih
    refine ⟨max M (f.origin + |f.d|), hM.trans (le_max_left _ _),?_⟩
    intro t ht a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_max_of_le_right (add_le_add_left
        ((mul_le_mul_of_nonneg_right (le_abs_self a.d) ht.1).trans
          (mul_le_of_le_one_right (abs_nonneg _) ht.2)) _)
    · exact le_max_of_le_left (h t ht a ha)

theorem covered (b : Branch) : ∃ z : Probe, Covers b z := by
  obtain ⟨M,hM,h⟩ := bound_tracks (pattern b edge ++ gasWaves b edge ++ solidWaves b)
  obtain ⟨z,hz⟩ := plateau M
  obtain ⟨hl,hr⟩ := (arrival b).1
  refine ⟨z,fun X hX => hz X (hX.trans hM),?_,?_,?_⟩
  · intro t ht f hf
    exact hz _ (h t ⟨ht.1,by linarith only [ht.2,hr]⟩ f (by simp [hf]))
  · intro t ht f hf
    exact hz _ (h t ⟨ht.1,by linarith only [ht.2,hl]⟩ f (by simp [hf]))
  · intro t ht f hf
    exact hz _ (h t ⟨by linarith only [ht.1,hl],ht.2⟩ f (by simp [hf]))

theorem front_supply {fs : List Front} {l r : Trace} {z : Probe} {t : ℝ}
    (hj : joined l r fs) (hz : ∀ f ∈ fs, z.φ (point f t) = 1) :
    rate powerOnly z fs t = flux powerOnly l - flux powerOnly r - heatRate fs := by
  induction fs generalizing l with
  | nil =>
    change l = r at hj
    simp [rate,heatRate,hj]
  | cons f fs ih =>
    have h := ih hj.2 (fun v hv => hz v (List.mem_cons_of_mem f hv))
    change production powerOnly z f t + rate powerOnly z fs t =
      _ - (f.heat + heatRate fs)
    rw [h,production,flux_integral,hz f List.mem_cons_self,hj.1]
    simp only [powerOnly]
    ring

theorem fan_supply {b : Branch} {z : Probe} (hz : Covers b z)
    {s : ℝ} (hs : s ∈ Icc 0 (1-hit b)) :
    fanRate b edge powerOnly z s = flux powerOnly (fluid (offset b) (lo b)) -
      flux powerOnly (fluid (offset b) (hi b)) := by
  have h := (fan_profile b powerOnly (r := hi b) ⟨(lo_spec b).1.2.le,le_rfl⟩).2
  calc
    _ = ∫ r in lo b..hi b, -(fluxSlope powerOnly (offset b) r) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (lo_spec b).1.2.le]
      intro r hr
      dsimp only
      rw [flux_integral,hz.core _ (le_trans
        ((transmitted_order b hs).2.1 r hr).2.le zero_le_one)]
      ring
    _ = _ := by rw [intervalIntegral.integral_neg]; linarith only [h]

theorem constant_work {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, f t = c) :
    (∫ t in a..b, f t) = (b-a)*c := by
  calc
    _ = ∫ _ in a..b, c := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact hc
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]

theorem axial_work {b : Branch} {z : Probe} (hz : Covers b z) :
    axialChange b z + thinHeat b = axialSupply := by
  have ht : hit b ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [(arrival b).1.1],by linarith only [(arrival b).1.2]⟩
  have hs := sub_nonneg.mpr ht.2
  have h := transmitted_balance b powerOnly z (s := 1-hit b) ⟨hs,le_rfl⟩
  have h₁ := constant_work ht.1
    (fun t ht => front_supply (connected b edge) (hz.early t ht))
  have h₂ : (∫ t in (0:ℝ)..(1-hit b),
      rate powerOnly z (gasWaves b edge) t + fanRate b edge powerOnly z t) =
      (1-hit b-0)*(flux powerOnly gasState - flux powerOnly (fluid (offset b) (hi b)) -
        heatRate (gasWaves b edge)) := by
    apply constant_work hs
    intro t ht
    dsimp only
    rw [front_supply (connected_after b edge).1 (hz.gas t ht),fan_supply hz ht]
    ring
  have h₃ := constant_work ht.2
    (fun t ht => front_supply (connected_after b edge).2 (hz.body t ht))
  rw [add_sub_cancel,h₁,h₂,h₃] at h
  rw [axialChange,← h,thinHeat,axialSupply]
  simp only [powerOnly,flux,gasState,far]
  ring

theorem axial_balance (b : Branch) :
    ∃ z : Probe, Covers b z ∧ axialChange b z + thinHeat b = axialSupply := by
  obtain ⟨z,hz⟩ := covered b
  exact ⟨z,hz,axial_work hz⟩

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.plateau
#print axioms Kasumi.Antiplane.bound_tracks
#print axioms Kasumi.Antiplane.covered
#print axioms Kasumi.Antiplane.front_supply
#print axioms Kasumi.Antiplane.fan_supply
#print axioms Kasumi.Antiplane.constant_work
#print axioms Kasumi.Antiplane.axial_work
#print axioms Kasumi.Antiplane.axial_balance
