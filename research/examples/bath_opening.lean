import bath_selection

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d e : Branch} {p q : ℝ → ℝ} {u v : Flow} {β γ t : ℝ}

theorem energy_packet (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    storeE u t ≤ 32/315 := by
  have hf := (temp_range hβ h.rays ht).1
  rw [temp,heatIn,packet_energy] at hf
  linarith only [hf]

theorem gross_ceiling (d : Branch) (u : Flow) (ht : t ∈ slab)
    (ha : shockInput d t ≤ 0.035*t) : temp d u t ≤ 0.137 := by
  have hs : 0 ≤ storeE u t := Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  rw [temp,heatIn,packet_energy]
  linarith only [ha,ht.2,hs]

theorem kinetic_ceiling (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab)
    (ha : shockInput d t ≤ 0.035*t) : kinetic q t ≤ 0.00015*t := by
  have hg := gross_ceiling d u ht ha
  have hq := (piston_bounds hβ h).1 t ht
  have hu : q t ≤ 0.137*t/8 := by
    linarith only [hq.2,mul_le_mul_of_nonneg_left hg ht.1]
  unfold kinetic
  linarith only [pow_le_pow_left₀ hq.1 hu 2,mul_le_mul_of_nonneg_left ht.2 ht.1,ht.1]

theorem opening_gap (hβ : β ∈ slab) (hγ : γ ∈ slab) (h : Piston d β q u) (k : Piston e γ p v)
    (hh : ∀ s ∈ slab, 0.0026*s-0.00012 ≤ remaining d q u s - remaining e p v s) :
    0.0000466 ≤ shift q 1 - shift p 1 := by
  let f := fun t : ℝ => 0.0026*t - 0.00012
  let g := fun t : ℝ => 0.0026*t^2/16 - 0.00012*t/8
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hs (s : ℝ) (hs : s ∈ slab) : g s ≤ q s - p s := by
    have hi := ((heat_cont (net_cont (shockInput_cont d) h.cont) packet h.rays.solves.cont).mono
      (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
    have hj := ((heat_cont (net_cont (shockInput_cont e) k.cont) packet k.rays.solves.cont).mono
      (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
    have ha := intervalIntegral.integral_mono_on hs.1 (hf.intervalIntegrable _ _)
      (hi.sub hj) (fun _ hx => hh _ ⟨hx.1,hx.2.trans hs.2⟩)
    have hb : (∫ r in (0:ℝ)..s, f r) = 8*g s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 8*g t)
        _ (hf.intervalIntegrable _ _)]
      · norm_num [g]
      intro r _
      have hr := hasDerivAt_id' r
      apply (((((hr.pow 2).const_mul 0.0026).div_const 16).sub
        ((hr.const_mul 0.00012).div_const 8)).const_mul 8).congr_deriv
      norm_num [f]
      ring
    rw [hb,intervalIntegral.integral_sub hi hj] at ha
    rw [piston_push hβ h hs,piston_push hγ k hs]
    rw [← sub_div,le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
    exact ha
  rw [shift,shift,← intervalIntegral.integral_sub (h.cont.intervalIntegrable _ _)
    (k.cont.intervalIntegrable _ _)]
  refine le_trans ?_ (intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
    ((h.cont.sub k.cont).intervalIntegrable _ _) hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => 0.0026*t^3/48 - 0.00012*t^2/16) _ (hg.intervalIntegrable _ _)]
  · norm_num
  intro r _
  have hr := hasDerivAt_id' r
  apply ((((hr.pow 3).const_mul 0.0026).div_const 48).sub
    (((hr.pow 2).const_mul 0.00012).div_const 16)).congr_deriv
  norm_num [g]
  ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.energy_packet
#print axioms Kasumi.Bath.gross_ceiling
#print axioms Kasumi.Bath.kinetic_ceiling
#print axioms Kasumi.Bath.opening_gap
