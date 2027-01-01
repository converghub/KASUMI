import bath_piston

/-! A storage estimate for two different runs. An affine bound in the
local quadratic energies avoids charging the maximum amplitude on every
ray throughout its layer. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

theorem slice_energy {u v : Flow} {m t : ℝ}
    (hu : ∀ i, Box 0 1 1 (u i)) (hv : ∀ i, Box 0 1 1 (v i))
    (ht : t ∈ slab) (h1 : storeE u t ≤ 32/315) (h2 : storeE v t ≤ 32/315)
    (hd : ∀ i, ∀ x ∈ slab, |u i t x - v i t x| ≤ m) :
    |storeE u t - storeE v t| ≤ 1.11*m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hd 0 0 ⟨le_rfl,zero_le_one⟩)
  have pointwise (a b : ℝ) (h : |a-b| ≤ m) :
      |a^2/2-b^2/2| ≤ m*(2.5*(a^2/2+b^2/2)+0.1) := by
    have hj : |(a+b)/2| ≤ 2.5*(a^2/2+b^2/2)+0.1 := by
      apply abs_le.mpr
      constructor
      · nlinarith only [sq_nonneg (a+0.2),sq_nonneg (b+0.2)]
      · nlinarith only [sq_nonneg (a-0.2),sq_nonneg (b-0.2)]
    rw [show a^2/2-b^2/2 = (a-b)*((a+b)/2) by ring,abs_mul]
    exact mul_le_mul h hj (abs_nonneg _) hm
  let F (w : Flow) (i : Idx) (x : ℝ) := w i t x ^2 / 2
  have side (w : Flow) (hw : ∀ i, Box 0 1 1 (w i)) (i : Idx) :
      IntervalIntegrable (F w i) volume 0 1 :=
    (((slice (hw i) ht).pow 2).div_const 2).intervalIntegrable_of_Icc zero_le_one
  have layer (i : Idx) :
      |(∫ x in (0:ℝ)..1, F u i x) - ∫ x in (0:ℝ)..1, F v i x| ≤
      m*(2.5*((∫ x in (0:ℝ)..1, F u i x) + ∫ x in (0:ℝ)..1, F v i x)+0.1) := by
    have a := side u hu i
    have b := side v hv i
    have c := ((a.add b).const_mul 2.5).add (intervalIntegrable_const (c := (0.1:ℝ)))
    rw [← intervalIntegral.integral_sub a b]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    refine (intervalIntegral.integral_mono_on zero_le_one (a.sub b).abs
      (c.const_mul m) (fun x hx => pointwise _ _ (hd i x hx))).trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((a.add b).const_mul 2.5) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add a b,
      intervalIntegral.integral_const]
    simp
  unfold storeE at *
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => layer i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,mul_comm 1.11 m]
  apply mul_le_mul_of_nonneg_left _ hm
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Idx,nsmul_eq_mul,F]
  linarith only [h1,h2]

theorem packet_bound {d : Release.Branch} {β : ℝ} {A : ℝ → ℝ} {u : Flow}
    (hβ : β ∈ slab) (h : PacketRun d β A u) : Controlled u 0.625 := by
  rw [show (0.625:ℝ) = 1/2 + 1/8 by norm_num]
  apply uniform_estimate (mix_range d) (run_system h) (bounded_drive hβ h)
  intro i x hx
  rw [h.initial i x hx]
  have hp : |pulse x| ≤ 1/2 := by
    rw [abs_of_nonneg (pulse_range x hx).1]
    exact (pulse_range x hx).2
  fin_cases i <;> first | exact hp | exact (show |(0:ℝ)| ≤ 1/2 by norm_num)

end Kasumi.Bath
end
#print axioms Kasumi.Bath.slice_energy
#print axioms Kasumi.Bath.packet_bound
