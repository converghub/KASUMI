import grid_history_dual

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

theorem continuous_primitive {q : ℝ → ℝ} (hh : 0 ≤ h) (hq : ContinuousOn q (Icc 0 h)) :
    ContinuousOn (fun s => ∫ r in (0:ℝ)..s, q r) (Icc 0 h) := by
  rw [← uIcc_of_le hh] at hq ⊢
  exact intervalIntegral.continuousOn_primitive_interval hq.integrableOn_uIcc

theorem primitive_rate {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 h))
    (ht : t ∈ interior (Icc 0 h)) :
    HasDerivAt (fun s => ∫ r in (0:ℝ)..s, q r) (q t) t := by
  have k := interior_subset ht
  have i : ContinuousOn q (uIcc 0 t) := by
    rw [uIcc_of_le k.1]
    exact hq.mono (Icc_subset_Icc_right k.2)
  exact intervalIntegral.integral_hasDerivAt_right i.intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_interior
      (hq.mono interior_subset) _ ht)
    (hq.continuousAt (mem_interior_iff_mem_nhds.mp ht))

variable (g)

theorem continuous_square : Continuous (fun u => g.square u) := by
  unfold square row
  fun_prop

theorem continuous_power : Continuous (fun u => g.power u) := by
  unfold power row
  fun_prop

theorem continuous_heat (k : Fin 4) : Continuous (fun u => g.heat k u) := by
  unfold heat row
  apply continuous_finset_sum
  intro r _
  by_cases hr : g.channel r = k
  · simp only [hr, if_true]
    fun_prop
  simp only [hr, if_false]
  exact continuous_const

theorem continuous_integrand (hz : ContinuousOn z (Icc 0 h)) :
    ContinuousOn (fun s => g.energyNorm (z s)) (Icc 0 h) :=
  ((continuous_square g).comp_continuousOn hz).sqrt

theorem continuous_dissipation (hx : ContinuousOn x (Icc 0 h)) :
    ContinuousOn (fun s => g.power (x s).2) (Icc 0 h) :=
  (continuous_power g).comp_continuousOn hx.snd

theorem spend_nonneg (hh : 0 ≤ h) (z : ℝ → State I) : 0 ≤ spend g h z :=
  intervalIntegral.integral_nonneg hh fun _ _ => Real.sqrt_nonneg _

theorem loss_nonneg (hh : 0 ≤ h) (x : ℝ → State I) : 0 ≤ loss g h x :=
  intervalIntegral.integral_nonneg hh fun _ _ => g.power_nonneg _

theorem dose_nonneg (hh : 0 ≤ h) (k : Fin 4) (x : ℝ → State I) : 0 ≤ dose g h k x :=
  intervalIntegral.integral_nonneg hh fun _ _ => g.heat_nonneg _ _

theorem power_integrable (hh : 0 ≤ h) (hx : ContinuousOn x (Icc 0 h)) :
    IntervalIntegrable (fun t => g.power (x t).2) volume 0 h := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hh]
  exact continuous_dissipation g hx

theorem heat_integrable (hh : 0 ≤ h) (hx : ContinuousOn x (Icc 0 h)) (k : Fin 4) :
    IntervalIntegrable (fun t => g.heat k (x t).2) volume 0 h := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hh]
  exact (continuous_heat g k).comp_continuousOn hx.snd

theorem total_loss (hh : 0 ≤ h) (hx : ContinuousOn x (Icc 0 h)) :
    ∑ k, dose g h k x = loss g h x := by
  unfold dose loss
  simp_rw [← power_split]
  exact (intervalIntegral.integral_finset_sum
    (f := fun k t => g.heat k (x t).2) fun k _ => heat_integrable g hh hx k).symm

theorem dose_le_loss (hh : 0 ≤ h) (hx : ContinuousOn x (Icc 0 h)) (k : Fin 4) :
    dose g h k x ≤ loss g h x := by
  rw [← total_loss g hh hx]
  exact Finset.single_le_sum (fun i _ => dose_nonneg g hh i x) (Finset.mem_univ k)

theorem spend_mono (hz : ContinuousOn z (Icc 0 h)) (ht : t ∈ Icc 0 h) :
    spend g t z ≤ spend g h z := by
  have ci := continuous_integrand g hz
  have i : ContinuousOn (fun s => g.energyNorm (z s)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact ci.mono (Icc_subset_Icc_right ht.2)
  have j : ContinuousOn (fun s => g.energyNorm (z s)) (uIcc t h) := by
    rw [uIcc_of_le ht.2]
    exact ci.mono (Icc_subset_Icc_left ht.1)
  unfold spend
  rw [← intervalIntegral.integral_add_adjacent_intervals i.intervalIntegrable j.intervalIntegrable]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht.2 fun _ _ => Real.sqrt_nonneg _)

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.continuous_primitive
#print axioms Kasumi.Grid.Mesh.History.primitive_rate
#print axioms Kasumi.Grid.Mesh.History.continuous_square
#print axioms Kasumi.Grid.Mesh.History.continuous_power
#print axioms Kasumi.Grid.Mesh.History.continuous_heat
#print axioms Kasumi.Grid.Mesh.History.continuous_integrand
#print axioms Kasumi.Grid.Mesh.History.continuous_dissipation
#print axioms Kasumi.Grid.Mesh.History.spend_nonneg
#print axioms Kasumi.Grid.Mesh.History.loss_nonneg
#print axioms Kasumi.Grid.Mesh.History.dose_nonneg
#print axioms Kasumi.Grid.Mesh.History.power_integrable
#print axioms Kasumi.Grid.Mesh.History.heat_integrable
#print axioms Kasumi.Grid.Mesh.History.total_loss
#print axioms Kasumi.Grid.Mesh.History.dose_le_loss
#print axioms Kasumi.Grid.Mesh.History.spend_mono
