import grid_history_integral

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- The small positive shift is removed at the endpoint. This allows
zero initial error even if the stiffness has a nontrivial kernel. -/
theorem derivative_bound {q q' p : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 h)) (hp : ContinuousOn p (Icc 0 h))
    (hn : ∀ s ∈ Icc 0 h, 0 ≤ q s)
    (hd : ∀ s ∈ interior (Icc 0 h), HasDerivWithinAt q (2*q' s) (interior (Icc 0 h)) s)
    (hb : ∀ s ∈ Icc 0 h, q' s ≤ Real.sqrt (q s) * p s)
    (hu : ∀ s ∈ Icc 0 h, 0 ≤ p s)
    (ht : t ∈ Icc 0 h) :
    Real.sqrt (q t) ≤ Real.sqrt (q 0) + ∫ s in (0:ℝ)..t, p s := by
  have hh := ht.1.trans ht.2
  let A (s : ℝ) := ∫ r in (0:ℝ)..s, p r
  have ac : ContinuousOn A (Icc 0 h) := continuous_primitive hh hp
  have hs (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (q t + ε) ≤ Real.sqrt (q 0 + ε) + A t := by
    have hm : MonotoneOn (fun s => A s - Real.sqrt (q s + ε)) (Icc 0 h) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
        (ac.sub (hq.add continuousOn_const).sqrt) ?_ ?_
        (f' := fun s => p s - 2*q' s / (2*Real.sqrt (q s + ε)))
      · intro s hsi
        have k := (add_pos_of_nonneg_of_pos (hn s (interior_subset hsi)) hε).ne'
        exact (primitive_rate hp hsi).hasDerivWithinAt.sub (((hd _ hsi).add_const ε).sqrt k)
      intro s hsi
      have hj := interior_subset hsi
      have k := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hn _ hj) hε)
      have hs := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le : q s ≤ q s + ε)) (hu _ hj)
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith only [hb s hj,hs]
    have hv := hm (left_mem_Icc.mpr hh) ht ht.1
    have hA : A 0 = 0 := by simp [A]
    dsimp only at hv
    rw [hA] at hv
    linarith only [hv]
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv (x : ℝ) : Tendsto (fun ε => Real.sqrt (x+ε)) (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt x)) :=
    by simpa only [add_zero] using (tendsto_const_nhds (x:=x) |>.add hi).sqrt
  exact le_of_tendsto_of_tendsto (hv (q t)) ((hv (q 0)).add (tendsto_const_nhds (x:=A t)))
    (eventually_mem_nhdsWithin.mono hs)

def stored (g : Mesh I R) (y : ℝ → State I) (C t : ℝ) :=
  C + g.square (y t) + 2 * loss g t y

theorem stored_bound (hy : Trial g h (fun _ => 0) y z) (hc : 0 ≤ C)
    (ht : t ∈ Icc 0 h) :
    Real.sqrt (stored g y C t) ≤ Real.sqrt (C + g.square (y 0)) + spend g t z := by
  have hh := ht.1.trans ht.2
  have cy := trial_continuous hy
  have p := continuous_dissipation g cy
  have cp := continuous_integrand g hy.1
  have cq : ContinuousOn (stored g y C) (Icc 0 h) :=
    (continuousOn_const.add ((continuous_square g).comp_continuousOn cy)).add
      (continuousOn_const.mul (continuous_primitive hh p))
  have lower (s : ℝ) (hs : s ∈ Icc 0 h) : g.square (y s) ≤ stored g y C s :=
    (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (loss_nonneg g hs.1 y)))
  have atZero : stored g y C 0 = C + g.square (y 0) := by simp [stored,loss]
  rw [← atZero]
  refine derivative_bound (q' := fun s => mixed g (y s) (z s)) cq cp
    (fun s hs => (g.square_nonneg _).trans (lower s hs)) ?_ ?_
    (fun _ _ => Real.sqrt_nonneg _) ht
  · intro s hs
    have d := (work hy (interior_subset hs)).mono interior_subset
    have a := ((primitive_rate p hs).hasDerivWithinAt
      (s := interior (Icc 0 h))).const_mul (2:ℝ)
    exact ((d.const_add C).add a).congr_deriv (by ring)
  intro s hs
  exact (mixed_le g _ _).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (lower s hs)) (Real.sqrt_nonneg _))

theorem shared_bound (hx : Trace g h f x) (hy : Trial g h f y z) (hc : 0 ≤ C)
    (ht : t ∈ Icc 0 h) :
    Real.sqrt (C + g.square (y t - x t) + 2*loss g t (y-x)) ≤
      Real.sqrt (C + g.square (y 0 - x 0)) + spend g t z :=
  by simpa only [stored, Pi.sub_apply] using stored_bound (difference hx hy) hc ht

theorem energy_loss (hx : Trace g h f x) (hy : Trial g h f y z) (ht : t ∈ Icc 0 h) :
    g.square (y t - x t) + 2*loss g t (y-x) ≤
      (g.energyNorm (y 0 - x 0) + spend g t z)^2 := by
  have hs := shared_bound hx hy le_rfl ht (C := 0)
  rw [zero_add,zero_add] at hs
  have ha := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (add_nonneg (g.square_nonneg _)
    (mul_nonneg (by norm_num) (loss_nonneg g ht.1 _)))] at ha
  exact ha

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.derivative_bound
#print axioms Kasumi.Grid.Mesh.History.stored_bound
#print axioms Kasumi.Grid.Mesh.History.shared_bound
#print axioms Kasumi.Grid.Mesh.History.energy_loss
