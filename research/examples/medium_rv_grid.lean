import medium_vf_grid_energy
import medium_vf_radial
import medium_vf_history_link

/-! A compression and re-expansion on every radial grid. The gas and
the exterior pressure use the translated time. The phase clock and the
sleeve drive start at physical time zero. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Radial Set Filter

variable (n : ℕ) {d : LoadModel} {c a κ β : ℝ}
  (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c)

def shifted (hk : 0 ≤ κ) (a : ℝ) : Model n :=
  { model n hd hb hc hk a with
    p := fun t => Radial.exterior d c a κ (t-1)
    regular := (exterior_smooth hd hc a κ).comp (contDiff_id.sub contDiff_const) }

def state (c a κ t : ℝ) : Phase n := (t, (sample n c a κ (t-1)).2)

include hc in
theorem shifted_good (ha : c/2 + 4*κ*c^2/3 < a) (hk : 0 ≤ κ) (t : ℝ) (ht : 0 ≤ t) :
    state n c a κ t ∈ admissible n := by
  intro i
  have hx := mul_le_mul_of_nonneg_left (node_le i) hc.le
  have hu := (show Odd 3 from ⟨1,rfl⟩).pow_le_pow.mpr (show (-1:ℝ) ≤ t-1 by linarith)
  have hv : 0 < Radial.invariant c a κ (t-1) (node i) := by
    unfold Radial.invariant
    linarith only [ha, hx, mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*κ*c^2 by positivity)]
  change 0 < V (sample n c a κ (t-1)) i ∧ _
  rw [sample_v]
  exact ⟨mul_pos (step_pos n) (scale_pos hc _), mul_pos hv (pow_pos (step_pos n) 2)⟩

theorem shifted_rate (hk : 0 ≤ κ) (a t : ℝ) :
    HasDerivAt (state n c a κ) (flow (shifted n hd hb hc hk a) (state n c a κ t)) t := by
  have hu := (second_rate (sample_rate n hd hb hc hk a (t-1))).scomp t
    ((hasDerivAt_id' t).sub_const 1)
  rw [one_smul] at hu
  exact (hasDerivAt_id' t).prodMk hu

theorem shifted_unique (ha : c/2 + 4*κ*c^2/3 < a) (hk : 0 ≤ κ) (hβ : 0 ≤ β) (s : ℝ) :
    Evolution (shifted n hd hb hc hk a) (state n c a κ 0) β s (state n c a κ) ∧
    ∀ y, Evolution (shifted n hd hb hc hk a) (state n c a κ 0) β s y →
      EqOn y (state n c a κ) (Ici 0) := by
  have path (T : ℝ) : Path (flow (shifted n hd hb hc hk a)) (admissible n)
      (state n c a κ 0) T (state n c a κ) :=
    ⟨rfl, fun t ht => ⟨shifted_good n hc ha hk t ht.1, shifted_rate n hd hb hc hk a t⟩⟩
  have he : Evolution (shifted n hd hb hc hk a) (state n c a κ 0) β s (state n c a κ) :=
    ⟨fun T _ => path T,
      fun t ht => match_power _ rfl (path t) hβ s (right_mem_Icc.mpr ht),
      fun t ht => work_identity _ rfl (path t) hβ s (right_mem_Icc.mpr ht)⟩
  exact ⟨he, fun _ hy => forward_unique _ _ _ _ hy he⟩

variable (hk : 0 ≤ κ) (a : ℝ)

theorem shifted_five (β s t : ℝ) :
    five (shifted n hd hb hc hk a) β s (state n c a κ t) = powers d c κ β s (t-1) :=
  sample_five n hd hb hc hk a β s (t-1)

theorem shifted_accumulated (β s t : ℝ) (i : Fin 5) :
    accumulated (shifted n hd hb hc hk a) β s (state n c a κ) t i =
      ∫ r in (0:ℝ)..t, powers d c κ β s (r-1) i := by
  simp only [accumulated, shifted_five]

theorem shifted_warmed (t : ℝ) (ht : 0 ≤ t) :
    warmed (shifted n hd hb hc hk a) (state n c a κ) t t =
      2*κ*c^2 * ∫ r in (-1:ℝ)..(t-1), r^2 / scale c r := by
  have he (r : ℝ) : heatBulk (shifted n hd hb hc hk a) (state n c a κ r) =
      2*κ*c^2 * ((r-1)^2 / scale c (r-1)) := by
    change heatBulk (model n hd hb hc hk a) (sample n c a κ (r-1)) = _
    rw [sample_heat]
    ring
  rw [warmed_eq _ (right_mem_Icc.mpr ht)]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun r : ℝ => r^2 / scale c r) 1, zero_sub]

include hc in
theorem shifted_endpoint (t : ℝ) :
    (∑ i, (K (state n c a κ t) i - K (state n c a κ 0) i) / V (state n c a κ t) i) =
      2*κ*c^2 * ((1+(t-1)^3)/(3*scale c (t-1))) := by
  have he (i : Fin (n+1)) :
      (K (state n c a κ t) i - K (state n c a κ 0) i) / V (state n c a κ t) i =
        step n * (4*κ*c^2 * ((1+(t-1)^3)/(3*scale c (t-1)))) := by
    change _ / V (sample n c a κ (t-1)) i = _
    rw [sample_v]
    simp only [K, state, sample, Radial.invariant]
    have hs := (step_pos n).ne'
    have hv := (scale_pos hc (t-1)).ne'
    field_simp
    ring
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, show ((n:ℝ)+1)*step n = 1/2 from node_last n]
  ring

/-- The endpoint diagnostic minus the integrated bulk power is independent
of the mesh and of the pressure offset. -/
theorem shifted_bias (t : ℝ) (ht : 0 ≤ t) :
    HeatPath.bias (shifted n hd hb hc hk a) (state n c a κ 0) (state n c a κ) t t =
      2*κ*c^2 * ((1+(t-1)^3)/(3*scale c (t-1)) -
        ∫ r in (-1:ℝ)..(t-1), r^2 / scale c r) := by
  rw [HeatPath.bias, shifted_endpoint n hc a t, shifted_warmed n hd hb hc hk a t ht, mul_sub]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_good
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_unique
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_five
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_accumulated
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_warmed
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_endpoint
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.shifted_bias
