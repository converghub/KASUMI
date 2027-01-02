import medium_gc_energy

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material MeasureTheory Set Filter Metric
open scoped Topology NNReal

/-- Positive upper volume density at a label. The useful radii may be sparse. -/
def Thick (b : Body) (p : Vec) : Prop :=
  ∃ c > (0:ℝ), ∀ s > (0:ℝ), ∃ r ∈ Set.Ioc (0:ℝ) s, c * r^3 ≤ b.vol.real (Metric.ball p r)

variable {b : Body} {p : Vec}

/-- An interior cone of arbitrary aperture suffices. Only the segments from
the label to one interior ball are needed. -/
theorem thick_cone {q : Vec} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ v ∈ ball q ρ, ∀ u ∈ Ioc (0:ℝ) 1, (1-u) • p + u • v ∈ b.region) :
    Thick b p := by
  let D := ρ + dist q p
  have hD : 0 < D := add_pos_of_pos_of_nonneg hρ dist_nonneg
  have hv : 0 < volume.real (ball (0 : Vec) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨ρ^3 * volume.real (ball (0 : Vec) 1) / D^3,by positivity,?_⟩
  intro s hs
  let u := min (s / D) 1
  have hu : 0 < u := lt_min (div_pos hs hD) zero_lt_one
  let y := (1-u) • p + u • q
  have hy : dist y p = u * dist q p := by
    rw [dist_eq_norm,show y - p = u • (q - p) by unfold y; module,
      norm_smul, Real.norm_of_nonneg hu.le, dist_eq_norm]
  have hb : ball y (u * ρ) ⊆ ball p (u * D) ∩ b.region := by
    intro x hx
    rw [mem_ball] at hx
    constructor
    · rw [mem_ball]
      exact (dist_triangle x y p).trans_lt (by rw [hy]; unfold D; linarith)
    · let v := u⁻¹ • (x - y) + q
      have hv' : v ∈ ball q ρ := by
        rw [mem_ball,dist_eq_norm,show v - q = u⁻¹ • (x-y) by unfold v; abel,
          norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu).le, inv_mul_lt_iff₀ hu, ← dist_eq_norm]
        exact hx
      have hx' : (1-u) • p + u • v = x := by
        unfold v
        rw [smul_add,smul_inv_smul₀ hu.ne']
        unfold y
        abel
      exact hx' ▸ h v hv' u ⟨hu,min_le_right ..⟩
  refine ⟨u*D,⟨mul_pos hu hD,(le_div_iff₀ hD).mp (min_le_left ..)⟩,?_⟩
  rw [Body.vol,measureReal_restrict_apply measurableSet_ball]
  refine le_trans ?_ (measureReal_mono hb ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne)
  have hd : Module.finrank ℝ Vec = 3 := by simp [Vec, Axis, Module.finrank_pi]
  simp only [measureReal_def]
  rw [Measure.addHaar_ball_of_pos volume y (mul_pos hu hρ),hd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  apply le_of_eq
  field_simp
  ring

theorem thick_of_convex_subset {K : Set Vec} (hc : Convex ℝ K) (hs : K ⊆ b.region)
    (hp : p ∈ K) (hi : (interior K).Nonempty) : Thick b p := by
  obtain ⟨q,hq⟩ := hi
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  exact thick_cone hρ fun v hv u hu => hs (hc hp (hb hv) (sub_nonneg.mpr hu.2)
    hu.1.le (sub_add_cancel ..))

theorem thick_interior (hp : p ∈ interior b.region) : Thick b p := by
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have h := mem_ball_self (x:=p) hρ
  exact thick_of_convex_subset (convex_ball p ρ) hb h ⟨p,by rwa [isOpen_ball.interior_eq]⟩

theorem thick_convex (hc : Convex ℝ b.region) (hp : p ∈ b.region) : Thick b p :=
  thick_of_convex_subset hc (Subset.refl _) hp
    (closure_nonempty_iff.mp ⟨p,b.full hp⟩)
end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.thick_cone
#print axioms Kasumi.FreeBoundary.Medium.Global.thick_of_convex_subset
#print axioms Kasumi.FreeBoundary.Medium.Global.thick_interior
#print axioms Kasumi.FreeBoundary.Medium.Global.thick_convex
