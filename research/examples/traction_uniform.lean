import reaction_material
import traction_rate

/-! Uniform control of a moving test layer near the initial time. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m : Motion} {b : Body} {H : Vec → ℝ} {v : Vec → Vec}

theorem tube {P : ℝ × Vec → Prop}
    (h : ∀ x ∈ b.region, ∀ᶠ z in 𝓝 ((0 : ℝ),x), P z) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ b.region, P (t,x) := by
  obtain ⟨u,w,hu,_,hz,hw,hs⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) b.compact
    (isOpen_interior (s := {z | P z})) (by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      have ht0 : t = 0 := ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (h x hx))
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ u := hu.mem_nhds (hz (mem_singleton (0 : ℝ)))
  exact he.mono fun t ht x hx => interior_subset (hs (show (t,x) ∈ u ×ˢ w from ⟨ht,hw hx⟩))

theorem small {F : ℝ × Vec → ℝ}
    (hf : ∀ x ∈ b.region, ContinuousAt F (0,x) ∧ F (0,x) = 0)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ b.region, |F (t,x)| ≤ e := by
  refine tube (P := fun z => |F z| ≤ e) fun x hx => ?_
  exact ((hf x hx).1.abs.eventually_lt (continuousAt_const (y := e))
    (by simpa only [(hf x hx).2,abs_zero] using he)).mono fun _ h => h.le

theorem close (b : Body) (hc : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2))
    (hi : m.pos 0 = id) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ b.region, dist (m.pos t x) x < r := by
  refine tube (P := fun z => dist (m.pos z.1 z.2) z.2 < r) fun x _ => ?_
  exact (hc.dist continuous_snd).continuousAt.eventually_lt continuousAt_const
    (by simpa only [hi,id_eq,dist_self] using hr)

def timeSlope (F : ℝ × Vec → ℝ) (z : ℝ × Vec) : ℝ := fderiv ℝ F z (1,0)

theorem slope_at {F : ℝ × Vec → ℝ} (hf : ContDiff ℝ 1 F) (t : ℝ) (x : Vec) :
    HasDerivAt (fun s => F (s,x)) (timeSlope F (t,x)) t :=
  (hf.differentiable le_rfl (t,x)).hasFDerivAt.comp_hasDerivAt
    (f := fun u => (u,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem slope_cont {F : ℝ × Vec → ℝ} (hf : ContDiff ℝ 1 F) : Continuous (timeSlope F) :=
  (hf.continuous_fderiv le_rfl).clm_apply continuous_const

theorem travel (b : Body) (hc : ContDiff ℝ 2 (fun p : ℝ × Vec => m.pos p.1 p.2))
    (hi : m.pos 0 = id) (hH : ContDiff ℝ 1 H) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ b.region,
      |H (m.pos t x) - H x| ≤ D*t/2 := by
  let F := fun z : ℝ × Vec => H (m.pos z.1 z.2)
  have hf : ContDiff ℝ 1 F := hH.comp (hc.of_le (by norm_num))
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod b.compact
    ).exists_bound_of_continuousOn (slope_cont hf).continuousOn
  refine ⟨2*(|M|+1), by positivity, ?_⟩
  intro t ht x hx
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun u => F (u,x))
    (fun u => timeSlope F (u,x)) ht.1
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun u _ => slope_at hf u x)
  have hl := hM (s,x) ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,hx⟩
  rw [Real.norm_eq_abs,he,sub_zero,abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1] at hl
  simp only [F,hi,id_eq] at hl
  exact hl.trans (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) ht.1.le,ht.1])

theorem jac_cont (hc : ContDiff ℝ 2 (fun z : ℝ × Vec => m.pos z.1 z.2)) :
    Continuous (fun z : ℝ × Vec => m.J z.1 z.2) := by
  have hf (i j : Axis) : Continuous (fun z : ℝ × Vec => m.F z.1 z.2 i j) := by
    have he (z : ℝ × Vec) :
        m.F z.1 z.2 i j = fderiv ℝ (Function.uncurry m.pos) z (0,Pi.single j 1) i := by
      change fderiv ℝ (m.pos z.1) z.2 (Pi.single j 1) i = _
      rw [(Evolve.Solid.slice (u := m.pos) (t := z.1) (a := z.2)
        (hc.differentiable (by norm_num) z)).fderiv]
      rfl
    simp_rw [he]
    exact (continuous_apply i).comp ((hc.continuous_fderiv (by norm_num)).clm_apply
      (continuous_const (y := ((0,Pi.single j 1) : ℝ × Vec))))
  simp only [Motion.J,jac,Matrix.det_fin_three,Matrix.of_apply]
  fun_prop

theorem spatial_cont (hv : ContDiff ℝ 1 v) (i j : Axis) :
    Continuous (fun y => spatial v y i j) :=
  (continuous_apply i).comp ((hv.continuous_fderiv le_rfl).clm_apply
    (continuous_const (y := (Pi.single j 1 : Vec))))

theorem work_cont (hc : ContDiff ℝ 2 (fun z : ℝ × Vec => m.pos z.1 z.2))
    (hv : ContDiff ℝ 1 v) : Continuous (fun z : ℝ × Vec => m.tension v z.1 z.2) :=
  continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ =>
    (tensor_smooth m hc i j).continuous.mul ((spatial_cont hv i j).comp hc.continuous)

theorem pressure_cont (b : Body) (c : ℝ)
    (hc : ContDiff ℝ 2 (fun z : ℝ × Vec => m.pos z.1 z.2))
    (hi : m.pos 0 = id) (hv : ContDiff ℝ 1 v) (x : Vec) :
    ContinuousAt (fun z : ℝ × Vec => m.traction b c v z.1 z.2) (0,x) := by
  have hj : m.J 0 x = 1 := by
    change jac (spatial (m.pos 0) x) = 1
    simp [hi,spatial_id,jac,Matrix.det_fin_three,eye]
  have ht : Continuous (fun z : ℝ × Vec => trace (spatial v (m.pos z.1 z.2))) :=
    continuous_finset_sum Finset.univ fun i _ => (spatial_cont hv i i).comp hc.continuous
  have he : ContinuousAt (fun z : ℝ × Vec => exterior b.pressure c z.1) (0,x) := by
    unfold exterior dilation
    refine continuousAt_const.div₀ ?_ (by norm_num)
    fun_prop
  have hh : ContinuousAt (fun z : ℝ × Vec => b.pressure / m.J z.1 z.2) (0,x) :=
    continuousAt_const.div₀ (jac_cont hc).continuousAt (show m.J 0 x ≠ 0 by rw [hj]; norm_num)
  exact (hh.sub (he.mul (jac_cont hc).continuousAt)).mul ht.continuousAt

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.tube
#print axioms Kasumi.FreeBoundary.Traction.small
#print axioms Kasumi.FreeBoundary.Traction.close
#print axioms Kasumi.FreeBoundary.Traction.slope_at
#print axioms Kasumi.FreeBoundary.Traction.slope_cont
#print axioms Kasumi.FreeBoundary.Traction.travel
#print axioms Kasumi.FreeBoundary.Traction.jac_cont
#print axioms Kasumi.FreeBoundary.Traction.spatial_cont
#print axioms Kasumi.FreeBoundary.Traction.work_cont
#print axioms Kasumi.FreeBoundary.Traction.pressure_cont
