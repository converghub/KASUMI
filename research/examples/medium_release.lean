import medium_collapse

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem quiet_force (S : System H) (hw : ∀ a, S.inlet.wind a = 0) :
    applied S 0 0 = 0 := by
  simp [applied,Port.load,Port.drag,hw,(Sweep.no_compression (le_refl 0)).1]

theorem shear_acceleration (S : System H) {q : H} {d : Vec → ℝ}
    (hs : simple S.L q d) (hw : ∀ a, S.inlet.wind a = 0)
    (ha : 0 < S.b.shear {x | d x ≠ 0}) {a : H}
    (hf : ∀ w, bilinear S.inertia a w + work S.L S.b q w = ⟪applied S 0 0,w⟫) :
    bilinear S.inertia a q < 0 := by
  have he := hf q
  rw [quiet_force S hw,inner_zero_left,work,shear_work S.L S.b hs] at he
  linarith only [he,shear_positive S.L S.b hs ha]

def sensor (c : ℝ) : Port ℝ where
  μ := Measure.dirac 0
  finite := inferInstance
  K := {0}
  compact := isCompact_singleton
  inside := by simp
  probe := fun _ => c
  smooth := contDiff_const
  wind := fun _ => 0
  regular := contDiff_const

def driven (b : Body) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (g : ℝ≥0) : System ℝ :=
  ⟨shearKernel f hf, b, sensor 1, (fun i => sensor (i.val+1)), g, g.coe_nonneg, baseline _ _⟩

theorem unit_mass (L : Kernel ℝ) (b : Body) (a : ℝ) :
    massForm L b a 1 = a * massForm L b 1 1 := by
  simp only [← massOp_apply]
  calc
    _ = massOp L b (a • (1:ℝ)) 1 := by rw [smul_eq_mul,mul_one]
    _ = _ := by rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem sensor_loss (c v : ℝ) : (sensor c).loss v = (v*c)^2 := by
  simp [sensor, Port.loss,RCLike.inner_apply]

theorem sensor_shock (v : ℝ) : (sensor 1).shock v = Reaction.heat (-v) := by
  simp [sensor,Port.shock,RCLike.inner_apply]

variable (b : Body) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (g : ℝ≥0)

theorem start_falls (hp : 0 < b.shear {x | deriv f (x 0) ≠ 0}) {x : ℝ → State ℝ}
    (hx : Weak (driven b f hf g) 1 0 0 x) :
    ∃ a < (0:ℝ), HasDerivAt (fun t => (x t).2.1) a 0 := by
  obtain ⟨a,hd,he⟩ := (hx.2 0 ⟨le_rfl,le_rfl⟩).2.2.1
  rw [hx.1] at he
  have hm := shear_acceleration (driven b f hf g) (simple_profile f hf)
    (fun _ => rfl) hp (a:=a) he
  change bilinear (baseline (shearKernel f hf) b) a 1 < 0 at hm
  rw [baseline_form,unit_mass] at hm
  refine ⟨a,?_,hd⟩
  by_contra! h
  exact not_le.mpr hm (mul_nonneg h ((sq_nonneg _).trans (mass_lower _ _ _)))

theorem below_zero {v : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt v a 0) (hv : v 0 = 0)
    (ha : a < 0) : ∃ b > (0:ℝ), ∀ t ∈ Ioo 0 b, v t < 0 := by
  obtain ⟨r,hr,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd.tendsto_slope_zero_right (Iio_mem_nhds ha))
  refine ⟨r,hr,fun t ht => ?_⟩
  have he : t⁻¹ • (v (0+t)-v 0) < 0 := hu ht
  rw [smul_eq_mul,zero_add,hv,sub_zero] at he
  exact neg_of_mul_neg_right he (inv_nonneg.mpr ht.1.le)

theorem hot (v : ℝ) (hv : v < 0) (z : Book) :
    (∀ i, 0 < (changes (driven b f hf g) v z).1 i) ∧
    0 < (changes (driven b f hf g) v z).2.1 := by
  constructor
  · intro i
    refine mul_pos (factor_positive _ _) ?_
    change 0 < (sensor ((i.val:ℝ)+1)).loss v
    rw [sensor_loss]
    exact sq_pos_of_ne_zero (mul_ne_zero hv.ne (by positivity))
  · change 0 < (sensor 1).shock v
    rw [sensor_shock]
    exact Reaction.heat_strict (neg_pos.mpr hv)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.quiet_force
#print axioms Kasumi.FreeBoundary.Medium.shear_acceleration
#print axioms Kasumi.FreeBoundary.Medium.unit_mass
#print axioms Kasumi.FreeBoundary.Medium.sensor_loss
#print axioms Kasumi.FreeBoundary.Medium.sensor_shock
#print axioms Kasumi.FreeBoundary.Medium.start_falls
#print axioms Kasumi.FreeBoundary.Medium.below_zero
#print axioms Kasumi.FreeBoundary.Medium.hot
