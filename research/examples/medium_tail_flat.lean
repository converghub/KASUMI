import medium_collapse

/-! The existing pressure energy rules out a vanishing determinant when
small volume ratios would extend over a patch of positive measure.
No additional compression stress enters the test law. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def UniformVolume (L : Kernel H) (b : Body) : Prop :=
  ∀ q : H, ∀ x ∈ b.region, ∀ y ∈ b.region, vol L q x = vol L q y

/-- The patch and factor may depend on the label. The determinant is
allowed to vary spatially and temporally. -/
def PatchControl (L : Kernel H) (b : Body) : Prop :=
  ∀ p ∈ b.region, ∃ D : Set Vec, 0 < b.vol.real D ∧ ∃ C > (0:ℝ),
    ∀ a ∈ Good L b.region, ∀ᵐ y ∂b.vol.restrict D, vol L a y ≤ C * vol L a p

theorem volume_positive {b : Body} (h : b.region.Nonempty) : 0 < b.vol.real univ := by
  have hi : (interior b.region).Nonempty := (h.mono b.full).of_closure
  have hp := (isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)
  rw [measureReal_def,Body.vol,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos hp.ne' b.compact.measure_ne_top

theorem uniform_patch {L : Kernel H} {b : Body} (hu : UniformVolume L b) :
    PatchControl L b := by
  intro p hp
  refine ⟨univ,volume_positive ⟨p,hp⟩,1,one_pos,fun a _ => ?_⟩
  rw [Measure.restrict_univ,one_mul]
  exact b.vol_inside.mono fun y hy => (hu a y hy p hp).le

theorem pressure_integrable (L : Kernel H) (b : Body) {a : H}
    (ha : a ∈ Good L b.region) :
    Integrable (fun X => b.pressure / vol L a X) b.vol := by
  have hc : Continuous (vol L a) := (smooth_vol L).continuous.comp
    (f:=fun p => (a,p)) (continuous_const.prodMk continuous_id)
  apply ContinuousOn.integrableOn_compact b.compact
  exact continuousOn_const.div hc.continuousOn (fun p hp => (ha p hp).ne')

theorem pressure_stored {L : Kernel H} {b : Body} {a : H} (ha : a ∈ Good L b.region) :
    (∫ X, b.pressure / vol L a X ∂b.vol) ≤ stored L b a := by
  have hi : Integrable (density L 0 b.pressure a) b.vol := by
    apply ContinuousOn.integrableOn_compact b.compact
    intro x hx
    exact ((smooth_density (L := L) (z := (a,x)) 0 b.pressure (ha x hx)).continuousAt.comp
      (show ContinuousAt (fun z => (a,z)) x from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hs : 0 ≤ ∫ x, density L 1 0 a x ∂b.shear :=
    integral_nonneg_of_ae (b.shear_inside.mono fun x hx =>
      density_nonnegative 1 0 zero_le_one le_rfl (ha x hx))
  refine le_trans ?_ (le_add_of_nonneg_right hs)
  refine integral_mono_ae (pressure_integrable L b ha) hi (b.vol_inside.mono fun p hp => ?_)
  simp only [density,quartic,zero_mul,zero_add,Sweep.root_cube]
  exact le_add_of_nonneg_right (mul_nonneg b.positive.le (ha p hp).le)

theorem patch_pressure {L : Kernel H} {b : Body} {a : H}
    (ha : a ∈ Good L b.region) {D : Set Vec} {J : ℝ} (hj : 0 < J)
    (hb : ∀ᵐ y ∂b.vol.restrict D, vol L a y ≤ J) :
    b.pressure * b.vol.real D ≤ J * stored L b a := by
  have hi := pressure_integrable L b ha
  have hpos : 0 ≤ᶠ[ae b.vol] fun y => b.pressure / vol L a y :=
    b.vol_inside.mono fun x hx => div_nonneg b.positive.le (ha x hx).le
  rw [mul_comm J]
  apply (div_le_iff₀ hj).mp
  refine le_trans ?_ ((setIntegral_le_integral (s:=D) hi hpos).trans
    (pressure_stored ha))
  rw [mul_comm b.pressure,mul_div_assoc,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_ae_restrict (integrable_const _).integrableOn hi.integrableOn
  filter_upwards [hb,ae_restrict_of_ae b.vol_inside] with x hl hx
  exact div_le_div_of_nonneg_left b.positive.le (ha x hx) hl

variable [CompleteSpace H] {S : System H} {q v : H} {T t s : ℝ} {x : ℝ → State H}

theorem stored_budget (hx : Weak S q v s x) (ht : t ∈ Icc 0 s) (hs : s ≤ T) :
    stored S.L S.b (x t).1 ≤ budget S q v T := by
  obtain ⟨hl,hshock,hr⟩ := losses hx ht
  have hh : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hshock
  have hk := (mul_nonneg S.inertia.pos.le (sq_nonneg ‖(x t).2.1‖)).trans
    (positive_form S.inertia (x t).2.1)
  have hw := (work_ceiling hx ht).trans (mul_le_mul_of_nonneg_right
    (ht.2.trans hs) S.inlet.cap_nonneg)
  have he := conserved hx ht
  unfold invariant energy at he
  unfold budget energy
  linarith only [he,hh,hk,hr,hw]

theorem pressure_budget (hx : Weak S q v T x) (ht : t ∈ Icc 0 T) :
    (∫ X, S.b.pressure / vol S.L (x t).1 X ∂S.b.vol) ≤ budget S q v T :=
  (pressure_stored (hx.2 t ht).1).trans (stored_budget hx ht le_rfl)

theorem uniform_floor (hu : UniformVolume S.L S.b)
    (hx : Weak S q v T x) (ht : t ∈ Icc 0 T) {p : Vec} (hp : p ∈ S.b.region) :
    S.b.pressure * S.b.vol.real univ ≤ vol S.L (x t).1 p * budget S q v T := by
  have hg := (hx.2 t ht).1
  refine (patch_pressure hg (hg p hp) ?_).trans
    (mul_le_mul_of_nonneg_left (stored_budget hx ht le_rfl) (hg p hp).le)
  rw [Measure.restrict_univ]
  exact S.b.vol_inside.mono fun y hy => (hu _ y hy p hp).le

theorem patch_horizon (hc : PatchControl S.L S.b)
    (hq : q ∈ Good S.L S.b.region) (v : H) (hT : 0 ≤ T) :
    ∃ x, Weak S q v T x := by
  apply continue_placement S hq v hT
  intro b hb y hy a ha p hp
  obtain ⟨D,hD,C,hC,hcomp⟩ := hc p hp
  have hf : Continuous (fun z => vol S.L z p) :=
    (smooth_vol S.L).continuous.comp (f:=fun z : H => (z,p))
      (continuous_id.prodMk (continuous_const (y:=p)))
  have hv : Tendsto (fun r => vol S.L (y r).1 p) (𝓝[<] b) (𝓝 (vol S.L a p)) :=
    (hf.tendsto a).comp ha
  have h0 : 0 ≤ vol S.L a p := by
    apply ge_of_tendsto hv
    filter_upwards [Ico_mem_nhdsLT hb.1] with r hr
    exact (((hy r hr).2 r (right_mem_Icc.mpr hr.1)).1 p hp).le
  have hbound : S.b.pressure * S.b.vol.real D ≤ C * vol S.L a p * budget S q v T := by
    apply ge_of_tendsto ((hv.const_mul C).mul_const (budget S q v T))
    filter_upwards [Ico_mem_nhdsLT hb.1] with r hr
    have hi := right_mem_Icc.mpr hr.1
    have hg := ((hy r hr).2 r hi).1
    have hj := mul_pos hC (hg p hp)
    exact (patch_pressure hg hj (hcomp _ hg)).trans
      (mul_le_mul_of_nonneg_left (stored_budget (hy r hr) hi (hr.2.le.trans hb.2)) hj.le)
  exact h0.lt_of_ne (by
    intro hz
    rw [← hz,mul_zero,zero_mul] at hbound
    exact not_le_of_gt (mul_pos S.b.positive hD) hbound)

theorem patch_path (hc : PatchControl S.L S.b) (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ x, ∀ T : ℝ, 0 ≤ T → Weak S q v T x := by
  have h : ∀ T : ℝ, 0 ≤ T → ∃ x, Weak S q v T x := fun _ => patch_horizon hc hq v
  simp_rw [weak_iff] at h ⊢
  exact assemble_path (field_lip S) h

theorem uniform_path (hu : UniformVolume S.L S.b) (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ x, ∀ T : ℝ, 0 ≤ T → Weak S q v T x :=
  patch_path (uniform_patch hu) hq v

theorem patch_unique (hc : PatchControl S.L S.b)
    (hq : q ∈ Good S.L S.b.region) (v : H) (hT : 0 ≤ T) :
    ∃! z : Icc (0:ℝ) T → State H,
      ∃ x, Weak S q v T x ∧ z = fun t : Icc (0:ℝ) T => x (t : ℝ) := by
  obtain ⟨x,hx⟩ := patch_horizon (S:=S) hc hq v hT
  refine ⟨fun t => x t,⟨x,hx,rfl⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  exact funext fun t => Medium.unique hy hx t.property

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.volume_positive
#print axioms Kasumi.FreeBoundary.Medium.Tail.uniform_patch
#print axioms Kasumi.FreeBoundary.Medium.Tail.pressure_integrable
#print axioms Kasumi.FreeBoundary.Medium.Tail.pressure_stored
#print axioms Kasumi.FreeBoundary.Medium.Tail.patch_pressure
#print axioms Kasumi.FreeBoundary.Medium.Tail.stored_budget
#print axioms Kasumi.FreeBoundary.Medium.Tail.pressure_budget
#print axioms Kasumi.FreeBoundary.Medium.Tail.uniform_floor
#print axioms Kasumi.FreeBoundary.Medium.Tail.patch_horizon
#print axioms Kasumi.FreeBoundary.Medium.Tail.patch_path
#print axioms Kasumi.FreeBoundary.Medium.Tail.uniform_path
#print axioms Kasumi.FreeBoundary.Medium.Tail.patch_unique
