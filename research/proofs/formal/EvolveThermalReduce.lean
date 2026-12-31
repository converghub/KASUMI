import EvolveThermal

/-! Converse reduction. The stationary mechanical constraints identify
the conservative energy current, whose time component is C¹. Continuity
upgrades the almost-everywhere balances to pointwise balances on the closed
box, including the endpoints, before integration along each time fibre. -/
noncomputable section
namespace Kasumi.General.Thermal
open Coupled MeasureTheory Filter Finset

theorem box_convex : Convex ℝ box := by
  intro x hx y hy a b ha hb hab
  have bound (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1) : a * u + b * v ≤ 1 := by
    calc
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
      _ = 1 := by simpa using hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    bound _ _ hx.2.1 hy.2.1, ?_⟩
  intro j
  change |a * x j.succ + b * y j.succ| ≤ 1
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact bound _ _ (hx.2.2 j) (hy.2.2 j)

theorem box_dense : box ⊆ closure (_root_.interior box) := by
  have hm : (_root_.interior box).Nonempty :=
    ⟨center (1/2), mem_interior_iff_mem_nhds.mpr (center_nhds (by norm_num) (by norm_num))⟩
  rw [box_convex.closure_interior_eq_closure_of_nonempty_interior hm]
  exact subset_closure

variable (p : Flow Unit Empty Axis)

theorem time_current (h : Medium p) (i : Axis) :
    (p.field () i).total 0 = (p.field () i).e := by
  obtain ⟨hρ,hv,_,hq,_,hW,_⟩ := h.mechanical i
  funext x
  simp [Bulk.Field.total, Bulk.Field.thermal, Bulk.Field.mass, Bulk.Field.kinetic,
    hρ, hv, hq, hW]

theorem space_current (h : Medium p) (i j : Axis) :
    (p.field () i).total j.succ = 0 := by
  obtain ⟨_,hv,_,hq,_,_,_⟩ := h.mechanical i
  funext x
  simp [Bulk.Field.total, Bulk.Field.thermal, Bulk.Field.mass, hv, hq]

theorem state_energy_c1 (h : Medium p) (i : Axis) : ContDiff ℝ 1 (p.field () i).e := by
  rw [← time_current p h i]
  exact h.solved.regular.energy i () 0

theorem energy_derivative (h : Medium p) (i : Axis) :
    Set.EqOn (dx 0 (p.field () i).e) (fun x => exchange x ((p.field () 0).e x) i) box := by
  have hi : ∀ᵐ x ∂volume.restrict box, Interior p () x := by
    simpa only [h.domain, geometry] using h.solved.interior ()
  have hc := (exchange_continuous i).comp
    (continuous_id.prodMk (state_energy_c1 p h 0).continuous)
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_
    (dx_cont (state_energy_c1 p h i) 0).continuousOn hc.continuousOn box_dense
  filter_upwards [hi, ae_restrict_mem box_closed.measurableSet] with x hx hm
  have he := (hx.laws i).energy
  change divergence (p.field () i).total x = p.input () x i at he
  have hs (j : Axis) : dx j.succ ((p.field () i).total j.succ) x = 0 := by
    rw [space_current p h]
    simp [dx]
  rw [h.closure x hm, divergence, Fin.sum_univ_succ, time_current p h] at he
  simpa only [hs, sum_const_zero, add_zero] using he

def increment : Scalar := fun x => (p.field () 0).e x - 1

theorem increment_c1 (h : Medium p) : ContDiff ℝ 1 (increment p) :=
  (state_energy_c1 p h 0).sub contDiff_const

theorem increment_equation (h : Medium p) (x : X) (hx : x ∈ box) :
    dx 0 (increment p) x = 2 * Real.sqrt (beta x * increment p x) := by
  have d := (along ((increment_c1 p h).differentiable le_rfl x) 0).unique
    ((along ((state_energy_c1 p h 0).differentiable le_rfl x) 0).sub_const 1)
  rw [d, energy_derivative p h 0 hx]
  simp [increment, exchange, direction]

theorem increment_zero (h : Problem p) (x : X) (hx : x ∈ box)
    (hz : x 0 = 0 ∨ lateral x) : increment p x = 0 := by
  simp [increment, h.data x hx hz, base]

theorem past_mem {x : X} (hx : x ∈ box) {s : ℝ} (hs : s ∈ Set.Icc (-(x 0)) 0) :
    ray 0 x s ∈ box := by
  have ht : ray 0 x s 0 = x 0 + s := by simp [ray, basis]
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    linarith only [hs.1]
  · rw [ht]
    linarith only [hs.2, hx.2.1]
  · intro j
    simpa [ray, basis, Pi.single_apply] using hx.2.2 j

theorem time_deriv (f : Scalar) (hf : ContDiff ℝ 1 f) (x : X) (s : ℝ) :
    HasDerivAt (fun t => f (ray 0 x t)) (dx 0 f (ray 0 x s)) s := by
  have hr : HasDerivAt (ray 0 x) (basis 0) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (basis 0)).const_add x
  exact (hf.differentiable le_rfl (ray 0 x s)).hasFDerivAt.comp_hasDerivAt s hr

theorem energy_from_initial (h : Medium p)
    (data : ∀ y ∈ box, y 0 = 0 → ∀ j, (p.field () j).e y = base j + direction j * increment p y)
    (x : X) (hx : x ∈ box) (i : Axis) :
    (p.field () i).e x = base i + direction i * increment p x := by
  let f : ℝ → ℝ := fun s =>
    (p.field () i).e (ray 0 x s) - direction i * increment p (ray 0 x s)
  have ht : -(x 0) ≤ 0 := neg_nonpos.mpr hx.1
  have hd (s : ℝ) (hs : s ∈ Set.uIcc (-(x 0)) 0) : HasDerivAt f 0 s := by
    rw [Set.uIcc_of_le ht] at hs
    have hm := past_mem hx hs
    have d := (time_deriv _ (state_energy_c1 p h i) x s).sub
      ((time_deriv _ (increment_c1 p h) x s).const_mul (direction i))
    rw [energy_derivative p h i hm, increment_equation p h _ hm] at d
    simpa only [exchange, increment, sub_self] using d
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun _ => (0:ℝ)) (a := -(x 0)) (b := 0) hd intervalIntegrable_const
  have hm := past_mem hx (Set.left_mem_Icc.mpr ht)
  have hz : ray 0 x (-(x 0)) 0 = 0 := by simp [ray, basis]
  have h0 : f (-(x 0)) = base i := by
    simp only [f, data _ hm hz, add_sub_cancel_right]
  have h1 : f 0 = (p.field () i).e x - direction i * increment p x := by
    simp [f, ray_zero]
  rw [h0, h1, intervalIntegral.integral_zero] at eq
  linarith only [eq]

theorem energy_form (h : Problem p) (x : X) (hx : x ∈ box) (i : Axis) :
    (p.field () i).e x = base i + direction i * increment p x := by
  apply energy_from_initial p h.toMedium _ x hx i
  intro y hy hy0 j
  simp [h.data y hy (.inl hy0), increment_zero p h y hy (.inl hy0)]

theorem reduce (h : Problem p) :
    ∃ w : Scalar, ContDiff ℝ 1 w ∧
      (∀ x ∈ box, dx 0 w x = 2 * Real.sqrt (beta x * w x)) ∧
      (∀ x ∈ box, x 0 = 0 ∨ lateral x → w x = 0) ∧
      ∀ x ∈ box, ∀ i, (p.field () i).e x = base i + direction i * w x :=
  ⟨increment p, increment_c1 p h.toMedium, increment_equation p h.toMedium, increment_zero p h, energy_form p h⟩

end Kasumi.General.Thermal
#print axioms Kasumi.General.Thermal.box_convex
#print axioms Kasumi.General.Thermal.box_dense
#print axioms Kasumi.General.Thermal.time_current
#print axioms Kasumi.General.Thermal.space_current
#print axioms Kasumi.General.Thermal.state_energy_c1
#print axioms Kasumi.General.Thermal.energy_derivative
#print axioms Kasumi.General.Thermal.increment_c1
#print axioms Kasumi.General.Thermal.increment_equation
#print axioms Kasumi.General.Thermal.increment_zero
#print axioms Kasumi.General.Thermal.past_mem
#print axioms Kasumi.General.Thermal.time_deriv
#print axioms Kasumi.General.Thermal.energy_from_initial
#print axioms Kasumi.General.Thermal.energy_form
#print axioms Kasumi.General.Thermal.reduce
