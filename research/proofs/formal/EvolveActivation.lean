import EvolveDelay
import EvolveThermalLift

/-! Three-dimensional solutions with independently variable starting
times in the interior. The waiting time is a material field. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

def line (x : X) (t : ℝ) : X := Fin.cases t fun j => x j.succ

theorem line_self (x : X) : line x (x 0) = x := by
  funext k
  cases k using Fin.cases <;> simp [line]

theorem line_box {x : X} (hx : x ∈ box) {t : ℝ} (ht : t ∈ Icc 0 1) :
    line x t ∈ box := ⟨ht.1,ht.2,fun j => by simpa [line] using hx.2.2 j⟩

theorem line_ray (x : X) (t s : ℝ) : ray 0 (line x t) s = line x (t+s) := by
  funext k
  cases k using Fin.cases <;> simp [line, ray, basis, Pi.single_apply]

theorem beta_line (x : X) (t : ℝ) : beta (line x t) = beta x := rfl

structure SpatialTime (a : Scalar) : Prop where
  smooth : ContDiff ℝ 1 a
  spatial : ∀ x t, a (line x t) = a x

structure Schedule (a : Scalar) : Prop extends SpatialTime a where
  nonneg : ∀ x ∈ box, 0 ≤ a x

def deposit (a : Scalar) (x : X) := beta x * start (x 0 - a x)

variable {a : Scalar}

theorem deposit_c1 (h : SpatialTime a) : ContDiff ℝ 1 (deposit a) :=
  beta_c1.mul (start_smooth.comp ((contDiff_apply ℝ ℝ (0:Slot)).sub h.smooth))

theorem deposit_rate (h : SpatialTime a) (x : X) (hx : x ∈ box) :
    dx 0 (deposit a) x = 2 * Real.sqrt (beta x * deposit a x) := by
  have hu (s : ℝ) : deposit a (ray 0 x s) = beta x * start (x 0 + s - a x) := by
    rw [show ray 0 x s = line x (x 0 + s) from by
      simpa only [line_self] using line_ray x (x 0) s]
    simp [deposit, beta_line, h.spatial, line]
  apply (along ((deposit_c1 h).differentiable le_rfl x) 0).unique
  simp only [hu]
  have d := ((start_rate (x 0 + 0 - a x)).comp 0
    (((hasDerivAt_id' (0:ℝ)).const_add (x 0)).sub_const (a x))).const_mul (beta x)
  have hs : beta x * deposit a x = (beta x * max (x 0 - a x) 0)^2 := by
    unfold deposit start
    ring
  rw [hs, Real.sqrt_sq (mul_nonneg (beta_bounds hx).1 (le_max_right _ _))]
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using d

theorem scheduled (h : Schedule a) : Problem (lift (deposit a)) := by
  apply lift_problem _ (deposit_c1 h.toSpatialTime) (deposit_rate h.toSpatialTime)
  intro x hx hz
  rcases hz with he|he
  · simp [deposit, start, he, max_eq_right (neg_nonpos.mpr (h.nonneg x hx))]
  · simp [deposit, beta_lateral he]

theorem constant_schedule {s : ℝ} (hs : 0 ≤ s) : Schedule (fun _ => s) :=
  ⟨⟨contDiff_const, fun _ _ => rfl⟩, fun _ _ => hs⟩

theorem attain {x : X} (hx : x ∈ box) {q : ℝ} (hq : q ∈ Icc 0 (beta x * (x 0)^2)) :
    ∃ p : Flow Unit Empty Axis, Problem p ∧
      ∀ i, (p.field () i).e x = base i + direction i * q := by
  obtain ⟨s,hs,he⟩ := start_fills hx.1 hq
  exact ⟨lift (deposit fun _ => s), scheduled (constant_schedule hs.1),
    fun i => by simp [lift, liftField, deposit, he]⟩

theorem history_at {w : Scalar} (hw : ContDiff ℝ 1 w)
    (hd : ∀ x ∈ box, dx 0 w x = 2 * Real.sqrt (beta x * w x)) {x : X} (hx : x ∈ box) :
    History (beta x) 1 (fun t => w (line x t)) := by
  intro t ht
  have d := along (hw.differentiable le_rfl (line x t)) 0
  simp only [line_ray, hd _ (line_box hx ht), beta_line] at d
  rw [← sub_self t] at d
  have h := d.comp t (h := fun s => s-t) ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def] using h

end Kasumi.Evolve
#print axioms Kasumi.Evolve.line_self
#print axioms Kasumi.Evolve.line_box
#print axioms Kasumi.Evolve.line_ray
#print axioms Kasumi.Evolve.beta_line
#print axioms Kasumi.Evolve.deposit_c1
#print axioms Kasumi.Evolve.deposit_rate
#print axioms Kasumi.Evolve.scheduled
#print axioms Kasumi.Evolve.constant_schedule
#print axioms Kasumi.Evolve.attain
#print axioms Kasumi.Evolve.history_at
