import InteractionDetector

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

/-- The shortest margin to a ramp edge is attained in a quiet interval. -/
def Separated (a : Range) (v : Channels) :=
  v.1 ∈ Icc (0:ℝ) (guard a) ∧ (v.2=0 ∨ 2 ≤ |v.2|)

theorem time_slack (h : Admits a p) (ht : t ∈ times a) :
    (p+3)*t < (p-1)/16 := by
  have hh : speed p*t < 1/32 := by
    apply lt_of_le_of_lt (mul_le_mul (Buried.fastest h) ht.2 ht.1 (Buried.high a.strong).le)
    linarith only [Buried.horizon a,window_pos a]
  rw [speed,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr (strong h)))] at hh
  linarith only [hh]

theorem full_margin (h : Admits a p) (ht : t ∈ times a) (hx : x ∈ Icc 0 (core a p t)) :
    2 < grad a p x := by
  have hl : mark a p x ≤ Fan.span t := by
    rw [←mark_shock h,mark,mark]
    exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.2 (rho_post (strong h)).le) (sub_pos.mpr (strong h)).le) _
  have hp : 0 < p+3 := by linarith only [strong h]
  rw [gradient_exact h,lt_div_iff₀ (by linarith only [mark_pos h hx.1]),lt_div_iff₀ hp]
  have he := mul_le_mul_of_nonneg_right hl hp.le
  unfold Fan.span at he
  linarith only [he,time_slack h ht,strong h]

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (r t : ℝ) (u : Cross) (hr : r^2=1) (ha : P.α ≠ 0) (ht : t ∈ times a)
include hr ha ht

theorem core_margin (hx : x ∈ Ioo 0 (core a (T.points.get k) t)) :
    Separated a (rawSensor P T ξ (point P (site ξ k.val) r t u x)) := by
  let h := ok T k
  have hv : r*(r*x) = x := by rw [←mul_assoc,←sq,hr,one_mul]
  rw [core_reading P T ξ k r t u hr ht hx,core_read h ht P.D P.B u.2 P.α r hr ha _
      (hv.symm ▸ hx.1.le : 0 ≤ r*(r*x)),hv]
  refine ⟨⟨(rho_post (strong h)).le,by
    dsimp only; linarith only [Buried.spare h,guard_pos a]⟩,Or.inr ?_⟩
  have hj : |r|=1 := by simpa [hr] using (Real.sqrt_sq_eq_abs r).symm
  dsimp only
  rw [abs_mul,hj,mul_one]
  exact (full_margin h ht ⟨hx.1.le,hx.2.le⟩).le.trans (le_abs_self _)

theorem fore_value (hx : x ∈ Ioo (core a (T.points.get k) t) (meet a (T.points.get k) t)) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) = (upstream (T.points.get k),0) := by
  rw [fore_reading P T ξ k r t u hr ht hx,
    readings_form _ _ _ _ (fore_local (ok T k) ht P.α r hr (r*x))]
  simp [fore,frozen,lift,Buried.inlet,Buried.quiet,calibrated P.α _ ha]

theorem mid_value (hx : x ∈ Ioo (meet a (T.points.get k) t) (outer t)) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) = (guard a,0) := by
  rw [mid_reading P T ξ k r t u hr ht hx,
    readings_form _ _ _ _ (mid_local (ok T k) ht P.α r hr (r*x))]
  simp [mid,frozen,lift,Buried.buffer,Buried.quiet,calibrated P.α _ ha]

omit ha in
theorem far_value (hx : x ∈ Ioo (outer t) 2) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) = 0 := by
  rw [far_reading P T ξ k r t u hr ht hx,outer_read ht _ _ _ _ _ hr]
  rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.time_slack
#print axioms Kasumi.Interaction.full_margin
#print axioms Kasumi.Interaction.core_margin
#print axioms Kasumi.Interaction.fore_value
#print axioms Kasumi.Interaction.mid_value
#print axioms Kasumi.Interaction.far_value
