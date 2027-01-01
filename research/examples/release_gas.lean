import release_root

/-! Arrival at a lighter gas. The right-going water simple wave is
parametrized by the fourth root of pressure. Its two end states are
fixed by the incoming water trace and the transmitted gas shock. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def hi (b : Branch) := Real.sqrt (Real.sqrt (contactP b))

def matchGas (r : ℝ) := jump air 1 (r^4) + Real.sqrt 2*r

def rhs (b : Branch) := -contactU b + Real.sqrt 2*hi b

theorem hi_spec (b : Branch) : 1 < hi b ∧ (hi b)^4 = contactP b := by
  have h : 1 < contactP b := (post (bracket b)).2.1
  have h₁ : 1 < Real.sqrt (contactP b) := (Real.lt_sqrt zero_le_one).2 (by simpa using h)
  unfold hi
  refine ⟨(Real.lt_sqrt zero_le_one).2 (by simpa using h₁),?_⟩
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (zero_le_one.trans h.le)]

theorem gas_jump {p : ℝ} (hp : 1 < p) : jump air 1 p = 2*jump water 1 p := by
  have h : J air p = J water p := by
    have ha := stretch_spec air hp.le
    have hw := stretch_spec water hp.le
    exact (falling air).injOn ha.1 hw.1 (ha.2.trans hw.2.symm)
  have ha := jump_sq air le_rfl hp.le
  have hw := jump_sq water le_rfl hp.le
  rw [h,J_base,show air.rho = 1 by rfl] at ha
  rw [J_base,show water.rho = 4 by rfl] at hw
  nlinarith only [ha,hw,jump_pos air le_rfl hp,jump_pos water le_rfl hp]

theorem air_curve : StrictMonoOn (fun r : ℝ => jump air 1 (r^4)) (Ici 1) := by
  intro r hr s hs h
  have h₁ : 1 ≤ r := hr
  have h₂ : 1 ≤ s := hs
  apply jump_rises air le_rfl (one_le_pow₀ h₁) (one_le_pow₀ h₂)
  exact pow_lt_pow_left₀ h (zero_le_one.trans h₁) (by norm_num)

theorem gas_match_rises : StrictMonoOn matchGas (Ici 1) := by
  intro r hr s hs h
  exact add_lt_add (air_curve hr hs h) (mul_lt_mul_of_pos_left h (by positivity))

theorem gas_root (b : Branch) : ∃! r : ℝ, r ∈ Ioo 1 (hi b) ∧ matchGas r = rhs b := by
  obtain ⟨hl,he⟩ := hi_spec b
  have hc : ContinuousOn matchGas (Icc 1 (hi b)) := by
    have h : ContinuousOn (fun r : ℝ => jump air 1 (r^4)) (Icc 1 (hi b)) :=
      (jump_cont air (le_refl (1:ℝ))).comp (continuousOn_id.pow 4)
        (fun _ hr => one_le_pow₀ hr.1)
    exact h.add (continuousOn_const.mul continuousOn_id)
  have h₁ : matchGas 1 < rhs b := by
    rw [matchGas,one_pow,jump_self,rhs]
    exact add_lt_add (neg_pos.mpr (motion_left b)) (mul_lt_mul_of_pos_left hl (by positivity))
  have h₂ : rhs b < matchGas (hi b) := by
    have hp : 1 < contactP b := (post (bracket b)).2.1
    have hj : jump water 1 (contactP b) = -contactU b := by
      rw [contactU,neg_neg]
      exact water_jump (post (bracket b)).1
    rw [matchGas,he,gas_jump hp,hj,rhs]
    linarith only [motion_left b]
  obtain ⟨r,hr,h⟩ := intermediate_value_Icc hl.le hc
    (show rhs b ∈ Icc (matchGas 1) (matchGas (hi b)) from ⟨h₁.le,h₂.le⟩)
  have h₃ : 1 < r := hr.1.lt_of_ne (fun e => h₁.ne ((congrArg matchGas e).trans h))
  have h₄ : r < hi b := hr.2.lt_of_ne (fun e => h₂.ne (h.symm.trans (congrArg matchGas e)))
  exact ⟨r,⟨⟨h₃,h₄⟩,h⟩,fun _ hs => gas_match_rises.injOn hs.1.1.le hr.1 (hs.2.trans h.symm)⟩

def lo (b : Branch) : ℝ := (gas_root b).exists.choose

theorem lo_spec (b : Branch) : lo b ∈ Ioo 1 (hi b) ∧ matchGas (lo b) = rhs b :=
  (gas_root b).exists.choose_spec

theorem hi_anti : StrictAnti hi := by
  intro a b h
  have hp : 1 < contactP b := (post (bracket b)).2.1
  exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
    (Real.sqrt_lt_sqrt (zero_le_one.trans hp.le) (pressure_strict h))

theorem lo_anti : StrictAnti lo := by
  intro a b h
  have hh : rhs b < rhs a :=
    add_lt_add (neg_lt_neg (velocity_strict h)) (mul_lt_mul_of_pos_left (hi_anti h) (by positivity))
  apply lt_of_not_ge
  intro he
  have hm := gas_match_rises.monotoneOn (lo_spec a).1.1.le (lo_spec b).1.1.le he
  rw [(lo_spec a).2,(lo_spec b).2] at hm
  exact not_lt_of_ge hm hh

def surfaceU (b : Branch) := -jump air 1 ((lo b)^4)

theorem surface_goes_left (b : Branch) : surfaceU b < 0 :=
  neg_neg_of_pos (jump_pos air le_rfl (one_lt_pow₀ (lo_spec b).1.1 (by norm_num)))

theorem surface_strict : StrictMono surfaceU :=
  fun a b h => neg_lt_neg (air_curve (lo_spec b).1.1.le (lo_spec a).1.1.le (lo_anti h))

end Kasumi.Release
end
#print axioms Kasumi.Release.hi_spec
#print axioms Kasumi.Release.gas_jump
#print axioms Kasumi.Release.air_curve
#print axioms Kasumi.Release.gas_match_rises
#print axioms Kasumi.Release.gas_root
#print axioms Kasumi.Release.lo_spec
#print axioms Kasumi.Release.hi_anti
#print axioms Kasumi.Release.lo_anti
#print axioms Kasumi.Release.surface_goes_left
#print axioms Kasumi.Release.surface_strict
