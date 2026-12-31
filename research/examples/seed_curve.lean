import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inversion of a smooth material clock. The sensitivity at the
threshold and the estimates on both sides include the endpoints
A = 0 and θ = 0. No positive lower bound on the waiting time is used. -/
noncomputable section
namespace Kasumi.Selection
open scoped ContDiff

variable {δ θ A : ℝ}

/-- Positive branch of the inverse clock, with value zero at A = 0. -/
def root (δ θ A : ℝ) := (A-θ-δ+Real.sqrt ((δ+θ-A)^2+4*δ*A))/2

/-- Thermal increment driven by the inverse clock. -/
def state (δ θ A : ℝ) := (root δ θ A)^2+2*δ*root δ θ A

/-- Local response sampled at a thermal increment y. -/
def velocity (δ θ y : ℝ) := (Real.sqrt (δ^2+y))^3 / (δ^2+y+θ*δ)

theorem disc_pos (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 < (δ+θ-A)^2+4*δ*A := by
  rcases hA.eq_or_lt with h|h
  · rw [← h,sub_zero,mul_zero,add_zero]
    positivity
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

theorem root_nonneg (θ : ℝ) (hd : 0 < δ) (hA : 0 ≤ A) :
    0 ≤ root δ θ A := by
  have h := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (a := (δ+θ-A)^2)
    (show 0 ≤ 4*δ*A by positivity))
  unfold root
  linarith only [h]

theorem quadratic (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    (root δ θ A)^2 + (δ+θ-A)*root δ θ A = δ*A := by
  have h := Real.sq_sqrt (disc_pos hd ht hA).le
  unfold root
  nlinarith only [h]

theorem root_clock (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    A = root δ θ A + θ*root δ θ A/(δ+root δ θ A) := by
  have h := quadratic hd ht hA
  have h₀ := add_pos_of_pos_of_nonneg hd (root_nonneg θ hd hA)
  rw [← sub_eq_iff_eq_add',eq_div_iff h₀.ne']
  nlinarith only [h]

theorem root_bounds (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 ≤ root δ θ A ∧ root δ θ A ≤ A := by
  have h := root_nonneg θ hd hA
  exact ⟨h, (le_add_of_nonneg_right (by positivity)).trans_eq (root_clock hd ht hA).symm⟩

theorem root_zero (hd : 0 < δ) (ht : 0 ≤ θ) : root δ θ 0 = 0 :=
  le_antisymm (root_bounds hd ht le_rfl).2 (root_bounds hd ht le_rfl).1

theorem state_zero (hd : 0 < δ) (ht : 0 ≤ θ) : state δ θ 0 = 0 := by
  simp [state,root_zero hd ht]

theorem root_unique (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A)
    {u : ℝ} (hu : 0 ≤ u) (h : A = u + θ*u/(δ+u)) : u = root δ θ A := by
  have v := root_nonneg θ hd hA
  have e : u + θ*u/(δ+u) = root δ θ A + θ*root δ θ A/(δ+root δ θ A) :=
    h.symm.trans (root_clock hd ht hA)
  have hx : 0 < δ+u := by positivity
  have hy : 0 < δ+root δ θ A := by positivity
  field_simp at e
  have h₁ : 0 < (δ+u)*(δ+root δ θ A)+θ*δ := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show
      (u-root δ θ A)*((δ+u)*(δ+root δ θ A)+θ*δ) = 0 by
    nlinarith only [e])).resolve_right h₁.ne')

theorem root_shift (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    A-θ = root δ θ A - θ*δ/(δ+root δ θ A) := by
  have h := quadratic hd ht hA
  have p := root_nonneg θ hd hA
  field_simp
  nlinarith only [h]

theorem state_square (δ θ A : ℝ) :
    δ^2 + state δ θ A = (δ+root δ θ A)^2 := by
  unfold state
  ring

theorem velocity_eq (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    velocity δ θ (state δ θ A) =
      (δ+root δ θ A)^3 / ((δ+root δ θ A)^2+θ*δ) := by
  rw [velocity,state_square,Real.sqrt_sq (add_nonneg hd.le (root_bounds hd ht hA).1)]

theorem root_smooth (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => root δ z.1 z.2) (θ,A) := by
  have f : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.1) (θ,A) := contDiffAt_fst
  have g : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.2) (θ,A) := contDiffAt_snd
  have e : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (δ+z.1-z.2)^2+4*δ*z.2) (θ,A) :=
    (((contDiffAt_const.add f).sub g).pow 2).add (contDiffAt_const.mul g)
  exact (((g.sub f).sub contDiffAt_const).add
    (e.sqrt (disc_pos hd ht hA).ne')).div_const 2

theorem state_smooth (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => state δ z.1 z.2) (θ,A) := by
  have e := root_smooth hd ht hA
  exact (e.pow 2).add (contDiffAt_const.mul e)

theorem state_c1 (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ => state δ z.1 z.2) (θ,A) :=
  (state_smooth hd ht hA).of_le (by simp)

/-- The discriminant admits a factorization with a strictly positive
denominator even at the point where the limiting clock is singular. -/
theorem factor (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    Real.sqrt ((δ+θ-A)^2+4*δ*A) * (δ+root δ θ A) = (δ+root δ θ A)^2+θ*δ := by
  have h : Real.sqrt ((δ+θ-A)^2+4*δ*A) = 2*root δ θ A+δ+θ-A := by
    unfold root
    ring
  rw [h]
  nlinarith only [quadratic hd ht hA]

theorem root_deriv (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    HasDerivAt (root δ θ)
      ((δ+root δ θ A)^2 / ((δ+root δ θ A)^2+θ*δ)) A := by
  have h := disc_pos hd ht hA
  have dh := (hasDerivAt_id' A)
  have e := (((dh.const_sub (δ+θ)).pow 2).add (dh.const_mul (4*δ))).sqrt h.ne'
  have f := (((dh.sub_const θ).sub_const δ).add e).div_const 2
  have hs := Real.sqrt_pos.mpr h
  have hu := add_pos_of_pos_of_nonneg hd (root_nonneg θ hd hA)
  have he : Real.sqrt ((δ+θ-A)^2+4*δ*A) = 2*root δ θ A+δ+θ-A := by
    unfold root
    ring
  convert f using 1
  norm_num
  rw [← factor hd ht hA]
  field_simp
  rw [he]
  ring

theorem state_deriv (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    HasDerivAt (state δ θ) (2 * velocity δ θ (state δ θ A)) A := by
  have h := root_deriv hd ht hA
  convert (h.pow 2).add (h.const_mul (2*δ)) using 1
  rw [velocity_eq hd ht hA]
  norm_num
  ring

theorem root_above (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    max (A-θ) 0 ≤ root δ θ A := by
  have h := root_nonneg θ hd hA
  exact max_le ((root_shift hd ht hA).le.trans (sub_le_self _ (by positivity))) h

theorem root_error (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 ≤ root δ θ A - max (A-θ) 0 ∧
    root δ θ A - max (A-θ) 0 ≤ Real.sqrt (θ*δ) := by
  have h := sub_nonneg.mpr (root_above hd ht hA)
  have hs := add_pos_of_pos_of_nonneg hd (root_nonneg θ hd hA)
  have e : root δ θ A - max (A-θ) 0 ≤ θ*δ/(δ+root δ θ A) := by
    linarith only [root_shift hd ht hA,le_max_left (A-θ) 0]
  refine ⟨h, Real.le_sqrt_of_sq_le ?_⟩
  rw [sq]
  exact (mul_le_mul_of_nonneg_left
    (by linarith only [hd,le_max_right (A-θ) (0:ℝ)] :
      root δ θ A - max (A-θ) 0 ≤ δ+root δ θ A) h).trans ((le_div_iff₀ hs).mp e)

/-- The deficit in the energy estimate splits into two nonnegative terms.
The second vanishes once the limiting solution has started. -/
theorem energy_gap (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    2*δ*A - (state δ θ A - (max (A-θ) 0)^2) =
      (root δ θ A-max (A-θ) 0)^2 + 2*root δ θ A*(max (A-θ) 0-(A-θ)) := by
  unfold state
  nlinarith only [quadratic hd ht hA]

theorem state_error (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 ≤ state δ θ A - (max (A-θ) 0)^2 ∧
    state δ θ A - (max (A-θ) 0)^2 ≤ 2*δ*A := by
  have h := root_nonneg θ hd hA
  constructor
  · exact sub_nonneg.mpr ((pow_le_pow_left₀ (le_max_right _ _) (root_above hd ht hA) 2).trans
      (le_add_of_nonneg_right (by positivity)))
  apply sub_nonneg.mp
  rw [energy_gap hd ht hA]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (sub_nonneg.mpr (le_max_left _ _)))

theorem state_bounds (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 ≤ state δ θ A ∧ state δ θ A ≤ A^2+2*δ*A := by
  obtain ⟨h,k⟩ := root_bounds hd ht hA
  unfold state
  exact ⟨by positivity,add_le_add (pow_le_pow_left₀ h k 2)
    (mul_le_mul_of_nonneg_left k (by positivity))⟩

theorem immediate (hd : 0 < δ) (hA : 0 ≤ A) :
    root δ 0 A = A ∧ state δ 0 A = A^2+2*δ*A ∧
    velocity δ 0 (state δ 0 A) = δ+A := by
  have h := (root_unique hd (θ := 0) le_rfl hA hA (by simp)).symm
  refine ⟨h,by rw [state,h],?_⟩
  rw [velocity_eq hd le_rfl hA,h,zero_mul,add_zero]
  field_simp
  ring

/-- Subtracting the singular branch's affine continuation leaves a
positive correction which decreases as the material clock advances. -/
theorem velocity_tail (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    velocity δ θ (state δ θ A) - (A-θ) =
      δ + (θ*δ)^2/((δ+root δ θ A)*((δ+root δ θ A)^2+θ*δ)) := by
  have h := root_nonneg θ hd hA
  rw [velocity_eq hd ht hA,root_shift hd ht hA]
  field_simp
  ring

theorem root_mono (hd : 0 < δ) (ht : 0 ≤ θ) {B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) :
    root δ θ A ≤ root δ θ B := by
  by_contra! he
  have hb := root_nonneg θ hd (hA.trans h)
  have v := div_le_div_of_nonneg_left (mul_nonneg ht hd.le) (add_pos_of_pos_of_nonneg hd hb)
    (add_le_add_left he.le δ)
  linarith only [root_shift hd ht hA,root_shift hd ht (hA.trans h),v,h,he]

theorem velocity_mono (hd : 0 < δ) (ht : 0 ≤ θ) {B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) :
    velocity δ θ (state δ θ A) ≤ velocity δ θ (state δ θ B) := by
  let s := δ+root δ θ A
  let r := δ+root δ θ B
  have hs : 0 < s := add_pos_of_pos_of_nonneg hd (root_nonneg θ hd hA)
  have e : s ≤ r := add_le_add_left (root_mono hd ht hA h) δ
  have hr := hs.trans_le e
  rw [velocity_eq hd ht hA,velocity_eq hd ht (hA.trans h)]
  change s^3/(s^2+θ*δ) ≤ r^3/(r^2+θ*δ)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hn := mul_nonneg (sub_nonneg.mpr e)
    (show 0 ≤ s^2*r^2 + θ*δ*(r^2+r*s+s^2) by positivity)
  nlinarith only [hn]

theorem velocity_tail_mono (hd : 0 < δ) (ht : 0 ≤ θ) {B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) :
    velocity δ θ (state δ θ B) - (B-θ) ≤ velocity δ θ (state δ θ A) - (A-θ) := by
  have h₀ := root_nonneg θ hd hA
  have h₁ : δ+root δ θ A ≤ δ+root δ θ B := add_le_add_left (root_mono hd ht hA h) δ
  rw [velocity_tail hd ht hA,velocity_tail hd ht (hA.trans h)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul h₁ (add_le_add (pow_le_pow_left₀ (by positivity) h₁ 2) le_rfl)
      (by positivity) ((show 0 ≤ δ+root δ θ A by positivity).trans h₁)))

/-- The largest discrepancy is realized at a transition point,
including when θ = 0. -/
theorem velocity_peak (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 ≤ velocity δ θ (state δ θ A) - max (A-θ) 0 ∧
    velocity δ θ (state δ θ A) - max (A-θ) 0 ≤ velocity δ θ (state δ θ θ) := by
  rcases le_total A θ with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),sub_zero]
    refine ⟨?_,velocity_mono hd ht hA h⟩
    have h₁ := root_nonneg θ hd hA
    rw [velocity_eq hd ht hA]
    positivity
  rw [max_eq_left (sub_nonneg.mpr h)]
  refine ⟨?_,by simpa only [sub_self,sub_zero] using velocity_tail_mono hd ht ht h⟩
  rw [velocity_tail hd ht hA]
  have h₁ := root_nonneg θ hd hA
  positivity

theorem peak_formula (hd : 0 < δ) (ht : 0 ≤ θ) :
    velocity δ θ (state δ θ θ) =
      (δ+root δ θ θ)^2 / (δ+2*root δ θ θ) := by
  have h := root_nonneg θ hd ht
  have q : (δ+root δ θ θ)^2+θ*δ = (δ+root δ θ θ)*(δ+2*root δ θ θ) := by
    nlinarith only [quadratic hd ht ht]
  rw [velocity_eq hd ht ht,q]
  field_simp
  ring

theorem peak_bounds (hd : 0 < δ) (ht : 0 ≤ θ) :
    δ/2 + Real.sqrt (θ*δ)/2 ≤ velocity δ θ (state δ θ θ) ∧
    velocity δ θ (state δ θ θ) ≤ δ + Real.sqrt (θ*δ)/2 := by
  have h := root_nonneg θ hd ht
  have hp : 0 < δ+2*root δ θ θ := by positivity
  rw [peak_formula hd ht]
  constructor
  · apply (le_div_iff₀ hp).mpr
    have h₀ := Real.sq_sqrt (mul_nonneg ht hd.le)
    nlinarith only [h₀,quadratic hd ht ht,sq_nonneg δ,
      sq_nonneg (δ+root δ θ θ-Real.sqrt (θ*δ)), sq_nonneg (root δ θ θ-Real.sqrt (θ*δ))]
  · have h₁ := (root_error hd ht ht).2
    rw [sub_self,max_self,sub_zero] at h₁
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hd.le h,mul_le_mul_of_nonneg_left h₁ hp.le]

theorem velocity_error (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    0 ≤ velocity δ θ (state δ θ A) - max (A-θ) 0 ∧
    velocity δ θ (state δ θ A) - max (A-θ) 0 ≤ δ+Real.sqrt (θ*δ)/2 :=
  ⟨(velocity_peak hd ht hA).1,(velocity_peak hd ht hA).2.trans (peak_bounds hd ht).2⟩

theorem velocity_abs_error (hd : 0 < δ) (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    |velocity δ θ (state δ θ A) - max (A-θ) 0| ≤ δ+Real.sqrt (θ*δ)/2 := by
  obtain ⟨hl,hu⟩ := velocity_error hd ht hA
  rwa [abs_of_nonneg hl]

open Set

theorem state_mono (hd : 0 < δ) (ht : 0 ≤ θ) {B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) :
    state δ θ A ≤ state δ θ B := by
  have h₀ := root_nonneg θ hd hA
  have h₁ := root_mono hd ht hA h
  exact add_le_add (pow_le_pow_left₀ h₀ h₁ 2) (mul_le_mul_of_nonneg_left h₁ (by positivity))

theorem energy_tail (hd : 0 < δ) (ht : 0 ≤ θ) (h : θ ≤ A) :
    2*δ*A - (state δ θ A - (max (A-θ) 0)^2) =
      (θ*δ/(δ+root δ θ A))^2 := by
  rw [energy_gap hd ht (ht.trans h),max_eq_left (sub_nonneg.mpr h),sub_self,mul_zero,
    add_zero,root_shift hd ht (ht.trans h),sub_sub_cancel]

theorem energy_tail_mono (hd : 0 < δ) (ht : 0 ≤ θ) {B : ℝ} (hA : θ ≤ A) (h : A ≤ B) :
    state δ θ A - (max (A-θ) 0)^2 ≤ state δ θ B - (max (B-θ) 0)^2 := by
  have h₀ := root_nonneg θ hd (ht.trans hA)
  have h₁ := root_nonneg θ hd (ht.trans (hA.trans h))
  have e := add_le_add_left (root_mono hd ht (ht.trans hA) h) δ
  have le := div_le_div_of_nonneg_left (mul_nonneg ht hd.le) (by positivity) e
  have q := pow_le_pow_left₀ (by positivity) le 2
  linarith only [energy_tail hd ht hA,energy_tail hd ht (hA.trans h),q,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2*δ by positivity)]

theorem energy_error_mono (hd : 0 < δ) (ht : 0 ≤ θ) {B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) :
    state δ θ A - (max (A-θ) 0)^2 ≤ state δ θ B - (max (B-θ) 0)^2 := by
  rcases le_total θ A with he | he
  · exact energy_tail_mono hd ht he h
  rcases le_total B θ with hB|hB
  · rw [max_eq_right (sub_nonpos.mpr he),max_eq_right (sub_nonpos.mpr hB)]
    exact sub_le_sub (state_mono hd ht hA h) le_rfl
  apply le_trans _ (energy_tail_mono hd ht le_rfl hB)
  rw [max_eq_right (sub_nonpos.mpr he),sub_self,max_self]
  exact sub_le_sub (state_mono hd ht hA he) le_rfl

theorem energy_radius (hd : 0 < δ) (ht : 0 ≤ θ) {T : ℝ} (hT : 0 ≤ T) (R : ℝ) :
    (∀ x ∈ Icc (0:ℝ) T, |state δ θ x - (max (x-θ) 0)^2| ≤ R) ↔
      state δ θ T - (max (T-θ) 0)^2 ≤ R := by
  constructor
  · intro e
    exact (le_abs_self _).trans (e T ⟨hT,le_rfl⟩)
  intro e x hx
  rw [abs_of_nonneg (state_error hd ht hx.1).1]
  exact (energy_error_mono hd ht hx.1 hx.2).trans e

theorem velocity_radius (hd : 0 < δ) (ht : 0 ≤ θ) {T : ℝ} (hT : 0 ≤ T) (R : ℝ) :
    (∀ x ∈ Icc (0:ℝ) T, |velocity δ θ (state δ θ x) - max (x-θ) 0| ≤ R) ↔
      velocity δ θ (state δ θ (min θ T)) ≤ R := by
  constructor
  · intro e
    have h := (le_abs_self _).trans (e (min θ T) ⟨le_min ht hT,min_le_right _ _⟩)
    rwa [max_eq_right (sub_nonpos.mpr (min_le_left _ _)),sub_zero] at h
  intro e x hx
  rw [abs_of_nonneg (velocity_error hd ht hx.1).1]
  rcases le_total θ T with h|h
  · rw [min_eq_left h] at e
    exact (velocity_peak hd ht hx.1).2.trans e
  rw [min_eq_right h] at e
  exact (sub_le_self _ (le_max_right _ _)).trans ((velocity_mono hd ht hx.1 hx.2).trans e)

open Filter Topology

/-- Dividing the sharp error by the square root of the seed yields
an explicit limiting coefficient, positive at any fixed θ > 0. -/
theorem peak_limit (ht : 0 ≤ θ) :
    Tendsto (fun δ : ℝ => velocity δ θ (state δ θ θ)/Real.sqrt δ) (𝓝[>] 0)
      (𝓝 (Real.sqrt θ/2)) := by
  have hu : Tendsto (fun δ : ℝ => Real.sqrt δ + Real.sqrt θ/2) (𝓝[>] 0)
      (𝓝 (Real.sqrt θ/2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).add_const (Real.sqrt θ/2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_mem_nhdsWithin] with δ hd
    have hp := Set.mem_Ioi.mp hd
    have h := (peak_bounds hp ht).1
    rw [Real.sqrt_mul ht] at h
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hp,h])
  filter_upwards [eventually_mem_nhdsWithin] with δ hd
  have hp := Set.mem_Ioi.mp hd
  have h := (peak_bounds hp ht).2
  rw [Real.sqrt_mul ht] at h
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [Real.sq_sqrt hp.le,h])

theorem root_limit (ht : 0 ≤ θ) (hA : 0 ≤ A) :
    Tendsto (fun δ : ℝ => root δ θ A) (𝓝[>] 0) (𝓝 (max (A-θ) 0)) := by
  have hu : Tendsto (fun δ : ℝ => Real.sqrt (θ*δ) + max (A-θ) 0) (𝓝[>] 0)
      (𝓝 (max (A-θ) 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (((continuous_const (y := θ)).mul continuous_id').sqrt.tendsto (0:ℝ)).add_const
      (max (A-θ) 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with δ hd using root_above hd ht hA
  filter_upwards [eventually_mem_nhdsWithin] with δ hd
  exact sub_le_iff_le_add.mp (root_error hd ht hA).2

/-- The normalized energy error below, at and above the transition
has three different limits, even though the unscaled error is uniform
on every bounded interval. -/
theorem early_limit (ht : 0 ≤ θ) (hA : 0 ≤ A) (h : A < θ) :
    Tendsto (fun δ : ℝ => (state δ θ A - (max (A-θ) 0)^2)/δ)
      (𝓝[>] 0) (𝓝 0) := by
  have h₁ := root_limit ht hA
  rw [max_eq_right (sub_nonpos.mpr h.le)] at h₁ ⊢
  have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₂ := ((h₁.add (hd.const_mul 2)).mul_const A).div
    ((h₁.add hd).add_const (θ-A)) (by simpa using (sub_pos.mpr h).ne')
  simp only [mul_zero,zero_add,zero_mul,zero_div] at h₂
  apply h₂.congr'
  filter_upwards [eventually_mem_nhdsWithin] with δ hp
  have hh := Set.mem_Ioi.mp hp
  have hr := root_nonneg θ hh hA
  have hs : 0 < root δ θ A+δ+(θ-A) := by linarith
  rw [state]
  field_simp
  have hy : root δ θ A*(root δ θ A+δ+(θ-A)) = δ*A := by
    nlinarith only [quadratic hh ht hA]
  nlinarith only [congrArg (fun z => z*(root δ θ A+2*δ)) hy]

theorem threshold_limit (ht : 0 ≤ θ) :
    Tendsto (fun δ : ℝ => (state δ θ θ - (max (θ-θ) 0)^2)/δ)
      (𝓝[>] 0) (𝓝 θ) := by
  have h := (root_limit ht ht).add_const θ
  rw [sub_self,max_self,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with δ hp
  have hd := Set.mem_Ioi.mp hp
  rw [state,sub_self,max_self,eq_div_iff hd.ne']
  nlinarith only [quadratic hd ht ht]

theorem late_limit (ht : 0 ≤ θ) (h : θ < A) :
    Tendsto (fun δ : ℝ => (state δ θ A - (max (A-θ) 0)^2)/δ)
      (𝓝[>] 0) (𝓝 (2*A)) := by
  have h₁ := root_limit ht (ht.trans h.le)
  rw [max_eq_left (sub_nonneg.mpr h.le)] at h₁
  have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₂ := ((hd.const_mul (θ^2)).div ((hd.add h₁).pow 2)
    (by rw [zero_add]; exact pow_ne_zero _ (sub_pos.mpr h).ne')).const_sub (2*A)
  rw [mul_zero,zero_div,sub_zero] at h₂
  apply h₂.congr'
  filter_upwards [eventually_mem_nhdsWithin] with δ hp
  have hh := Set.mem_Ioi.mp hp
  have hr := root_nonneg θ hh (ht.trans h.le)
  have he := energy_tail hh ht h.le
  simp only [Pi.div_apply]
  rw [eq_div_iff hh.ne',← sub_sub_cancel (2*δ*A) (state δ θ A - (max (A-θ) 0)^2),he, div_pow]
  ring

/-! Delay sensitivity of the exact solution, uniform as δ decreases. -/
variable {η : ℝ}

theorem clock_increasing (hd : 0 < δ) {u v : ℝ} (hu : 0 ≤ u) (he : u ≤ v) :
    u/(δ+u) ≤ v/(δ+v) := by
  have hv := hu.trans he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left he hd.le]

theorem root_delay (hd : 0 < δ) (ht : 0 ≤ θ) (he : θ ≤ η) (hA : 0 ≤ A) :
    root δ η A ≤ root δ θ A := by
  have h := root_nonneg θ hd hA
  have h₀ := root_clock hd ht hA
  have h₁ := root_clock hd (ht.trans he) hA
  rw [mul_div_assoc] at h₀ h₁
  by_contra! hh
  have k := clock_increasing hd h hh.le
  have j := mul_le_mul he k (by positivity) (ht.trans he)
  linarith only [hh,h₀,h₁,j]

theorem root_delay_bound (hd : 0 < δ) (ht : 0 ≤ θ) (he : θ ≤ η) (hA : 0 ≤ A) :
    (root δ θ A-root δ η A)*(δ+root δ θ A) ≤ (η-θ)*root δ θ A := by
  have h := root_nonneg θ hd hA
  have h₀ := root_clock hd ht hA
  have h₁ := root_clock hd (ht.trans he) hA
  have k := clock_increasing hd (root_nonneg η hd hA) (root_delay hd ht he hA)
  have j := mul_le_mul_of_nonneg_left k (ht.trans he)
  rw [mul_div_assoc] at h₀ h₁
  apply (le_div_iff₀ (by positivity)).mp
  rw [mul_div_assoc]
  nlinarith only [h₀,h₁,j]

theorem state_delay (hd : 0 < δ) (ht : 0 ≤ θ) (he : θ ≤ η) (hA : 0 ≤ A) :
    0 ≤ state δ θ A-state δ η A ∧ state δ θ A-state δ η A ≤ 2*A*(η-θ) := by
  have he₁ := root_delay hd ht he hA
  have he₂ := root_delay_bound hd ht he hA
  have h := (root_bounds hd ht hA).2
  unfold state
  constructor
  · exact sub_nonneg.mpr (add_le_add (pow_le_pow_left₀ (root_nonneg η hd hA) he₁ 2)
      (mul_le_mul_of_nonneg_left he₁ (by positivity)))
  nlinarith only [he₂, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he),
    sq_nonneg (root δ θ A-root δ η A)]

theorem state_delay_lipschitz (hd : 0 < δ) (ht : 0 ≤ θ) (he : 0 ≤ η) (hA : 0 ≤ A) :
    |state δ θ A-state δ η A| ≤ 2*A*|θ-η| := by
  rcases le_total θ η with h|h
  · have p := state_delay hd ht h hA
    rw [abs_of_nonneg p.1,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact p.2
  have p := state_delay hd he h hA
  rw [abs_sub_comm,abs_of_nonneg p.1,abs_of_nonneg (sub_nonneg.mpr h)]
  exact p.2

theorem tail_increasing {s d e : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (h : d ≤ e) :
    d^2/(s*(s^2+d)) ≤ e^2/(s*(s^2+e)) := by
  have he := hd.trans h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have p := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s*((e+d)*s^2+e*d) by positivity)
  nlinarith only [p]

theorem velocity_delay (hd : 0 < δ) (ht : 0 ≤ θ) (he : θ ≤ η) (hA : 0 ≤ A) :
    0 ≤ velocity δ θ (state δ θ A)-velocity δ η (state δ η A) ∧
    velocity δ θ (state δ θ A)-velocity δ η (state δ η A) ≤ η-θ := by
  have ha := ht.trans he
  let s := δ+root δ θ A
  let r := δ+root δ η A
  have hr : 0 < r := add_pos_of_pos_of_nonneg hd (root_nonneg η hd hA)
  have h : r ≤ s := add_le_add_left (root_delay hd ht he hA) δ
  have hs := hr.trans_le h
  have k := mul_le_mul_of_nonneg_right he hd.le
  constructor
  · rw [velocity_eq hd ht hA,velocity_eq hd ha hA]
    change 0 ≤ s^3/(s^2+θ*δ) - r^3/(r^2+η*δ)
    apply sub_nonneg.mpr
    apply le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (add_le_add (le_refl (r^2)) k))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have p := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ r^2*s^2+θ*δ*(r^2+r*s+s^2) by positivity)
    nlinarith only [p]
  have u : (θ*δ)^2/(s*(s^2+θ*δ)) ≤ (η*δ)^2/(r*(r^2+η*δ)) :=
    (tail_increasing hs (mul_nonneg ht hd.le) k).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul h (add_le_add (pow_le_pow_left₀ hr.le h 2) le_rfl) (by positivity) hs.le))
  unfold s r at u
  linarith only [velocity_tail hd ht hA,velocity_tail hd ha hA,u]

theorem velocity_delay_lipschitz (hd : 0 < δ) (ht : 0 ≤ θ) (he : 0 ≤ η) (hA : 0 ≤ A) :
    |velocity δ θ (state δ θ A)-velocity δ η (state δ η A)| ≤ |θ-η| := by
  rcases le_total θ η with h|h
  · have p := velocity_delay hd ht h hA
    rw [abs_of_nonneg p.1,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact p.2
  have p := velocity_delay hd he h hA
  rw [abs_sub_comm,abs_of_nonneg p.1,abs_of_nonneg (sub_nonneg.mpr h)]
  exact p.2

/-- A smooth clock with threshold θ can approximate the limiting path
with a distinct threshold η, with no inverse powers of δ in the cost. -/
theorem state_selection (hd : 0 < δ) (ht : 0 ≤ θ) (he : 0 ≤ η) (hA : 0 ≤ A) :
    |state δ θ A - (max (A-η) 0)^2| ≤ 2*A*(δ+|θ-η|) := by
  have h := state_error hd he hA
  have j := abs_sub_le (state δ θ A) (state δ η A) ((max (A-η) 0)^2)
  rw [abs_of_nonneg h.1] at j
  linarith only [j,h.2,state_delay_lipschitz hd ht he hA]

theorem velocity_selection (hd : 0 < δ) (ht : 0 ≤ θ) (he : 0 ≤ η) (hA : 0 ≤ A) :
    |velocity δ θ (state δ θ A)-max (A-η) 0| ≤ δ+Real.sqrt (η*δ)/2+|θ-η| := by
  linarith only [abs_sub_le (velocity δ θ (state δ θ A)) (velocity δ η (state δ η A)) (max (A-η) 0),
    velocity_delay_lipschitz hd ht he hA, velocity_abs_error hd he hA]

/-- For delays rounded upward, the two error sources have opposite
signs. The larger contribution alone suffices. -/
theorem state_round_up (hd : 0 < δ) (he : 0 ≤ η) (ht : η ≤ θ) (hA : 0 ≤ A) :
    |state δ θ A - (max (A-η) 0)^2| ≤ 2*A*max δ (θ-η) := by
  have x := state_delay hd he ht hA
  have y := state_error hd he hA
  have h : 0 ≤ 2*A := by positivity
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2,
    mul_le_mul_of_nonneg_left (le_max_left δ (θ-η)) h,
    mul_le_mul_of_nonneg_left (le_max_right δ (θ-η)) h]

theorem velocity_round_up (hd : 0 < δ) (he : 0 ≤ η) (ht : η ≤ θ) (hA : 0 ≤ A) :
    |velocity δ θ (state δ θ A)-max (A-η) 0| ≤ max (δ+Real.sqrt (η*δ)/2) (θ-η) := by
  have x := velocity_delay hd he ht hA
  have y := velocity_error hd he hA
  rw [abs_le]
  constructor <;> linarith only [x.1,x.2,y.1,y.2,
    le_max_left (δ+Real.sqrt (η*δ)/2) (θ-η),le_max_right (δ+Real.sqrt (η*δ)/2) (θ-η)]

end Kasumi.Selection

#print axioms Kasumi.Selection.disc_pos
#print axioms Kasumi.Selection.root_nonneg
#print axioms Kasumi.Selection.quadratic
#print axioms Kasumi.Selection.root_clock
#print axioms Kasumi.Selection.root_bounds
#print axioms Kasumi.Selection.root_zero
#print axioms Kasumi.Selection.state_zero
#print axioms Kasumi.Selection.root_unique
#print axioms Kasumi.Selection.root_shift
#print axioms Kasumi.Selection.state_square
#print axioms Kasumi.Selection.velocity_eq
#print axioms Kasumi.Selection.root_smooth
#print axioms Kasumi.Selection.state_smooth
#print axioms Kasumi.Selection.state_c1
#print axioms Kasumi.Selection.factor
#print axioms Kasumi.Selection.root_deriv
#print axioms Kasumi.Selection.state_deriv
#print axioms Kasumi.Selection.root_above
#print axioms Kasumi.Selection.root_error
#print axioms Kasumi.Selection.energy_gap
#print axioms Kasumi.Selection.state_error
#print axioms Kasumi.Selection.state_bounds
#print axioms Kasumi.Selection.immediate
#print axioms Kasumi.Selection.velocity_tail
#print axioms Kasumi.Selection.root_mono
#print axioms Kasumi.Selection.velocity_mono
#print axioms Kasumi.Selection.velocity_tail_mono
#print axioms Kasumi.Selection.velocity_peak
#print axioms Kasumi.Selection.peak_formula
#print axioms Kasumi.Selection.peak_bounds
#print axioms Kasumi.Selection.velocity_error
#print axioms Kasumi.Selection.velocity_abs_error
#print axioms Kasumi.Selection.state_mono
#print axioms Kasumi.Selection.energy_tail
#print axioms Kasumi.Selection.energy_tail_mono
#print axioms Kasumi.Selection.energy_error_mono
#print axioms Kasumi.Selection.energy_radius
#print axioms Kasumi.Selection.velocity_radius
#print axioms Kasumi.Selection.peak_limit
#print axioms Kasumi.Selection.root_limit
#print axioms Kasumi.Selection.early_limit
#print axioms Kasumi.Selection.threshold_limit
#print axioms Kasumi.Selection.late_limit
#print axioms Kasumi.Selection.clock_increasing
#print axioms Kasumi.Selection.root_delay
#print axioms Kasumi.Selection.root_delay_bound
#print axioms Kasumi.Selection.state_delay
#print axioms Kasumi.Selection.state_delay_lipschitz
#print axioms Kasumi.Selection.tail_increasing
#print axioms Kasumi.Selection.velocity_delay
#print axioms Kasumi.Selection.velocity_delay_lipschitz
#print axioms Kasumi.Selection.state_selection
#print axioms Kasumi.Selection.velocity_selection
#print axioms Kasumi.Selection.state_round_up
#print axioms Kasumi.Selection.velocity_round_up
