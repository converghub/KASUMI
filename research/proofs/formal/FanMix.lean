import FanFamily

/-! The two pressure-free channel weights add to the normalized transverse vorticity. Both are nondecreasing. Their joint absolute sensitivity with respect to that vorticity is exactly one. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

def fraction (p : ℝ) := (p-1)/(p+3)
def weightSpin (R : ℝ) := (√(R^2+32*R)-R)/16
def share (R : ℝ) := R*weightSpin R
def residual (R : ℝ) := R-share R
def partner (p : ℝ) := p-1-rate p

variable {R U : ℝ}

theorem root_interval (hr : 0 ≤ R) :
    0 ≤ weightSpin R ∧ weightSpin R < 1 := by
  have hu : (0:ℝ) ≤ R^2+32*R := by positivity
  have hs := sq_sqrt hu
  have hn := sqrt_nonneg (R^2+32*R)
  unfold weightSpin
  constructor
  · have he : R ≤ √(R^2+32*R) := by nlinarith only [hr,hs,hn]
    linarith only [he]
  have he : √(R^2+32*R) < R+16 := by nlinarith only [hr,hs,hn]
  linarith only [he]

theorem root_eq (hr : 0 ≤ R) :
    R*(1-weightSpin R)=8*weightSpin R^2 := by
  unfold weightSpin
  linear_combination -sq_sqrt (show (0:ℝ) ≤ R^2+32*R by positivity)/32

theorem root_unique {w : ℝ} (hr : 0 ≤ R) (hw : 0 ≤ w) (he : R*(1-w)=8*w^2) :
    weightSpin R=w := by
  have hh := root_eq hr
  obtain ⟨hq,_⟩ := root_interval hr
  rcases lt_trichotomy (weightSpin R) w with hl|hl|hl
  · have hd := pow_lt_pow_left₀ hl hq (show 2≠0 by decide)
    linarith only [hh,he,hd,mul_le_mul_of_nonneg_left hl.le hr]
  · exact hl
  have hd := pow_lt_pow_left₀ hl hw (show 2≠0 by decide)
  linarith only [hh,he,hd,mul_le_mul_of_nonneg_left hl.le hr]

theorem root_monotone (hr : 0 ≤ R) (hu : R ≤ U) : weightSpin R ≤ weightSpin U := by
  obtain ⟨_,hl⟩ := root_interval hr
  obtain ⟨hk,hv⟩ := root_interval (hr.trans hu)
  by_contra! hg
  have hs := pow_lt_pow_left₀ hg hk (show 2≠0 by decide)
  have ht := mul_le_mul hu (show 1-weightSpin R ≤ 1-weightSpin U by linarith only [hg])
    (sub_nonneg.mpr hl.le) (hr.trans hu)
  linarith only [hs,ht,root_eq hr,root_eq (hr.trans hu)]

theorem share_order (hr : 0 ≤ R) (hu : R ≤ U) :
    share R ≤ share U ∧ residual R ≤ residual U := by
  have hm := root_monotone hr hu
  have hn := (root_interval hr).1
  refine ⟨mul_le_mul hu hm hn (hr.trans hu),?_⟩
  have hs := pow_le_pow_left₀ hn hm 2
  unfold residual share
  linarith only [hs,root_eq hr,root_eq (hr.trans hu)]

theorem share_positive (hr : 0 ≤ R) : 0 ≤ share R ∧ 0 ≤ residual R := by
  simpa [share,residual] using share_order (le_refl 0) hr

theorem share_isometry (hr : 0 ≤ R) (hu : 0 ≤ U) :
    |share R-share U| + |residual R-residual U| = |R-U| := by
  rcases le_total R U with he|he
  · obtain ⟨h₁,h₂⟩ := share_order hr he
    rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr he),residual,residual]
    ring
  obtain ⟨h₁,h₂⟩ := share_order hu he
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂),
    abs_of_nonneg (sub_nonneg.mpr he),residual,residual]
  ring

include h
theorem share_ratio : weightSpin (compressed p)=fraction p := by
  have hv := sub_pos.mpr (strong h)
  have hz := Buried.positive h
  apply root_unique (rho_post (strong h)).le (by unfold fraction;positivity)
  unfold fraction compressed
  field_simp
  ring

omit h in
theorem shock_allocation : (p-1)*fraction p=rate p := by
  unfold fraction rate
  ring

theorem core_allocation (t : ℝ) :
    core a p t*share (compressed p)=2*lag a t*rate p ∧
    core a p t*residual (compressed p)=2*lag a t*partner p := by
  have hh := (Buried.inside h t).1
  have hl : core a p t*share (compressed p)=2*lag a t*rate p := by
    rw [share,share_ratio h,←shock_allocation]
    linear_combination fraction p*hh
  exact ⟨hl,by unfold residual partner;linear_combination hh-hl⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.root_interval
#print axioms Kasumi.Fan.root_eq
#print axioms Kasumi.Fan.root_unique
#print axioms Kasumi.Fan.root_monotone
#print axioms Kasumi.Fan.share_order
#print axioms Kasumi.Fan.share_positive
#print axioms Kasumi.Fan.share_isometry
#print axioms Kasumi.Fan.share_ratio
#print axioms Kasumi.Fan.shock_allocation
#print axioms Kasumi.Fan.core_allocation
