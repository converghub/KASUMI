import shear_energy
import shear_pulse

/-! Exact overlap of incident and reflected waves. The characteristic
flux converts the space-time integral to a boundary primitive. Pairing
the two orders of the profiles gives a product of moments and requires
neither reflection symmetry nor a polynomial profile. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def profileInt (f : ℝ → ℝ) (u : ℝ) := ∫ x in (0:ℝ)..u, f x

variable {f g : ℝ → ℝ}

theorem profileInt_rate (hc : Continuous f) (u : ℝ) :
    HasDerivAt (profileInt f) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem profileInt_cont (hc : Continuous f) : Continuous (profileInt f) :=
  continuous_iff_continuousAt.mpr fun u => (profileInt_rate hc u).continuousAt

theorem profileInt_zero (hl : Localized f) {u : ℝ} (hu : u ≤ 0) :
    profileInt f u = 0 := by
  have he : EqOn f (fun _ => 0) (uIcc 0 u) := by
    rw [uIcc_of_ge hu]
    exact fun x hx => hl x (Or.inl hx.2)
  rw [profileInt,intervalIntegral.integral_congr he]
  simp

def counterPair (f g : ℝ → ℝ) (t X : ℝ) := f (t-4*X) * g (t+4*X)

theorem counterPair_cont (hf : Continuous f) (hg : Continuous g) : Cts (counterPair f g) := by
  unfold Cts Function.uncurry counterPair
  fun_prop

theorem cross_scale (c : ℝ) (F : Field) :
    volumeWork (-0.5) 0 1 (fun t X => c*F t X) = c*volumeWork (-0.5) 0 1 F := by
  simp only [volumeWork,intervalIntegral.integral_const_mul]

/-- Applying 4∂t + ∂X kills the first factor of f(t-4X) G(t+4X)
and differentiates the primitive G along the other characteristic. -/
theorem cross_flux (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hl : Localized f) (hk : Localized g) :
    8 * volumeWork (-0.5) 0 1 (counterPair f g) =
      ∫ t in (0:ℝ)..1, f t * profileInt g t := by
  obtain ⟨hd,hd'⟩ := contDiff_one_iff_deriv.mp hf
  let H := counterPair f (profileInt g)
  let P := counterPair (deriv f) (profileInt g)
  let Q := counterPair f g
  have hp : Continuous (Function.uncurry P) := counterPair_cont hd' (profileInt_cont hg)
  have hq : Continuous (Function.uncurry Q) := counterPair_cont hf.continuous hg
  let U : Field := fun t X => 4*(P t X + Q t X)
  let V : Field := fun t X => -4*P t X + 4*Q t X
  have hu : Continuous (Function.uncurry U) := continuous_const.mul (hp.add hq)
  have hv : Continuous (Function.uncurry V) :=
    (continuous_const.mul hp).add (continuous_const.mul hq)
  have ht (t X : ℝ) : HasDerivAt (fun s => 4*H s X) (U t X) t := by
    have a := (hd (t-4*X)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const (4*X))
    have b := (profileInt_rate hg (t+4*X)).comp t ((hasDerivAt_id' t).add_const (4*X))
    apply ((a.mul b).const_mul 4).congr_deriv
    dsimp [U,P,Q,counterPair]
    ring
  have hx (t X : ℝ) : HasDerivAt (H t) (V t X) X := by
    have d := (hasDerivAt_id' X).const_mul 4
    have a := (hd (t-4*X)).hasDerivAt.comp X (d.const_sub t)
    have b := (profileInt_rate hg (t+4*X)).comp X (d.const_add t)
    apply (a.mul b).congr_deriv
    dsimp [V,P,Q,counterPair]
    ring
  have hr : (-0.5:ℝ) ≤ 0 := by norm_num
  have ht0 : volumeWork (-0.5) 0 1 U = 0 := by
    rw [swap_work hr zero_le_one hu.continuousOn]
    have hzero : (∫ _X in (-0.5:ℝ)..0, (0:ℝ)) = 0 := by simp
    refine Eq.trans ?_ hzero
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    intro X hX
    have hc : Continuous (fun t => U t X) := hu.comp (continuous_id.prodMk continuous_const)
    dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t X)
      (hc.intervalIntegrable _ _)]
    have a := hl (1-4*X) (Or.inr (by linarith only [hX.2]))
    have b := profileInt_zero hk (u := 0+4*X) (by linarith only [hX.2])
    simp only [H,counterPair,a,b,zero_mul,mul_zero,sub_zero]
  have hx0 : volumeWork (-0.5) 0 1 V = ∫ t in (0:ℝ)..1, f t * profileInt g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht'
    have hc : Continuous (V t) := hv.comp (continuous_const.prodMk continuous_id)
    dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ => hx t X)
      (hc.intervalIntegrable _ _)]
    have a := hl (t-4*(-0.5)) (Or.inr (by linarith only [ht'.1]))
    simp only [H,counterPair,a,zero_mul,mul_zero,sub_zero,add_zero]
  have h := plus_work hr zero_le_one hu.continuousOn hv.continuousOn
  rw [ht0,zero_add,hx0] at h
  rw [← cross_scale,← h]
  apply work_eq hr zero_le_one
  intro t _ X _
  simp only [Pi.add_apply,U,V,Q]
  ring

theorem cross_pair (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hl : Localized f) (hk : Localized g) :
    8 * volumeWork (-0.5) 0 1 (counterPair f g + counterPair g f) =
      profileInt f 1 * profileInt g 1 := by
  have hw : Box (-0.5) 0 1 (counterPair f g) :=
    (counterPair_cont hf.continuous hg.continuous).continuousOn
  have hz : Box (-0.5) 0 1 (counterPair g f) :=
    (counterPair_cont hg.continuous hf.continuous).continuousOn
  have ca := hf.continuous.mul (profileInt_cont hg.continuous)
  have cb := hg.continuous.mul (profileInt_cont hf.continuous)
  rw [plus_work (by norm_num) zero_le_one hw hz,mul_add,
    cross_flux hf hg.continuous hl hk,cross_flux hg hf.continuous hk hl,
    ← intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
  have h (t : ℝ) : HasDerivAt (fun s => profileInt f s * profileInt g s)
      (f t * profileInt g t + g t * profileInt f t) t := by
    apply ((profileInt_rate hf.continuous t).mul
      (profileInt_rate hg.continuous t)).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((ca.add cb).intervalIntegrable _ _),profileInt_zero hl le_rfl,zero_mul,sub_zero]

/-- An affine time weight splits evenly between t-4X and t+4X. -/
theorem cross_weighted (hf : ContDiff ℝ 1 f) (hl : Localized f) :
    16 * volumeWork (-0.5) 0 1 (fun t X => (2-t)*f (t-4*X)*f (t+4*X)) =
      profileInt f 1 * profileInt (fun r => (2-r)*f r) 1 := by
  let g : ℝ → ℝ := fun r => (2-r)*f r
  have hg : ContDiff ℝ 1 g := (contDiff_const.sub contDiff_id).mul hf
  have hk : Localized g := fun r hr => by simp only [g,hl r hr,mul_zero]
  change _ = profileInt f 1 * profileInt g 1
  rw [← cross_pair hf hg hl hk,show (16:ℝ) = 8*2 by norm_num,mul_assoc,← cross_scale 2]
  apply congrArg (fun z : ℝ => 8*z)
  apply work_eq (by norm_num) zero_le_one
  intro t _ X _
  simp only [Pi.add_apply,counterPair,g]
  ring

theorem pulse_area : profileInt unitPulse 1 = 8/15 := by
  let P : ℝ → ℝ := fun t => 16*(t^3/3-2*(t^4/4)+t^5/5)
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt P (unitPulse t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [unitPulse,if_pos ht]
    have d := hasDerivAt_id' t
    apply (((((d.pow 3).div_const 3).sub (((d.pow 4).div_const 4).const_mul 2)).add
      ((d.pow 5).div_const 5)).const_mul 16).congr_deriv
    norm_num
    ring
  rw [profileInt,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (pulse_smooth.continuous.intervalIntegrable 0 1)]
  norm_num [P]

theorem pulse_weighted_area : profileInt (fun r => (2-r)*unitPulse r) 1 = 4/5 := by
  let P : ℝ → ℝ := fun t => 16*(2*(t^3/3)-5*(t^4/4)+4*(t^5/5)-t^6/6)
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt P ((2-t)*unitPulse t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [unitPulse,if_pos ht]
    have d := hasDerivAt_id' t
    apply (((((((d.pow 3).div_const 3).const_mul 2).sub
      (((d.pow 4).div_const 4).const_mul 5)).add
      (((d.pow 5).div_const 5).const_mul 4)).sub ((d.pow 6).div_const 6)).const_mul 16).congr_deriv
    norm_num
    ring
  have c : Continuous (fun r => (2-r)*unitPulse r) :=
    (continuous_const.sub continuous_id).mul pulse_smooth.continuous
  rw [profileInt,intervalIntegral.integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable 0 1)]
  norm_num [P]

theorem cross_moment :
    volumeWork (-0.5) 0 1 (fun t X => (2-t)*unitPulse (t-4*X)*unitPulse (t+4*X)) =
      2/75 := by
  have h := cross_weighted pulse_smooth pulse_support
  rw [pulse_area,pulse_weighted_area] at h
  linarith only [h]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.profileInt_rate
#print axioms Kasumi.Antiplane.profileInt_cont
#print axioms Kasumi.Antiplane.profileInt_zero
#print axioms Kasumi.Antiplane.counterPair_cont
#print axioms Kasumi.Antiplane.cross_scale
#print axioms Kasumi.Antiplane.cross_flux
#print axioms Kasumi.Antiplane.cross_pair
#print axioms Kasumi.Antiplane.cross_weighted
#print axioms Kasumi.Antiplane.pulse_area
#print axioms Kasumi.Antiplane.pulse_weighted_area
#print axioms Kasumi.Antiplane.cross_moment
