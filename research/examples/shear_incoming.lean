import shear_cross
import shear_moments

/-! Overlap of the initial right- and left-running waves. The incoming
triangle is based at time zero. Its two pulse arguments differ by 2t. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def inPair (f g : ℝ → ℝ) (t X : ℝ) := f (t-4*X) * g (-t-4*X)

variable {f g : ℝ → ℝ}

theorem inPair_cont (hf : Continuous f) (hg : Continuous g) : Cts (inPair f g) := by
  unfold Cts Function.uncurry inPair
  fun_prop

theorem initial_triangle (hf : Continuous f) (hl : Localized f) :
    (∫ X in (-0.5:ℝ)..0, 4*f (-4*X)) = ∫ r in (0:ℝ)..1, f r := by
  have hzero : (∫ r in (1:ℝ)..2, f r) = 0 := by
    have he : EqOn f (fun _ => 0) (uIcc 1 2) := by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
      exact fun r hr => hl r (Or.inr hr.1)
    rw [intervalIntegral.integral_congr he]
    simp
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f (show (-4:ℝ) ≠ 0 by norm_num),
    smul_eq_mul,show (-4:ℝ)*(-0.5) = 2 by norm_num,mul_zero,
    intervalIntegral.integral_symm (b := 2) (a := (0:ℝ)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 2),hzero]
  ring

/-- With p=t-4X and q=-t-4X, the flux of f(p)∫₀^q g contributes only
on the initial face. The two sides and terminal face vanish. -/
theorem incoming_flux (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hl : Localized f) (hk : Localized g) :
    8 * volumeWork (-0.5) 0 1 (inPair f g) =
      ∫ t in (0:ℝ)..1, f t * profileInt g t := by
  obtain ⟨hd,hd'⟩ := contDiff_one_iff_deriv.mp hf
  let H := inPair f (profileInt g)
  let P := inPair (deriv f) (profileInt g)
  let Q := inPair f g
  have hp : Continuous (Function.uncurry P) := inPair_cont hd' (profileInt_cont hg)
  have hq : Continuous (Function.uncurry Q) := inPair_cont hf.continuous hg
  let U : Field := fun t X => -4*(P t X - Q t X)
  let V : Field := fun t X => 4*(P t X + Q t X)
  have hu : Continuous (Function.uncurry U) := continuous_const.mul (hp.sub hq)
  have hv : Continuous (Function.uncurry V) := continuous_const.mul (hp.add hq)
  have ht (t X : ℝ) : HasDerivAt (fun s => -4*H s X) (U t X) t := by
    have a := (hd (t-4*X)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const (4*X))
    have b := (profileInt_rate hg (-t-4*X)).comp t ((hasDerivAt_id' t).neg.sub_const (4*X))
    apply ((a.mul b).const_mul (-4)).congr_deriv
    dsimp [U,P,Q,inPair]
    ring
  have hx (t X : ℝ) : HasDerivAt (fun Y => -H t Y) (V t X) X := by
    have d := (hasDerivAt_id' X).const_mul 4
    have a := (hd (t-4*X)).hasDerivAt.comp X (d.const_sub t)
    have b := (profileInt_rate hg (-t-4*X)).comp X (d.const_sub (-t))
    apply (a.mul b).neg.congr_deriv
    dsimp [V,P,Q,inPair]
    ring
  have hr : (-0.5:ℝ) ≤ 0 := by norm_num
  have ht0 : volumeWork (-0.5) 0 1 U = ∫ t in (0:ℝ)..1, f t * profileInt g t := by
    rw [swap_work hr zero_le_one hu.continuousOn]
    refine Eq.trans ?_ (initial_triangle (hf.continuous.mul (profileInt_cont hg))
      (fun r h => by simp only [hl r h,zero_mul]))
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    intro X hX
    have hc : Continuous (fun t => U t X) := hu.comp (continuous_id.prodMk continuous_const)
    dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t X)
      (hc.intervalIntegrable _ _)]
    have a := hl (1-4*X) (Or.inr (by linarith only [hX.2]))
    simp only [H,inPair,a,zero_mul,mul_zero,neg_zero,zero_sub,neg_mul,neg_neg]
  have hx0 : volumeWork (-0.5) 0 1 V = 0 := by
    have hzero : (∫ _t in (0:ℝ)..1, (0:ℝ)) = 0 := by simp
    refine Eq.trans ?_ hzero
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht'
    have hc : Continuous (V t) := hv.comp (continuous_const.prodMk continuous_id)
    dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ => hx t X)
      (hc.intervalIntegrable _ _)]
    have a := hl (t-4*(-0.5)) (Or.inr (by linarith only [ht'.1]))
    have b := profileInt_zero hk (u := -t) (by linarith only [ht'.1])
    simp only [H,inPair,a,b,zero_mul,mul_zero,neg_zero,sub_zero]
  have h := plus_work hr zero_le_one hu.continuousOn hv.continuousOn
  rw [hx0,add_zero,ht0] at h
  rw [← cross_scale,← h]
  apply work_eq hr zero_le_one
  intro t _ X _
  simp only [Pi.add_apply,U,V,Q]
  ring

theorem incoming_weighted (hf : ContDiff ℝ 1 f) (hl : Localized f) :
    16 * volumeWork (-0.5) 0 1 (fun t X => (2-t)*f (t-4*X)*f (-t-4*X)) =
      ∫ t in (0:ℝ)..1, (2-t)*f t * profileInt f t +
        f t * profileInt (fun x => (2+x)*f x) t := by
  let g : ℝ → ℝ := fun x => (2-x)*f x
  let k : ℝ → ℝ := fun x => (2+x)*f x
  have hg : ContDiff ℝ 1 g := (contDiff_const.sub contDiff_id).mul hf
  have hk : Continuous k := (continuous_const.add continuous_id).mul hf.continuous
  have hgl : Localized g := fun x hx => by simp only [g,hl x hx,mul_zero]
  have hkl : Localized k := fun x hx => by simp only [k,hl x hx,mul_zero]
  have hw : Box (-0.5) 0 1 (inPair g f) :=
    (inPair_cont hg.continuous hf.continuous).continuousOn
  have hz : Box (-0.5) 0 1 (inPair f k) :=
    (inPair_cont hf.continuous hk).continuousOn
  have ca := hg.continuous.mul (profileInt_cont hf.continuous)
  have cb := hf.continuous.mul (profileInt_cont hk)
  change _ = ∫ t in (0:ℝ)..1, g t * profileInt f t + f t * profileInt k t
  rw [intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _),
    ← incoming_flux hg hf.continuous hgl hl,← incoming_flux hf hk hl hkl,
    ← mul_add,← plus_work (by norm_num) zero_le_one hw hz,
    show (16:ℝ) = 8*2 by norm_num,mul_assoc,← cross_scale 2]
  apply congrArg (fun z : ℝ => 8*z)
  apply work_eq (by norm_num) zero_le_one
  intro t _ X _
  simp only [Pi.add_apply,inPair,g,k]
  ring

theorem pulse_primitive (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    profileInt (fun x => (a+b*x)*unitPulse x) t =
      16*(a*t^3/3 + (b-2*a)*t^4/4 + (a-2*b)*t^5/5 + b*t^6/6) := by
  let P : ℝ → ℝ := fun x => 16*(a*x^3/3 + (b-2*a)*x^4/4 + (a-2*b)*x^5/5 + b*x^6/6)
  have h (x : ℝ) (hx : x ∈ uIcc (0:ℝ) t) : HasDerivAt P ((a+b*x)*unitPulse x) x := by
    rw [uIcc_of_le ht.1] at hx
    have h₀ : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
    rw [unitPulse,if_pos h₀]
    have m := fun (c : ℝ) (n : ℕ) => (((hasDerivAt_id' x).pow n).const_mul c).div_const (n:ℝ)
    apply ((((m a 3).add (m (b-2*a) 4)).add (m (a-2*b) 5)).add
      (m b 6) |>.const_mul 16).congr_deriv
    norm_num
    ring
  have c : Continuous (fun x => (a+b*x)*unitPulse x) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul pulse_smooth.continuous
  rw [profileInt,intervalIntegral.integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable 0 t)]
  simp [P]

theorem incoming_cross :
    volumeWork (-0.5) 0 1 (fun t X => (2-t)*unitPulse (t-4*X)*unitPulse (-t-4*X)) =
      1748/51975 := by
  let P : ℝ → ℝ := fun t => 512/9*t^6 - 1216/7*t^7 + 1024/5*t^8 -
    3008/27*t^9 + 1856/75*t^10 - 128/165*t^11
  let F : ℝ → ℝ := fun t => (2-t)*unitPulse t * profileInt unitPulse t +
    unitPulse t * profileInt (fun x => (2+x)*unitPulse x) t
  have h (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt P (F x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have d := pulse_primitive 1 0 hx
    have e := pulse_primitive 2 1 hx
    simp only [zero_mul,add_zero,one_mul] at d e
    dsimp only [F]
    rw [d,e,unitPulse,if_pos hx]
    have m := fun (a : ℝ) (n : ℕ) => ((hasDerivAt_id' x).pow n).const_mul a
    have d₁ := ((m (512/9) 6).sub (m (1216/7) 7)).add (m (1024/5) 8)
    have d₂ := ((d₁.sub (m (3008/27) 9)).add (m (1856/75) 10)).sub (m (128/165) 11)
    apply d₂.congr_deriv
    norm_num
    ring
  have c := pulse_smooth.continuous
  have hc : Continuous F :=
    (((continuous_const.sub continuous_id).mul c).mul (profileInt_cont c)).add
      (c.mul (profileInt_cont ((continuous_const.add continuous_id).mul c)))
  have hw := incoming_weighted pulse_smooth pulse_support
  change _ = ∫ t in (0:ℝ)..1, F t at hw
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)] at hw
  norm_num [P] at hw
  linarith only [hw]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.inPair_cont
#print axioms Kasumi.Antiplane.initial_triangle
#print axioms Kasumi.Antiplane.incoming_flux
#print axioms Kasumi.Antiplane.incoming_weighted
#print axioms Kasumi.Antiplane.pulse_primitive
#print axioms Kasumi.Antiplane.incoming_cross
