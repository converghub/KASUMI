import medium_ode
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Metric Filter EvolveMotion
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {f : E → E} {U : Set E} {x₀ : E} {T R t ε δ : ℝ} {x y d : ℝ → E} {K : ℝ≥0}

/-- Radial retraction onto a moving ball in an arbitrary norm.
Its Lipschitz factor affects existence, but the error estimate needs
only its distance from the center. -/
def cap (R : ℝ) (a z : E) : E := a + (R / max R ‖z-a‖) • (z-a)

theorem cap_fixed (hr : 0 < R) (a z : E) (hz : dist z a ≤ R) : cap R a z = z := by
  rw [dist_eq_norm] at hz
  simp [cap,max_eq_left hz,hr.ne']

theorem cap_dist (hr : 0 < R) (a z : E) :
    dist (cap R a z) a ≤ R ∧ dist (cap R a z) a ≤ dist z a := by
  have h := hr.trans_le (le_max_left R ‖z-a‖)
  rw [cap,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hr h),dist_eq_norm,div_mul_eq_mul_div,div_le_iff₀ h,div_le_iff₀ h]
  exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le,
    by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)⟩

omit [NormedSpace ℝ E] in
theorem radial_scalar (hr : 0 < R) (u v : E) :
    |R / max R ‖u‖ - R / max R ‖v‖| * ‖v‖ ≤ ‖u-v‖ := by
  let A := max R ‖u‖
  let B := max R ‖v‖
  have ha : R ≤ A := le_max_left _ _
  have hb : R ≤ B := le_max_left _ _
  have hu : ‖u‖ ≤ A := le_max_right _ _
  have hv : ‖v‖ ≤ B := le_max_right _ _
  have h : |B-A| ≤ ‖u-v‖ := by
    have hh := abs_le.mp (abs_norm_sub_norm_le u v)
    refine abs_le.mpr ⟨?_,?_⟩
    · have hc : A ≤ B + ‖u-v‖ :=
        max_le (by linarith only [norm_nonneg (u-v),hb]) (by linarith only [hv,hh.2])
      linarith only [hc]
    · have hc : B ≤ A + ‖u-v‖ :=
        max_le (by linarith only [norm_nonneg (u-v),ha]) (by linarith only [hu,hh.1])
      linarith only [hc]
  have hp := hr.trans_le ha
  have hq := hr.trans_le hb
  change |R/A - R/B| * ‖v‖ ≤ _
  rw [div_sub_div _ _ hp.ne' hq.ne',mul_comm A R,← mul_sub,abs_div,abs_mul,
    abs_of_pos hr,abs_of_pos (mul_pos hp hq),div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos hp hq),mul_comm R,mul_assoc]
  exact mul_le_mul h (mul_le_mul ha hv (norm_nonneg _) hp.le)
    (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)

theorem cap_lip (hr : 0 < R) (a : E) : LipschitzWith 2 (cap R a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := x-a
  let v := y-a
  let b := R / max R ‖u‖
  let c := R / max R ‖v‖
  have hp := hr.trans_le (le_max_left R ‖u‖)
  have h : ‖b • (u-v)‖ ≤ ‖u-v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hp)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr (le_max_left _ _))
  have hh : ‖(b-c) • v‖ ≤ ‖u-v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact radial_scalar hr u v
  rw [dist_eq_norm,dist_eq_norm]
  change ‖a+b • u-(a+c • v)‖ ≤ _
  rw [show a+b • u-(a+c • v) = b • (u-v)+(b-c) • v by rw [smul_sub b u v,sub_smul b c v]; abel,
    show x-y = u-v by unfold u v; abel, NNReal.coe_ofNat,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h hh)

/-- Extend the center constantly in time beyond the closed interval,
so the resulting curve has an ambient derivative at both endpoints. -/
theorem cap_solution [CompleteSpace E] (hT : 0 ≤ T) (hr : 0 < R)
    (hl : LipschitzOnWith K f U) (hc : ContinuousOn y (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, closedBall (y t) R ⊆ U) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt x (f (cap R (y t) (x t))) t := by
  let p := fun t => (projIcc 0 T hT t : ℝ)
  have hp (t : ℝ) : p t ∈ Icc 0 T := (projIcc 0 T hT t).2
  let Y := fun t => y (p t)
  have cy : Continuous Y := hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hp
  have mem (t : ℝ) (z : E) : cap R (Y t) z ∈ U :=
    hs _ (hp t) (cap_dist hr (Y t) z).1
  let g := fun (t : ℝ) (z : E) => f (cap R (Y t) z)
  have hg (t) : LipschitzWith (K*2) (g t) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    refine (hl.dist_le_mul _ (mem t z) _ (mem t w)).trans ?_
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((cap_lip hr (Y t)).dist_le_mul z w) K.coe_nonneg
  have cg (z : E) : Continuous (fun t => g t z) := by
    have cu : Continuous (fun t => cap R (Y t) z) := by
      have h := (continuous_const (y := z)).sub cy
      exact cy.add ((continuous_const.div (continuous_const.max h.norm)
        (fun t => (hr.trans_le (le_max_left _ _)).ne')).smul h)
    exact hl.continuousOn.comp_continuous cu (fun t => mem t z)
  have my : MapsTo y (Icc 0 T) U := fun s h => hs s h (mem_closedBall_self hr.le)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hl.continuousOn.comp hc my)
  let C := (K:ℝ)*R + max M 0
  have hc' : 0 ≤ C := add_nonneg (mul_nonneg K.coe_nonneg hr.le) (le_max_right _ _)
  have bound (t : ℝ) (z : E) : ‖g t z‖ ≤ C := by
    have h := hl.dist_le_mul _ (mem t z) _ (my (hp t))
    rw [← dist_zero_right]
    refine (dist_triangle _ (f (Y t)) _).trans (add_le_add ?_ ?_)
    · exact h.trans (mul_le_mul_of_nonneg_left (cap_dist hr _ _).1 K.coe_nonneg)
    · rw [dist_zero_right]
      exact (hM _ (hp t)).trans (le_max_left _ _)
  have hpl : IsPicardLindelof g (-1) 0 (T+1) x₀ (K*2) (C*(T+1)) C := {
    ht₀ := ⟨by norm_num,by linarith⟩
    hR := mul_nonneg hc' (by linarith)
    lipschitz := fun s _ => (hg s).lipschitzOnWith
    cont := fun z _ => (cg z).continuousOn
    norm_le := fun s _ z _ => bound s z
    C_mul_le_R := by rw [sub_zero,zero_sub,neg_neg,max_eq_left (by linarith : 1 ≤ T+1)] }
  obtain ⟨x,hx,hd⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x₀
  refine ⟨x,hx,fun s h => ?_⟩
  have hsub : s ∈ Ioo (-1) (T+1) := ⟨lt_of_lt_of_le (by norm_num) h.1,
    lt_of_le_of_lt h.2 (lt_add_one T)⟩
  have H := (hd s (Ioo_subset_Icc_self hsub)).hasDerivAt (Icc_mem_nhds hsub.1 hsub.2)
  have he : Y s = y s := by simp [Y,p,projIcc_of_mem hT h]
  change HasDerivAt x (f (cap R (Y s) (x s))) s at H
  rwa [he] at H

/-- The residual certificate supplies existence up to the requested horizon
as well as the error bound. No exact trajectory or continuation is assumed.
The factor two in the auxiliary equation does not enter the bound. -/
theorem tube_path [CompleteSpace E] (hT : 0 ≤ T) (hr : 0 < R)
    (hl : LipschitzOnWith K f U) (hy : Approx (fun _ => f) 0 T y d ε)
    (hs : ∀ t ∈ Icc 0 T, closedBall (y t) R ⊆ U)
    (hi : dist x₀ (y 0) ≤ δ)
    (hR : ∀ t ∈ Icc 0 T, gronwallBound δ K ε t ≤ R) :
    ∃ x, Path f U x₀ T x ∧ ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ gronwallBound δ K ε t := by
  obtain ⟨x,hx,hd⟩ := cap_solution hT hr hl hy.cont hs x₀
  have cx : ContinuousOn x (Icc 0 T) := fun s h => (hd s h).continuousAt.continuousWithinAt
  let z := fun t => cap R (y t) (x t)
  have dd (s) (h : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun t => x t-y t) (f (z s)-d s) (Ici s) s :=
    (hd s (Ico_subset_Icc_self h)).hasDerivWithinAt.sub (hy.deriv s h)
  have start : ‖x 0-y 0‖ ≤ δ := by rw [← dist_eq_norm,hx]; exact hi
  have hb (s) (h : s ∈ Ico 0 T) :
      ‖f (z s)-d s‖ ≤ (K:ℝ)*‖x s-y s‖+ε := by
    have hs' := hs s (Ico_subset_Icc_self h)
    have hc := cap_dist hr (y s) (x s)
    have hv := hl.dist_le_mul _ (hs' hc.1) _ (hs' (mem_closedBall_self hr.le))
    rw [← dist_eq_norm,← dist_eq_norm]
    refine (dist_triangle _ (f (y s)) _).trans (add_le_add ?_ ?_)
    · exact hv.trans (mul_le_mul_of_nonneg_left hc.2 K.coe_nonneg)
    · rw [dist_comm]; exact hy.residual s h
  have err (s) (h : s ∈ Icc 0 T) : dist (x s) (y s) ≤ gronwallBound δ K ε s := by
    rw [dist_eq_norm]
    simpa only [sub_zero] using
      norm_le_gronwallBound_of_norm_deriv_right_le
        (f := fun t => x t - y t) (f' := fun t => f (z t) - d t)
        (cx.sub hy.cont) dd start hb s h
  refine ⟨x,⟨hx,fun s h => ?_⟩,err⟩
  have hw := (err s h).trans (hR s h)
  refine ⟨hs s h hw,?_⟩
  simpa only [cap_fixed hr _ _ hw] using hd s h

/-- A single scalar inequality at the final time suffices to check
the error part of the moving-ball certificate, including for K = 0. -/
theorem tube_bound (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (h : gronwallBound δ K ε T ≤ R) :
    ∀ t ∈ Icc 0 T, gronwallBound δ K ε t ≤ R := by
  intro s hs
  refine le_trans ?_ h
  by_cases hk : (K : ℝ) = 0
  · rw [hk,gronwallBound_K0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hε)
  · rw [gronwallBound_of_K_ne_0 hk]
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
    exact add_le_add (mul_le_mul_of_nonneg_left he hδ)
      (mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl) (div_nonneg hε K.coe_nonneg))

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.cap_fixed
#print axioms Kasumi.FreeBoundary.Medium.cap_dist
#print axioms Kasumi.FreeBoundary.Medium.radial_scalar
#print axioms Kasumi.FreeBoundary.Medium.cap_lip
#print axioms Kasumi.FreeBoundary.Medium.cap_solution
#print axioms Kasumi.FreeBoundary.Medium.tube_path
#print axioms Kasumi.FreeBoundary.Medium.tube_bound
