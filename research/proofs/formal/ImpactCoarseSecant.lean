import ImpactCoarseLabelEnergy

/-! The variance lies between two cubic expressions with the
minimum and maximum squared material derivative on the occupied
label interval. This gives both sides of a local asymptotic estimate
without dividing by a possibly vanishing vorticity. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

variable {a b u v A J l r t : ℝ} {B : Base} {I : Incident} {f : Frame} {g : ℝ → ℝ}

theorem forward_secant (hg : Differentiable ℝ g)
    (hd : ∀ y ∈ Set.Icc a b, (deriv g y)^2 ∈ Set.Icc A J)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (he : u ≤ v) :
    (g v-g u)^2 ∈ Set.Icc (A*(v-u)^2) (J*(v-u)^2) := by
  rcases he.eq_or_lt with he|he
  · simp [he]
  obtain ⟨y,hy,hp⟩ := exists_deriv_eq_slope g he hg.continuous.continuousOn hg.differentiableOn
  obtain ⟨hl,hr⟩ := hd y ⟨hu.1.trans hy.1.le,hy.2.le.trans hv.2⟩
  rw [←(eq_div_iff (sub_pos.mpr he).ne').mp hp,mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right hl (sq_nonneg _),mul_le_mul_of_nonneg_right hr (sq_nonneg _)⟩

theorem squared_secant (hg : Differentiable ℝ g)
    (hd : ∀ y ∈ Set.Icc a b, (deriv g y)^2 ∈ Set.Icc A J)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    (g v-g u)^2 ∈ Set.Icc (A*(v-u)^2) (J*(v-u)^2) := by
  rcases le_total u v with he|he
  · exact forward_secant hg hd hu hv he
  rw [show (v-u)^2 = (u-v)^2 by ring,show (g v-g u)^2 = (g u-g v)^2 by ring]
  exact forward_secant hg hd hv hu he

theorem secant_inner (hg : Differentiable ℝ g) (ha : a ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, (deriv g y)^2 ∈ Set.Icc A J)
    (hu : u ∈ Set.Icc a b) :
    (∫ y in a..b, (g y-g u)^2) ∈ Set.Icc (referencePair a b A u) (referencePair a b J u) := by
  have hp := hg.continuous
  rw [←reference_inner,←reference_inner]
  exact ⟨intervalIntegral.integral_mono_on ha (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ hv => (squared_secant hg hd hu hv).1),
    intervalIntegral.integral_mono_on ha (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ hv => (squared_secant hg hd hu hv).2)⟩

theorem secant_outer (hg : Differentiable ℝ g) (ha : a ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, (deriv g y)^2 ∈ Set.Icc A J)
    {C : ℝ} (hc : 0 ≤ C) {q : ℝ → ℝ} (hq : Continuous q)
    (he : ∀ u, C * (∫ y in a..b, (g y-g u)^2) = q u) :
    (∫ u in a..b, q u) ∈ Set.Icc (C*(A*(b-a)^4/6)) (C*(J*(b-a)^4/6)) := by
  rw [←reference_outer,←reference_outer,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  have hi (L : ℝ) : IntervalIntegrable (fun u => C*referencePair a b L u) volume a b :=
    Continuous.intervalIntegrable (by unfold referencePair; fun_prop) _ _
  constructor
  · apply intervalIntegral.integral_mono_on ha (hi A) (hq.intervalIntegrable _ _)
    intro z hz
    rw [←he z]
    exact mul_le_mul_of_nonneg_left (secant_inner hg ha hd hz).1 hc
  apply intervalIntegral.integral_mono_on ha (hq.intervalIntegrable _ _) (hi J)
  intro z hz
  rw [←he z]
  exact mul_le_mul_of_nonneg_left (secant_inner hg ha hd hz).2 hc

theorem gas_shear_bounds (hl : l ≤ r) (h : gasCell f B I g t l r)
    (hg : Differentiable ℝ g)
    (hd : ∀ y ∈ Set.Icc (transported I t l) (transported I t r),
      (deriv g y)^2 ∈ Set.Icc A J) :
    let d := transported I t r - transported I t l
    variance f (box B l r) 2 ∈ Set.Icc (I.a.ρ * area B * A * d^3 / 24)
      (I.a.ρ * area B * J * d^3 / 24) := by
  intro d
  have hu := (transport_order I t hl).1
  rcases hu.eq_or_lt with he|he
  · rw [label_variance hl h hg.continuous]
    unfold d
    simp [he]
  have hp : 0 < d := sub_pos.mpr he
  have hc : 0 ≤ I.a.ρ * area B := mul_nonneg I.a.density.le
    (mul_nonneg (sub_nonneg.mpr B.tall) (sub_nonneg.mpr B.deep))
  have hv := hg.continuous
  have hq : Continuous (pairEnergy f (box B l r) g) := by unfold pairEnergy; fun_prop
  have hs := secant_outer hg hu hd hc hq (fun z => label_center hl h hv (g z))
  rw [pair_integral hl h hv] at hs
  change 4*d*variance f (box B l r) 2 ∈
    Set.Icc (I.a.ρ*area B*(A*d^4/6)) (I.a.ρ*area B*(J*d^4/6)) at hs
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 4) hp)
    exact le_trans (by ring_nf; exact le_rfl) hs.1
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 4) hp)
  exact le_trans hs.2 (by ring_nf; exact le_rfl)

theorem affine_curl (hl : l ≤ r) (h : gasCell f B I g t l r)
    (hg : Differentiable ℝ g) {Ω : ℝ}
    (hd : ∀ y ∈ Set.Icc (transported I t l) (transported I t r), deriv g y = -Ω) :
    variance f (box B l r) 2 =
      I.a.ρ * area B * Ω^2 * (transported I t r-transported I t l)^3 / 24 := by
  have he := gas_shear_bounds (A := Ω^2) (J := Ω^2) hl h hg
    (fun y hy => by rw [hd y hy,neg_sq]; exact ⟨le_rfl,le_rfl⟩)
  exact le_antisymm he.2 he.1

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.forward_secant
#print axioms Kasumi.Impact.Coarse.squared_secant
#print axioms Kasumi.Impact.Coarse.secant_inner
#print axioms Kasumi.Impact.Coarse.secant_outer
#print axioms Kasumi.Impact.Coarse.gas_shear_bounds
#print axioms Kasumi.Impact.Coarse.affine_curl
