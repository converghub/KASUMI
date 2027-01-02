import medium_wave_green

/-! Weak balance with a surface measure. Fixed transverse sections are
tested in (t, x - D t), and the other two directions are tested along
their own coordinate lines. No profile derivative enters the surface term. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material MeasureTheory Set
open NormalTrace (j u localState)

def chartValue (D y z : ℝ) (w : Field) (p : ℝ × ℝ) :=
  w p.1 (p.2 + D*p.1) y z

def density (D y z : ℝ) (w : Field) (k : Law) (p : ℝ × ℝ) :=
  amount k (chartValue D y z w p)

def current (D y z : ℝ) (w : Field) (k : Law) (p : ℝ × ℝ) :=
  movingFlux k D (chartValue D y z w p)

def against (D y z A B l r : ℝ) (w : Field) (k : Law) (φ : Profile) :=
  pairing A B l r (density D y z w k * dt φ + current D y z w k * ds φ)

/-- Tests vanish on the exterior edges and need not vanish on the front.
The source uses the downstream minus upstream moving flux convention. -/
def WeakSection (D : ℝ) (L R : Field) (k : Law) (source : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ y z A B l r, A ≤ B → l ≤ 0 → 0 ≤ r →
    ∀ φ : Profile, ContDiff ℝ 1 φ →
    (∀ s ∈ Icc l r, φ (A,s) = 0 ∧ φ (B,s) = 0) →
    (∀ t ∈ Icc A B, φ (t,l) = 0 ∧ φ (t,r) = 0) →
    against D y z A B l 0 L k φ + against D y z A B 0 r R k φ =
      ∫ t in A..B, -(source t y z) * φ (t,0)

def WeakTransverse (w : Field) (k : Law) : Prop :=
  ∀ t x y z l r, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ l = 0 → φ r = 0 →
    (∫ u in l..r, flux k 1 (w t x u z) * deriv φ u) = 0 ∧
    (∫ u in l..r, flux k 2 (w t x y u) * deriv φ u) = 0

variable (a : Gas) (k : Law) {F : Profile} {D m : ℝ}

theorem transverse (D m : ℝ) (F : Profile) :
    WeakTransverse (flow D m a F) k := by
  intro t x y z l r φ hφ hl hr
  obtain ⟨hd,hc⟩ := contDiff_one_iff_deriv.mp hφ
  have he : (∫ u in l..r, deriv φ u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hd u).hasDerivAt)
      (hc.intervalIntegrable l r),hr,hl,sub_zero]
  constructor
  · change (∫ u in l..r, flux k 1 (flow D m a F t x y z) * deriv φ u) = 0
    rw [intervalIntegral.integral_const_mul,he,mul_zero]
  · simp only [flow,flux_z,intervalIntegral.integral_const_mul,he,mul_zero]

theorem section_data (hm : j normal D a = m) (hF : ContDiff ℝ 1 F) (y z : ℝ) :
    let P := density D y z (flow D m a F) k
    let Q := current D y z (flow D m a F) k
    ContDiff ℝ 1 P ∧ ContDiff ℝ 1 Q ∧ ∀ t s, dt P (t,s) + ds Q (t,s) = 0 := by
  let f := profileAmount a k F z
  let P : Profile := fun p => f (a.ρ*p.2 - m*p.1)
  let Q : Profile := fun p => (a.v 0 - D) * P p + pressureTerm k 0 a
  have ep : density D y z (flow D m a F) k = P := by
    funext p
    simp only [density,chartValue,flow,phase,add_sub_cancel_right]
    rfl
  have eq : current D y z (flow D m a F) k = Q := by
    funext p
    rw [current,movingFlux,flux]
    change a.v 0 * density D y z (flow D m a F) k p + pressureTerm k 0 (swirl a _) -
      D * density D y z (flow D m a F) k p = _
    rw [ep,stress_x]
    unfold Q
    ring
  have hf := profile_smooth a k hF z
  have hp : ContDiff ℝ 1 P := hf.comp
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst))
  have hq : ContDiff ℝ 1 Q := (contDiff_const.mul hp).add contDiff_const
  rw [ep,eq]
  refine ⟨hp,hq,fun t s => ?_⟩
  have hf' := (hf.differentiable le_rfl (a.ρ*s-m*t)).hasDerivAt
  have ht := hf'.comp t (((hasDerivAt_id' t).const_mul m).const_sub (a.ρ*s))
  have hs := hf'.comp s (((hasDerivAt_id' s).const_mul a.ρ).sub_const (m*t))
  have hq' := (hs.const_mul (a.v 0 - D)).add_const (pressureTerm k 0 a)
  rw [(time_partial hp t s).unique ht,(space_partial hq t s).unique hq']
  rw [j,normal_flux] at hm
  rw [← hm]
  ring

variable {a b : Gas}

theorem current_balance (ha : j normal D a = m) (hb : j normal D b = m)
    (hF : ContDiff ℝ 1 F) {source : ℝ → ℝ → ℝ → ℝ}
    (hj : ∀ t y z, movingFlux k D (flow D m b F t (D*t) y z) -
      movingFlux k D (flow D m a F t (D*t) y z) = source t y z) :
    WeakSection D (flow D m a F) (flow D m b F) k source := by
  intro y z A B l r ht hl hr φ hφ htime hside
  obtain ⟨hp,hq,hd⟩ := section_data a k ha hF y z
  obtain ⟨hp',hq',hd'⟩ := section_data b k hb hF y z
  have h₁ (s) (hs : s ∈ Icc l 0) := htime s ⟨hs.1,hs.2.trans hr⟩
  have h₂ (s) (hs : s ∈ Icc 0 r) := htime s ⟨hl.trans hs.1,hs.2⟩
  have hi {Q : Profile} (hc : ContDiff ℝ 1 Q) (u v : ℝ) :
      IntervalIntegrable (fun t => Q (t,v)*φ (t,v) - Q (t,u)*φ (t,u)) volume A B :=
    (((hc.mul hφ).continuous.comp (continuous_id.prodMk continuous_const)).sub
      ((hc.mul hφ).continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable A B
  rw [against,against,by_parts ht hl hp hq hd hφ (fun s h => (h₁ s h).1) (fun s h => (h₁ s h).2),
    by_parts ht hr hp' hq' hd' hφ (fun s h => (h₂ s h).1) (fun s h => (h₂ s h).2),
    ← intervalIntegral.integral_add (hi hq l 0) (hi hq' 0 r)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  simp only [(hside t h).1,(hside t h).2,mul_zero,current,chartValue,zero_add,← hj t y z]
  ring

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.transverse
#print axioms Kasumi.FreeBoundary.Medium.Wave.section_data
#print axioms Kasumi.FreeBoundary.Medium.Wave.current_balance
