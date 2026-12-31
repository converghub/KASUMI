import ImpactTwinCoverage

/-! The first two mass moments on rays are boundary terms. The
primitive combines the normal mass and momentum balances into one
formula for arbitrary affine detector weights. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set MeasureTheory

def massPrimitive (α β ρ v p s : ℝ) :=
  ρ * (α * (s-v) + β/2 * (s^2-v^2)) - β/2 * p

def massMoment (S : Stack) (α β s : ℝ) := (α+β*s) * massDensity S s

variable {S : Stack} {s : ℝ}

theorem primitive_fan (A : Fluid) (u α β : ℝ) (hc : 0 < Fan.C A u s) :
    HasDerivAt (fun t => massPrimitive α β (Fan.rho A u t) (Fan.v A u t)
      (Fan.P A u t - A.g.pInf) t) ((α+β*s) * Fan.rho A u s) s := by
  have hv := Fan.v_deriv A u s
  have hi := hasDerivAt_id' s
  have h := ((hi.sub hv).const_mul α).add (((hi.pow 2).sub (hv.pow 2)).const_mul (β/2))
  apply (((Fan.rho_deriv A u hc).mul h).sub
    ((Fan.pressure_deriv A u hc).const_mul (β/2))).congr_deriv
  rw [Fan.v]
  field_simp
  ring

theorem primitive_uniform (α β ρ v p l r : ℝ) :
    (∫ s in l..r, (α+β*s) * ρ) =
      massPrimitive α β ρ v p r - massPrimitive α β ρ v p l := by
  have hd (s : ℝ) (_ : s ∈ uIcc l r) :
      HasDerivAt (massPrimitive α β ρ v p) ((α+β*s) * ρ) s := by
    have hi := hasDerivAt_id' s
    have h := ((hi.sub_const v).const_mul α).add (((hi.pow 2).sub_const (v^2)).const_mul (β/2))
    apply ((h.const_mul ρ).sub_const (β/2 * p)).congr_deriv
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (by fun_prop : Continuous (fun s => (α+β*s) * ρ)) _ _)

theorem mass_continuous (hn : S.gas.delta S.liquid.load < 0) :
    Continuous (massDensity S) := by
  have hc : Continuous (clipRay S) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact continuous_iff_continuousAt.mpr fun s =>
    (Fan.rho_deriv _ _ (ray_sound hn (clipped_le S s))).continuousAt.comp hc.continuousAt

theorem moment_continuous (hn : S.gas.delta S.liquid.load < 0) (α β : ℝ) :
    Continuous (massMoment S α β) :=
  (continuous_const.add (continuous_const.mul continuous_id)).mul (mass_continuous hn)

theorem fan_moment (hn : S.gas.delta S.liquid.load < 0) (α β : ℝ) :
    (∫ s in firstRay S..lastRay S, massMoment S α β s) =
      massPrimitive α β (S.gas.out S.liquid.load).ρ S.water.v (S.gas.out S.liquid.load).p
        (lastRay S) -
      massPrimitive α β S.gas.post.ρ S.gas.v S.gas.post.p (firstRay S) := by
  have h : ∀ s ∈ uIcc (firstRay S) (lastRay S), 0 < lineSound S s := by
    rw [uIcc_of_le (ray_order S)]
    exact fun _ hs => ray_sound hn hs.2
  have hi : ContinuousOn (fun s => (α+β*s) * Fan.rho S.gas.post S.gas.v s)
      (uIcc (firstRay S) (lastRay S)) :=
    fun s hs => ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
      (Fan.rho_deriv _ _ (h s hs)).continuousAt).continuousWithinAt
  have hm := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => primitive_fan S.gas.post S.gas.v α β (h s hs)) hi.intervalIntegrable
  have hp : Fan.P S.gas.post S.gas.v (firstRay S) - S.gas.post.g.pInf = S.gas.post.p := by
    rw [firstRay,S.gas.rear_fan _ hn,(Fan.head_values _ _).2.2.2,Fluid.P,add_sub_cancel_right]
  have hq : Fan.P S.gas.post S.gas.v (lastRay S) - S.gas.post.g.pInf =
      (S.gas.out S.liquid.load).p := by
    rw [lastRay,Incident.tip,if_pos hn,(Fan.tail_values _ _ (S.gas.range _)).2.2,
      Incident.out,dif_pos hn,Fluid.P]
    change _ = S.gas.post.p + S.gas.delta S.liquid.load
    ring
  rw [hp,hq,←lineDensity,←lineVelocity,
    (line_end hn).1,(line_end hn).2,(line_start hn).1,(line_start hn).2] at hm
  rw [←hm]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (ray_order S)] at hs
  rw [massMoment,massDensity,ray_inner hs]

theorem full_moment (hn : S.gas.delta S.liquid.load < 0) {l : ℝ} (hl : l ≤ firstRay S)
    (α β : ℝ) :
    (∫ s in l..S.water.v, massMoment S α β s) =
      -(β/2 * (S.gas.out S.liquid.load).p) -
        massPrimitive α β S.gas.post.ρ S.gas.v S.gas.post.p l := by
  have hi (x y : ℝ) := (moment_continuous hn α β).intervalIntegrable x y (μ := volume)
  have hr : lastRay S ≤ S.water.v :=
    ((S.gas.rear_order _).2.trans_eq (S.gas.transmit_v _).symm).le
  have h₁ : (∫ s in l..firstRay S, massMoment S α β s) =
      (∫ s in l..firstRay S, (α+β*s)*S.gas.post.ρ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hl] at hs
    rw [massMoment,massDensity,ray_before hs.2,(line_start hn).2]
  have h₂ : (∫ s in lastRay S..S.water.v, massMoment S α β s) =
      (∫ s in lastRay S..S.water.v, (α+β*s)*(S.gas.out S.liquid.load).ρ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    rw [massMoment,massDensity,ray_after hs.1,(line_end hn).2]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi l (lastRay S)) (hi _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hi l (firstRay S)) (hi _ _),
    h₁,h₂,fan_moment hn,primitive_uniform _ _ _ S.gas.v S.gas.post.p,
    primitive_uniform _ _ _ S.water.v (S.gas.out S.liquid.load).p]
  simp only [massPrimitive,sub_self,mul_zero,add_zero,zero_sub]
  ring

namespace Twin

variable {o : Shot} {a b : Fluid} {T : Stack} (p : Twin o a b S T)
include p

theorem pressure_equal :
    S.gas.post.p = T.gas.post.p ∧
    (S.gas.out S.liquid.load).p = (T.gas.out T.liquid.load).p := by
  have h : S.gas.a.p = T.gas.a.p := by
    rw [p.gas,p.other]
    exact p.first.pressure.trans p.second.pressure.symm
  constructor
  · change S.gas.a.p + S.gas.d = T.gas.a.p + T.gas.d
    rw [h,p.gas,p.other]
    rfl
  rw [S.gas.out_p,T.gas.out_p,h,p.common.transmitted_equal]

theorem affine_mass (α β : ℝ) :
    (∫ s in firstRay T..S.water.v, massMoment S α β s) =
    (∫ s in firstRay T..S.water.v, massMoment T α β s) := by
  rw [full_moment p.released.1 (show firstRay T ≤ firstRay S from p.heads.le),p.common.water,full_moment p.released.2 le_rfl,
    p.pressure_equal.1,p.pressure_equal.2,p.gas_density,p.gas_speed]

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.primitive_fan
#print axioms Kasumi.Impact.Echo.primitive_uniform
#print axioms Kasumi.Impact.Echo.mass_continuous
#print axioms Kasumi.Impact.Echo.moment_continuous
#print axioms Kasumi.Impact.Echo.fan_moment
#print axioms Kasumi.Impact.Echo.full_moment
#print axioms Kasumi.Impact.Echo.Twin.pressure_equal
#print axioms Kasumi.Impact.Echo.Twin.affine_mass
