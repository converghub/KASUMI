import ImpactRailAdvect

/-! Transverse heat conduction, including unequal allocations to the two streams. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

open Finset

theorem exported_dx :
    dx 2 (exported d b i) x = visc d b x * rate d x^2 + production d i x := by
  have h := along ((exported_smooth d b i).differentiable le_rfl x) 2
  have y := film_coord x 2 2
  have p := ((((y.pow 3).const_mul (visc d b x * d.α^2)).div_const 3).add
    (y.const_mul (production d i x))).add_const (d.ν * d.α * offset d b)
  have q := p.add_const (modulus d b * x 0 * d.α^2 / 3)
  apply h.unique
  convert q using 1
  · funext t
    simp +decide [exported,visc,production,ray,basis,Pi.single_apply]
  simp +decide [rate,ray,basis,Pi.single_apply]
  ring

theorem carried (s g : Scalar) (hs : DifferentiableAt ℝ s x)
    (hg : DifferentiableAt ℝ g x) :
    divergence (Film.crossCurrent (body d a u J b i) s g) x =
      a.ρ * Pulse.material u (shearSpeed d b i) s x + dx 2 g x := by
  let B := body d a u J b i
  have h := regular d a u J b i x
  have e (k : Slot) : dx k (Film.crossCurrent B s g k) x =
      dx k (fun x => mass B k x * s x) x + if k = 2 then dx 2 g x else 0 := by
    unfold Film.crossCurrent
    by_cases hk : k = 2
    · subst k
      simp only [if_true,dx,B]
      rw [fderiv_add ((h.m 2).mul hs) hg,ContinuousLinearMap.add_apply]
    · simp only [hk,if_false,add_zero]
  rw [← convection d a u J b i x s hs]
  change divergence (Film.crossCurrent B s g) x = _
  simp only [divergence,e,sum_add_distrib,sum_ite_eq',Finset.mem_univ,if_true,B]

theorem heat :
    divergence (thermal (body d a u J b i)) x = a.ρ * (visc d b x * rate d x^2 + production d i x) := by
  let B := body d a u J b i
  have hq : thermal B = Film.crossCurrent B B.e (fun x => a.ρ * exported d b i x) := by
    funext k x
    fin_cases k <;> rfl
  have he : DifferentiableAt ℝ B.e x := differentiableAt_const _
  have hm : Pulse.material u (shearSpeed d b i) B.e x = 0 := by
    simp [Pulse.material,B,body,dx]
  change divergence (thermal B) x = _
  rw [hq,carried d a u J b i x _ _ he
    (((exported_smooth d b i).differentiable le_rfl x).const_mul _),hm,
    Chart.product (differentiableAt_const _) ((exported_smooth d b i).differentiable le_rfl x),
    exported_dx]
  simp [dx]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.exported_dx
#print axioms Kasumi.Impact.Atlas.Rail.carried
#print axioms Kasumi.Impact.Atlas.Rail.heat
