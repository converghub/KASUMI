import BandPivotLinear
import BandPivotResidual

/-! Regularity of the interface map. The pin of a preimage of
the physical constant controls a second, independent denominator. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {A : V →ₗ[ℝ] V} {D : W →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
variable {l : V →ₗ[ℝ] ℝ} {z w b : V} {β c c₀ : ℝ}
variable {P : Scheme V}
variable (hs : Split P.S P.C A D T) (hb : Base A P.H P.m z) (he : project P.m z (A P.e)=0)
    (hr : ∀ v, project P.m z (A v)=0 → ∃ t : ℝ, v=t•P.e)
    (hl : P.pinnedAt l) (hw : P.C w=P.e) (hd : P.pivot β≠0)
    (hα : P.alpha≠0)

include hl hw in
theorem zero_pressure (hC : Function.Injective P.C) (hk : β+l w≠0)
    (D : W →ₗ[ℝ] V) (y : W) (hp : P.pressure D β b y=0) :
    P.q D β b y=0 ∧ P.dc D β b y=0 := by
  have ho : P.q D β b y + P.dc D β b y • w=0 := by
    apply hC
    rw [map_add,map_smul,hw,map_zero]
    exact hp
  have hx := congrArg l ho
  rw [map_add,map_smul,map_zero,pin_correction hl,smul_eq_mul] at hx
  have hc : P.dc D β b y=0 := by
    apply (mul_eq_zero.mp (show (β+l w)*P.dc D β b y=0 by
      linarith only [hx])).resolve_left hk
  rw [hc,zero_smul,add_zero] at ho
  exact ⟨ho,hc⟩

include hs hb he hl hw hd in
theorem regular (hS : Function.Injective P.S) (hC : Function.Injective P.C)
    (hk : β+l w≠0) : Function.Injective (P.R D T β) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have hq := affine P D T β 0 y
  rw [zero_rhs,hy,sub_self,sub_eq_zero] at hq
  have hp : P.pressure D β 0 y=0 := hS (by rw [solve_reduced hs hb he hd hq,map_zero])
  rw [←hq,(zero_pressure hl hw hC hk D y hp).1,map_zero]

include hs hb he hl hw in
theorem positive_shift (hS : Function.Injective P.S) (hC : Function.Injective P.C)
    (hk : 0<l w) (ha : 0<P.alpha) (hB : 0<P.mass) {γ : ℝ} (hγ : 0<γ) :
    Function.Injective (P.R D T (P.shift γ)) := by
  obtain ⟨h0,_,h1⟩ := pivot_safe P ha hB hγ
  exact regular hs hb he hl hw h1.ne' hS hC (add_pos_of_nonneg_of_pos h0 hk).ne'

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.zero_pressure
#print axioms Kasumi.BandPivot.regular
#print axioms Kasumi.BandPivot.positive_shift
