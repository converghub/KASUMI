import InteractionFirstLaw
import InteractionHistory
import BuriedWeakUnit

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


/-! One unit of transverse area at initial time. The test factor 1+t
    exactly offsets the transverse outflow in the internal-energy balance. -/
def panel : Rect := ⟨0,1,0,1,zero_le_one,zero_le_one⟩
def dilation : Test4 := ⟨fun e => Fan.span e.1.1,contDiff_const.add contDiff_fst.fst⟩

theorem dilation_direction (v e : Event) : partialAt dilation v e = v.1.1 := by
  let R : Event →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Cross)
  have hd : HasFDerivAt dilation.val R e := R.hasFDerivAt.const_add (1:ℝ)
  rw [partialAt,hd.fderiv]
  rfl

theorem panel_constant (v : ℝ) : BuriedWeak.across panel (fun _ => v) = v := by
  rw [constant_section]
  simp [area,panel]

theorem panel_weight (t X : ℝ) : sectionWeight dilation panel t X = Fan.span t :=
  panel_constant (Fan.span t)

variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)
    (i : I) (t X x z : ℝ) (w : Fan.Field)


theorem panel_stock (ht : t ∈ times a) :
    stock P T ξ i .internal dilation panel t = readEnergy P.D P.B z P.α P.L P.hL i T t := by
  rw [stock_3D,readEnergy,←sample_equals P T ξ z _ (inner_regular _ i) ht,signal]
  apply intervalIntegral.integral_congr
  intro X _
  simp only [trace_time,stateAt,dilation,FrontHeat.U,value,state,panel_constant,mul_comm]

theorem internal_end :
    endRate P i .internal t z = 0 := by
  simp only [endRate,stream,EulerRay.inside,FrontHeat.flux,ray,right_projection,outside,
    end_speed,sub_self,zero_mul]

theorem ends_internal (t₀ t₁ : ℝ) :
    throughEnds P i .internal dilation panel T ξ t₀ t₁ = 0 := by
  simp only [throughEnds,endFlux,internal_end,zero_mul,sub_self]

theorem z_internal :
    stream zAxis (g P.L P.hL i) (value P.D P.B z w t x i) .internal =
    (z+w.base.v t x)*thin t * FrontHeat.U (g P.L P.hL i) (value P.D P.B z w t x i) := by
  simp [stream,EulerRay.inside,FrontHeat.flux,zAxis,NormalTrace.u,Fin.sum_univ_three,value,state]

theorem side_internal (ht : 0 ≤ t) :
    faces4 P i .internal dilation panel t X w x =
      FrontHeat.U (g P.L P.hL i) (value P.D P.B z w t x i) := by
  simp only [faces4,yJump,zBoundary,dilation,panel,sub_self,mul_zero,intervalIntegral.integral_zero,
    zero_add,flux,z_internal]
  simp only [FrontHeat.U,value,state,intervalIntegral.integral_const,smul_eq_mul,
    sub_zero,one_mul,zero_add]
  generalize j i*pressure w t / ((g P.L P.hL i).γ-1) + (g P.L P.hL i).pInf +
    j i*density w t * (g P.L P.hL i).q = U
  linear_combination U*span_reciprocal ht

theorem transported_internal :
    BuriedWeak.across panel (currentTerm P T ξ i .internal dilation t X) =
      FrontHeat.U (g P.L P.hL i) (stateAt P T ξ t X z i) := by
  unfold currentTerm
  simp only [dilation_direction,τ,ex,ey,ez,mul_one,mul_zero,add_zero,trace_time,
    stateAt,FrontHeat.U,value,state,panel_constant]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.dilation_direction
#print axioms Kasumi.Interaction.panel_constant
#print axioms Kasumi.Interaction.panel_weight
#print axioms Kasumi.Interaction.panel_stock
#print axioms Kasumi.Interaction.internal_end
#print axioms Kasumi.Interaction.ends_internal
#print axioms Kasumi.Interaction.z_internal
#print axioms Kasumi.Interaction.side_internal
#print axioms Kasumi.Interaction.transported_internal
