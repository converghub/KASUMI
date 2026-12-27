import FanAtlas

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

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

open Filter Topology
variable (D B : ℝ) (i : I)
variable {a : Range} {p t x : ℝ} (h : Admits a p) (ht : t ∈ times a)
variable (α r : ℝ) (v : Cross)

def edgeChart : Atlas (outerLayer r) where
  extension e :=
    state (mul_pos (safeThin_pos e.1.1) (safeThin_pos e.1.1))
      (mul_pos zero_lt_one (safeThin_pos e.1.1))
      (D+safeThin e.1.1*(e.1.2-2*r)) B ((e.2.2+0)*safeThin e.1.1) (r*safeRoot (edge e.1.1)) i
  regular := by
    have hc : ContDiff ℝ 1 (fun e : Event => safeThin e.1.1) :=
      safeThin_C1.comp contDiff_id.fst.fst
    have hd : ContDiff ℝ 1 (fun e : Event => edge e.1.1) :=
      contDiff_const.sub (contDiff_const.mul contDiff_id.fst.fst)
    refine ⟨contDiff_const.mul (hc.mul hc),contDiff_const.mul (contDiff_const.mul hc),?_⟩
    intro d
    fin_cases d
    · exact contDiff_const.add (hc.mul (contDiff_id.fst.snd.sub contDiff_const))
    · exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul (safeRoot_C1.comp hd)))
    exact (contDiff_id.snd.snd.add contDiff_const).mul hc

include ht
theorem edge_covers (x : ℝ) : Covers D B i (edgeChart D B i r) ((t,x),v) := by
  have he : 1/8 < edge t := by linarith only [(edge_bound ht).1]
  have hc : Continuous (fun y : Event => edge y.1.1) := by unfold edge; fun_prop
  have hp := (hc.continuousAt (x:=((t,x),v))).eventually (lt_mem_nhds he)
  unfold Covers
  filter_upwards [span_near (q:=((t,x),v)) ht.1,hp] with y hy hz
  simp only [edgeChart,safeThin_eq hy,safeRoot_eq hz,readField,value,density,pressure,
    outerLayer,lift,Buried.ambient,state]

end Kasumi.Fan
#print axioms Kasumi.Fan.edge_covers
