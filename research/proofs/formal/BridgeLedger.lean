import BridgeSensor
import FiveTerms

/-! Internal energy for a translating interval [-a,b] per unit transverse
area. All spatial samples are taken from the full three-dimensional fields.
The velocities have zero divergence within each side. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set
attribute [local simp] last3

def location (V t ξ : ℝ) (yz : Plane) := point V ((t,ξ),yz)

def storage (V a b : ℝ) (yz : Plane) (u : Field) (t : ℝ) : ℝ :=
  (∫ ξ in -a..0, totalU material (u t (location V t ξ yz))) +
  (∫ ξ in (0:ℝ)..b, totalU material (u t (location V t ξ yz)))

def out (V a b : ℝ) (yz : Plane) (u : Field) (t : ℝ) : ℝ :=
  densityFlux material ⟨normal,V⟩ (u t (location V t b yz)) -
  densityFlux material ⟨normal,V⟩ (u t (location V t (-a) yz))

def bulk (V A a b : ℝ) (yz : Plane) (u : Field) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, ∫ ξ in -a..b, drag A (u s (location V s ξ yz))

theorem normal_air (s : Stream) (V t : ℝ) (x : X) :
    NormalTrace.u normal (air s V t x) = V+s.u := by
  norm_num [NormalTrace.u,normal,air,Fin.sum_univ_three]

theorem store_cell {s : Stream} {A z w : ℝ} (h : Bracket s.T A z w)
    (V t : ℝ) (x : X) :
    totalU material (cell (air s V t x) A z w) = s.P+2*A+7/10+(1-w^2) := by
  have hh := (h.positive.trans h.bottom).trans h.top
  norm_num [totalU,FrontHeat.U,Fin.sum_univ_three,cell,state,keep,material,gas,air,liquid,
    solid,massOf,Fin.ext_iff,if_pos h.positive,if_pos hh]
  unfold hot cold
  ring

theorem separate_flux (s : Stream) (V A z w t : ℝ) (x : X) :
    densityFlux material ⟨normal,V⟩ (cell (air s V t x) A z w) =
      FrontHeat.flux gas normal V (air s V 0 0) +
      FrontHeat.flux liquid normal V (state liquid 0 tangent (hot A z w) w) +
      FrontHeat.flux solid normal V (state solid 0 tangent (cold A z w) (-w)) := by
  simp only [densityFlux,Fin.sum_univ_three,inside,material,cell,Matrix.cons_val,
    last3,FrontHeat.flux,normal_air]
  simp only [FrontHeat.U,air]

theorem incompressible_layer (s : Stream) (V A c t : ℝ) (x : X) (i j : D) (r : ℝ) :
    (layer s V A (slip c) t (Function.update x j r) i).v j =
      (layer s V A (slip c) t x i).v j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [layer,cell,air,wave,phase,Function.update,Fin.ext_iff,Matrix.cons_val]

variable {N : ℝ} (hN : 1 < N) (V : ℝ) {a b c t : ℝ}

def front (f : StiffPhase.EOS → X → ℝ → NormalTrace.State D → NormalTrace.State D → ℝ)
    (t : ℝ) (yz : Plane) :=
  f gas normal V (air (up N hN) V t (location V t 0 yz))
    (air (down N hN) V t (location V t 0 yz))

theorem constant_front (t : ℝ) (yz : Plane) :
    front hN V FrontHeat.rev t yz = front hN V FrontHeat.rev 0 0 ∧
    front hN V FrontHeat.shock t yz = front hN V FrontHeat.shock 0 0 := by
  simp only [front,FrontHeat.rev,FrontHeat.shock,NormalTrace.j,normal_air]
  simp only [StiffPhase.reversible,StiffPhase.irreversible,StiffPhase.lift,StiffPhase.generated,
    StiffPhase.ratioP,StiffPhase.p,StiffPhase.e,HeatSplit.lift,HeatSplit.e,Jump.Gas.s,
    NormalTrace.localState,air, and_self]

theorem through (ha : 0 < a) (hb : 0 < b) (c t : ℝ) (yz : Plane) :
    out V a b yz (joined hN V c) t =
      front hN V FrontHeat.rev 0 0 + front hN V FrontHeat.shock 0 0 := by
  have hp : ¬ location V t b yz 0 ≤ V*t := by simp [location,point,hb]
  have hn : location V t (-a) yz 0 ≤ V*t := by simp [location,point,ha.le]
  simp only [out,joined,if_neg hp,if_pos hn,right,left,layer,separate_flux,
    add_sub_add_right_eq_sub]
  have h := FrontHeat.split (jump hN V 0 0 (by simp)).1
  have hz : location V 0 0 0 = 0 := by funext i; fin_cases i <;> simp [location,point]
  rw [front,front,hz]
  exact h.1

end Kasumi.Bridge
#print axioms Kasumi.Bridge.normal_air
#print axioms Kasumi.Bridge.store_cell
#print axioms Kasumi.Bridge.separate_flux
#print axioms Kasumi.Bridge.incompressible_layer
#print axioms Kasumi.Bridge.constant_front
#print axioms Kasumi.Bridge.through
