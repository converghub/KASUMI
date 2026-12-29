import ContinuumMain

/-! Travelling gas shock and a heat-conducting liquid / solid pair.
The labels again run gas, liquid, dispersed solid. No singular source
is imposed on the plane. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock PhaseDrag

def gas : StiffPhase.EOS := ⟨2,0,0,1,by norm_num,le_rfl,by norm_num⟩
def liquid : StiffPhase.EOS := ⟨3,1/10,0,1,by norm_num,by norm_num,by norm_num⟩
def solid : StiffPhase.EOS := ⟨5/3,1/10,0,1,by norm_num,by norm_num,by norm_num⟩
def material : Medium := ![gas,liquid,solid]
def normal : X := ![1,0,0]
def tangent : X := ![0,1,0]

structure Stream where
  ρ : ℝ
  P : ℝ
  u : ℝ
  density : 0 < ρ
  pressure : 0 < P
  right : 0 < u

def Stream.T (s : Stream) := s.P/s.ρ
def phase (s : Stream) (V t : ℝ) (x : X) := (x 0 - V*t)/s.u - t
def wave (s : Stream) (V t : ℝ) (x : X) := Real.sin (phase s V t x) + Real.sin (x 2)
def air (s : Stream) (V t : ℝ) (x : X) : NormalTrace.State D :=
  ⟨s.ρ,s.P,![V+s.u,wave s V t x,0],s.density,s.pressure⟩

def hot (A z w : ℝ) := A+1/4+(1-w^2)/2 + A*z
def cold (A z w : ℝ) := A+1/4+(1-w^2)/2 - A*z
def cell (a : NormalTrace.State D) (A z w : ℝ) : Q :=
  ![a,state liquid 0 tangent (hot A z w) w,state solid 0 tangent (cold A z w) (-w)]

def layer (s : Stream) (V A : ℝ) (w : ℝ → ℝ) : Field :=
  fun t x => cell (air s V t x) A (d t) (w t)

def cut (u : ℝ → X → NormalTrace.State D) (t : ℝ) (x : X) : Slot → ℝ → NormalTrace.State D
  | none => fun v => u v x
  | some b => fun v => u t (Function.update x b v)

structure Single (e : StiffPhase.EOS) (u : ℝ → X → NormalTrace.State D)
    (t : ℝ) (x : X) (F : X) (W : ℝ) (r : Slot → Rates D) : Prop where
  along : ∀ b, Along e (axis b) (cut u t x b) (coord t x b) (r b)
  reg : ∀ b, DifferentiableAt ℝ (fun a => (cut u t x b a).ρ) (coord t x b) ∧
    DifferentiableAt ℝ (fun a => (cut u t x b a).p) (coord t x b)
  mass : (∑ b, (r b).dm) = 0
  momentum : ∀ a, (∑ b, (r b).dp a) = F a
  energy : (∑ b, (r b).dE) = W

def theta (q : Q) := temp material q
def relative (q : Q) := Real.sqrt (dist2 (vel q) 1 2)/2
def coupling (A : ℝ) (q : Q) := gain ((theta q 1 - theta q 2)/(2*A)) (relative q)
def resistance (A : ℝ) (q : Q) : D → D → ℝ :=
  let k := coupling A q/2
  ![![0,0,0],![0,0,k],![0,k,0]]

def conduct (q : Q) : D → D → ℝ :=
  let a := |(theta q 1 - theta q 2)/(4*(theta q 1-theta q 0))|
  let b := |(theta q 1 - theta q 2)/(4*(theta q 0-theta q 2))|
  ![![0,a,b],![a,0,1/4],![b,1/4,0]]

structure Bracket (T A z w : ℝ) : Prop where
  scale : 0 < A
  slip : 0 < w
  positive : 0 < cold A z w
  bottom : cold A z w < T
  top : T < hot A z w

def duration (A : ℝ) := 1/(8*(A+2))

theorem tangent_unit : unit tangent := by
  norm_num [unit,tangent,Fin.sum_univ_three,last3]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.tangent_unit
