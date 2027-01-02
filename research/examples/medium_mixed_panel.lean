import medium_mixed_reduce
import medium_duo_panel

/-! Three active coordinates and seven energy entries. The transverse
velocity contributes to the inlet reading and its acceleration is the
same pressure that enters the shear equation. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

abbrev Trio := Duo × ℝ

def mixedField (M : ℝ) (s : State Trio) : State Trio :=
  (s.2.1,(mixedAccel M s.1.1 s.2.1.1 s.2.1.2 s.2.2,mixedPush M s.2.1.1 s.2.1.2),
    mixedRates M s.2.1.1 s.2.1.2 s.2.2)

def packedMixed (m n l A B k U : ℝ) (s : State Trio) : State Trio :=
  let b := s.1.1 1
  let x := s.2.1.1 0
  let y := s.2.1.1 1
  let c := s.2.1.2
  let u := n*x+l*y+k*c
  let r := max (U-u) 0
  let M := Reaction.mach r
  let p := M*r
  let ratio := (M^2-1)/(M^2+2)
  let g := 1 + max (heat s.2.2) 0
  let spring := A*b+B*b^2*b
  let D := m*l-n^2
  let dx := (-g*((3*l-17*n/4)*x+(17*l/4-121*n/16)*y)+n*spring)/D
  let dy := p-(g*((17*m/4-3*n)*x+(121*m/16-17*n/4)*y)+m*spring)/D
  (s.2.1,(vec2 dx dy,p),![g*(x+y)^2,g*(x+2*y)^2,g*(x+5*y/4)^2,g*y^2],
    p*r*ratio/2,M*ratio,p*u+r*(1+p)/2)

theorem mixed_damping (v : Duo) (z : Book) :
    let g := 1 + max (heat z) 0
    mixedDamping v z 0 = g*(3*v 0+17*v 1/4) ∧
    mixedDamping v z 1 = g*(17*v 0/4+121*v 1/16) := by
  have h := gram_forcing (0,v,z)
  simpa only [forcing,readout,vec2_zero,vec2_one,one_mul,mul_one,mul_comm _ (2:ℝ),
    sub_right_inj,mixedDamping] using h

theorem mixed_compression (U u : ℝ) :
    let r := max (U-u) 0
    let M := Reaction.mach r
    let p := M*r
    let ratio := (M^2-1)/(M^2+2)
    (Reaction.heat (U-u), Sweep.reversible (U-u), Sweep.supply U u) =
      (p*r*ratio/2,M*ratio,p*u+r*(1+p)/2) := by
  have h := congrArg (fun t : ℝ × ℝ × ℝ => (t.1,t.2.1)) (compression_forms (-(U-u)))
  simp only [neg_neg,Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2 rfl)

theorem mixed_packed (M : ℝ) : mixedField M = packedMixed (mass0 lake) (mass1 lake)
    (mass2 lake) (momentA lake) (momentB lake) tailMass (incident M) := by
  funext s
  obtain ⟨h0,h1⟩ := mixed_damping s.2.1.1 s.2.2
  simp only [mixedField,mixedAccel,h0,h1,mixedPush,mixedRates,mixed_compression,readMixed,
    packedMixed,Prod.mk.injEq,true_and,and_true,Reaction.push]
  constructor
  · have diff (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a-c) (b-d) := by
      ext j
      fin_cases j <;> rfl
    rw [invert2,diff,determinant2]
    apply congrArg₂ vec2 <;> ring
  · funext i
    fin_cases i
    · change _ * ((1:ℝ)*s.2.1.1 0+1*s.2.1.1 1)^2 = _ * (s.2.1.1 0+s.2.1.1 1)^2
      ring
    · change _ * ((1:ℝ)*s.2.1.1 0+2*s.2.1.1 1)^2 = _ * (s.2.1.1 0+2*s.2.1.1 1)^2
      ring
    · change _ * ((1:ℝ)*s.2.1.1 0+5/4*s.2.1.1 1)^2 = _ * (s.2.1.1 0+5*s.2.1.1 1/4)^2
      ring
    · change _ * ((0:ℝ)*s.2.1.1 0+1*s.2.1.1 1)^2 = _ * (s.2.1.1 1)^2
      ring

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.mixed_damping
#print axioms Kasumi.FreeBoundary.Medium.mixed_compression
#print axioms Kasumi.FreeBoundary.Medium.mixed_packed
