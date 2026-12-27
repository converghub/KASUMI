import PressureExactGraph
import PressureWorkAdapted

/-! At an interior maximum the threshold equation and slope equation form a critical affine pencil even if the operator is singular. -/
noncomputable section
namespace Kasumi.PressureExact
open Finset PressureWork

variable {V E : Type*} [Fintype V] [Fintype E] (g k : Mesh V E)

def constantTerm (u : Vec E) (p : Vec V) (f : Vec E) (q : ℝ) :=
  sqN (R g) u - sqN (R g) f - sqN g.s p - (q+q)

structure RationalCase (u : Vec E) (p : Vec V) (f : Vec E) : Prop where
  conductance : RationalVec g.w
  initial : RationalVec g.s
  terminal : RationalVec k.s
  predicted : RationalVec u
  pressure : RationalVec p
  saved : RationalVec f

variable {u : Vec E} {p : Vec V} {f : Vec E}
  {x : ℝ} {y : ℂ} (hx : x ∈ Domain) (hs : SameLayout g k) (hw : g.w=k.w)

theorem constant_fixed (hc : RationalCase g k u p f) (h : Related x y) (q : ℚ) :
    Tracks x y (constantTerm g u p f q) (constantTerm g u p f q) := by
  have hr := fixed_resistance g h (fixed_rat hc.conductance)
  unfold constantTerm
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ratCast]
  exact tracks_sub (tracks_sub
    (tracks_sub (fixed_square hr (fixed_rat hc.predicted)) (fixed_square hr (fixed_rat hc.saved)))
    (fixed_square (fixed_rat hc.initial) (fixed_rat hc.pressure)))
    (tracks_add (tracks_rat q) (tracks_rat q))

omit [Fintype V] in
include hs hw in
theorem path_pencil (z : Vec V) :
    A (interpolate g k hx) z=A g z+x • diagonal (k.s-g.s) z := by
  rw [path_A g k hx hs,storage_increment g k hs hw,convex]
  module

omit [Fintype E] in
theorem stored_pencil (z : Vec V) :
    sqN (interpolate g k hx).s z=sqN g.s z+x*sqN (k.s-g.s) z := by
  simp only [sqN,bil_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change convex x g.s k.s i*z i*z i=_
  rw [convex_value,Pi.sub_apply]
  ring

theorem work_eqn (u : Vec E) (p : Vec V) (f : Vec E) {z : Vec V}
    (hz : Solves g u z) : error g u p f z =
    (sqN (R g) u - sqN (R g) f - sqN g.s p - dot V z (B g u))/2 := by
  rw [error,stored,value,energy,←green,show A g z = _ from hz]
  ring

include hw in
theorem contact_iff (u : Vec E) (p : Vec V) (f : Vec E) {z : Vec V}
    (hz : Solves (interpolate g k hx) u z) (q : ℝ) :
    workAt g k u p f x=q ↔ dot V z (B g u)=constantTerm g u p f q-x*sqN (k.s-g.s) p := by
  have hR : R (interpolate g k hx) = R g := by funext;rw [R,R,fixed_weight g k hx hw]
  rw [evaluated g k u p f hx hz,work_eqn _ u p f hz,hR,stored_pencil,constantTerm]
  change (_-dot V z (B g u))/2=_ ↔ _
  constructor <;> intro he <;> linarith only [he]

include hs hw in
theorem critical_peak (u : Vec E) (p : Vec V) (f : Vec E) {z : Vec V}
    (hz : Solves (interpolate g k hx) u z) {q : ℝ}
    (h₀ : 0 < x) (h₁ : x < 1) (hp : PeakAt (workAt g k u p f) x)
    (he : workAt g k u p f x=q) :
    Critical (A (interpolate g k hx)) (diagonal (k.s-g.s)) x
      (constantTerm g u p f q) (sqN (k.s-g.s) p) (B g u) z :=
  ⟨hz,(contact_iff g k hx hw u p f hz q).mp he,by
    rw [diag_dot]
    exact (peak_interior g k hs hw p f hx hz h₀ h₁).mp hp⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.constant_fixed
#print axioms Kasumi.PressureExact.path_pencil
#print axioms Kasumi.PressureExact.stored_pencil
#print axioms Kasumi.PressureExact.work_eqn
#print axioms Kasumi.PressureExact.contact_iff
#print axioms Kasumi.PressureExact.critical_peak
