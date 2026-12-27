import FanRead

/-! The expanded thermal and conservative fields are observable through additive sensors. The odd and even powers of slip contribute separately. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

structure Probe where
  tangent : ℝ → ℝ
  normal : ℝ → ℝ
  linear : ℝ
  square : ℝ
  press : ℝ
  offset : ℝ
  ct : Continuous tangent
  cn : Continuous normal

variable (v : Probe) (i : I) (D B z t : ℝ)
def probe : Gauge := fun q =>
  (v.tangent ((q i).v 2)+v.normal ((q i).v 0)+v.linear*(q i).v 1+v.square*((q i).v 1)^2)*(q i).ρ+
    v.press*(q i).p + v.offset
def basis (u : ℝ) := v.tangent (u*thin t)+v.linear*B+v.square*B^2
def intercept (u : ℝ) := v.press*u+span t*v.offset
def compare := Buried.sensor i (basis v B t) v.normal (intercept v t)
def oddWeight := j i*s i*(v.linear+2*v.square*B)
def evenWeight := j i*v.square*(s i)^2
def defect := v.tangent (z*thin t)-v.tangent ((z+s i*Buried.amp t)*thin t)

def term (w : Field) (t x : ℝ) (n : ℕ) := w.base.ρ t*(w.a t x)^n

theorem basis_ct : Continuous (basis v B t) := by
  unfold basis
  have := v.ct
  fun_prop

theorem compare_ct {x : ℝ} {w : Field} (l : Local w t x) :
    ContinuousAt (fun y => compare v i B t (Buried.value D (fun _ => z) 0 w.base t y)) x := by
  simp only [compare,Buried.sensor,Buried.value,Buried.state,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hu := l.base.longitudinal.continuousAt
  have hv := l.base.transverse.continuousAt
  have hc := basis_ct v B t
  have he := v.cn
  fun_prop

theorem split_probe {w : Field} (ht : 0 ≤ t) (x d : ℝ)
    (hd : v.tangent ((z+w.base.v t x)*thin t) =
      v.tangent ((z+w.base.v t x+s i*w.base.a t)*thin t)+d) :
    span t*probe v i (value D B z w t x) =
      compare v i B t (Buried.value D (fun _ => z) 0 w.base t x)
      + oddWeight v i B*term w t x 1+evenWeight v i*term w t x 2+
      j i*d*w.base.ρ t := by
  simp only [probe,value,state,density,pressure,compare,Buried.sensor,Buried.value,
    Buried.state,basis,intercept,term,oddWeight,evenWeight,Matrix.cons_val_zero,
    Matrix.cons_val_one,SlipShock.final_coord,mul_one,pow_one,hd]
  linear_combination
    ((v.tangent ((z+w.base.v t x+s i*w.base.a t)*thin t)+d+v.normal (D+w.base.u t x)+
      v.linear*(B+s i*w.a t x)+v.square*(B+s i*w.a t x)^2)*j i*w.base.ρ t+
      v.press*j i*w.base.p)*span_reciprocal ht

end Kasumi.Fan
#print axioms Kasumi.Fan.basis_ct
#print axioms Kasumi.Fan.compare_ct
#print axioms Kasumi.Fan.split_probe
