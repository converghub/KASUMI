import MomentOutward

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def affine (x t p : ℝ) := x+t*(p-x)
def zoom (E : Jet) (x t : ℝ) : Jet := fun i p => t^i*E i (affine x t p)
def rateAt (E : Jet) (x t p : ℝ) := -(p-x)*E 1 (affine x t p)
def velocity (b : Range) (N : ℕ) (E : Jet) (x t : ℝ) :=
  testSum (ringTrain b N 0).points (rateAt E x t)-
  testSum (ringTrain b N Real.pi).points (rateAt E x t)

theorem affine_der (x t p : ℝ) : HasDerivAt (affine x t) t p := by
  simpa only [mul_one] using ((((hasDerivAt_id' p).sub_const x).const_mul t).const_add x)

theorem velocity_eq (b : Range) (N : ℕ) (E : Jet) (x t : ℝ) :
    t*velocity b N E x t=speedSum b N (zoom E x t) x := by
  have he : (fun p => t*rateAt E x t p)=outward (zoom E x t) x := by
    funext p; simp only [outward,rateAt,zoom,pow_one]; ring
  rw [velocity,mul_sub,←test_scale,←test_scale,he,speedSum]

variable (h : Smooth a N D)
include h

theorem zoom_smooth (b : Range) (x t : ℝ) :
    Smooth b N (zoom (extend a D N) x t) := by
  constructor
  · intro i hi
    have hc : Continuous (affine x t) := continuous_iff_continuousAt.mpr
      fun p => (affine_der x t p).continuousAt
    have he : Continuous (extend a D N i) := cont_continued h _ _ (by omega)
    exact (continuous_const.mul (he.comp hc)).continuousOn
  intro i hi p _
  have hd := (((global h hi _).hasDerivAt.comp p (affine_der x t p))).const_mul (t^i)
  unfold zoom
  convert hd using 1
  rw [pow_succ]
  ring

variable (hn : 2≤N)
include hn
theorem many_rate (xs : List ℝ) (x t : ℝ) :
    HasDerivAt (fun r => testSum xs (zoom (extend a D N) x r 0))
      (testSum xs (rateAt (extend a D N) x t)) t := by
  induction xs with
  | nil => simpa only [testSum,List.map_nil,List.sum_nil] using hasDerivAt_const t (0:ℝ)
  | cons p xs ih =>
    have he := (global h (show 0+1<N by omega) (affine x t p)).hasDerivAt.comp t
      (((hasDerivAt_id' t).mul_const (p-x)).const_add x)
    have hd : HasDerivAt (fun r => zoom (extend a D N) x r 0 p) (rateAt (extend a D N) x t p) t := by
      rw [rateAt,neg_mul]
      simpa [Function.comp_def,affine,zoom,mul_comm] using he
    exact hd.add ih

theorem radius_der (b : Range) (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun r => extremum b m (zoom (extend a D N) x r))
      (velocity b m (extend a D N) x t) t :=
  (many_rate h hn _ x t).sub (many_rate h hn _ x t)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.affine_der
#print axioms Kasumi.Buried.Moment.velocity_eq
#print axioms Kasumi.Buried.Moment.zoom_smooth
#print axioms Kasumi.Buried.Moment.many_rate
#print axioms Kasumi.Buried.Moment.radius_der
