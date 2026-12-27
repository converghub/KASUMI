import PressureWorkCaps

/-! All symbols entering the six aggregate caps come from a scaled row certificate and directed face sums. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

variable (f H : Vec E) (a : Vec V)

structure Totals where
  L : ℝ
  m : ℝ
  smin : ℝ
  smax : ℝ
  defect : ℝ
  face : ℝ
  corrected : ℝ
  factor : ℝ

variable (d : Totals)

def share := (∑ i, a i)/denom g
def routed := moved H d.m d.L
def received := adjust g p a d.L (share g a)
def cutCost : ℝ := if cuts g p a d.L=0 then 0 else 1

def aggregate : Caps :=
  let T := storageCap g p a d.L (∑ i, a i) d.smin
  let Y := (∑ i, (|saved g f a d.L i|+cutCost g p a d)^2)/(d.L^2*d.smin)
  let C := d.face/d.factor + (∑ i, (B g H i)^2)/((d.m*d.L)^2*d.smax)
  ⟨d.defect,d.face,T,d.corrected+T,d.defect+Y,C⟩

structure Verified : Prop where
  Lpos : 0 < d.L
  mpos : 0 < d.m
  slo : 0 < d.smin
  shi : 0 < d.smax
  factor : 0 < d.factor
  least : ∀ i, 0 < g.s i → d.smin ≤ g.s i
  most : ∀ i, g.s i ≤ d.smax
  supported : CanAbsorb g a
  cut : ∀ i, |productError g p a d.L i| ≤ 1
  exact : Checks g f H a d.m d.L (share g a)
  route : CanAbsorb g (B g (routed H d))
  defBound : sqN (R g) (defect g u p f) ≤ d.defect
  faceBound : sqN (R g) (routed H d) ≤ d.face
  inflation : d.face ≤ d.factor*sqN (R g) (routed H d)
  mixed : sqN (R g) (defect g u p f-routed H d) ≤ d.corrected

variable {u p f H a d} (hv : Verified g u p f H a d)
include hv

theorem aggregate_ok :
    Certified g u p f (routed H d) (received g p a d) (aggregate g p f H a d) := by
  have he : Valid g p f (routed H d) (received g p a d) :=
    integer_valid g p hv.mpos hv.Lpos hv.supported hv.exact
  have ht : sqN g.s (received g p a d) ≤
      storageCap g p a d.L (∑ i, a i) d.smin :=
    storage_bound g hv.Lpos hv.slo hv.least hv.supported hv.cut
  refine ⟨he,hv.route,hv.defBound,hv.faceBound,ht,add_le_add hv.mixed ht,?_,?_⟩
  · rw [cost,sub_zero]
    exact add_le_add hv.defBound (reaction_cap g hv.Lpos hv.slo hv.least
      (bound_cuts g p a d.L hv.cut) he hv.route)
  refine add_le_add ((div_le_iff₀ hv.factor).mpr ?_)
    (separation_cap g hv.Lpos hv.shi hv.mpos H hv.most hv.route)
  rw [mul_comm]; exact hv.inflation

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.aggregate_ok
