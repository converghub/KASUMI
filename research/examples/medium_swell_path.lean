import medium_swell_reduce

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def swellDown := swellCoords.prodMap (swellCoords.prodMap (ContinuousLinearMap.id ℝ Book))
def swellUp := swellPut.prodMap (swellPut.prodMap (ContinuousLinearMap.id ℝ Book))

def swellReading (v : Trio) := axialMass * v.1 0 + mass2 lake * v.1 1 + v.2

def swellDrive (M : ℝ) (q v : Trio) (z : Book) : Trio :=
  Reaction.push (incident M - swellReading v) • (vec2 1 1,(1:ℝ)) -
    (swellInverse (swellForce q.1 v.1 z),0)

def swellRates (M : ℝ) (v : Trio) (z : Book) : Book :=
  let U := incident M
  let u := swellReading v
  (fun i => (1 + max (heat z) 0) * (readout (channel i) v.1)^2,
    Reaction.heat (U-u), Sweep.reversible (U-u), Sweep.supply U u)

def swellField (M : ℝ) (y : State Trio) : State Trio :=
  (y.2.1,swellDrive M y.1 y.2.1 y.2.2,swellRates M y.2.1 y.2.2)

theorem swell_drive (M : ℝ) (q v : Ocean) (z : Book) :
    (swellLift M).accel (q,v,z) =
      swellPut (swellDrive M (swellCoords q) (swellCoords v) z) := by
  rw [swell_accel,swellDrive,map_sub,map_smul,swell_mode_put,swell_carrier_put,
    swellPush,swell_reading]
  rfl

theorem swell_rates (M : ℝ) (v : Ocean) (z : Book) :
    changes (swell M) v z = swellRates M (swellCoords v) z := by
  have he : ⟪gram swellL lake swellMode,v⟫ = swellReading (swellCoords v) := swell_reading v
  simp only [changes,swell,weighted,massPort,swellBase,swellPort,pulse,factor,Port.loss,Port.rev,
    Port.shock,Port.input,integral_dirac,one_mul,inner_zero_right,add_zero,swell_channel,
    he,swellRates,readout_eq]
  rfl

theorem swell_project (M : ℝ) (y : State Ocean) :
    swellDown (drift (swellLift M) y) = swellField M (swellDown y) := by
  rcases y with ⟨q,v,z⟩
  change (swellCoords v,swellCoords ((swellLift M).accel (q,v,z)),changes (swell M) v z) = _
  rw [swell_drive,swell_left,swell_rates]
  rfl

def omittedMode := ContinuousLinearMap.id ℝ Ocean - swellPut.comp swellCoords

theorem omitted_zero (a : Trio) : omittedMode (swellPut a) = 0 := by
  change swellPut a - swellPut (swellCoords (swellPut a)) = 0
  rw [swell_left,sub_self]

theorem omitted_path {T t : ℝ} {f : ℝ → Ocean} (ht : t ∈ Icc 0 T) (hf : f 0 = 0)
    (hd : ∀ s ∈ Icc 0 T, ∃ d, HasDerivAt f d s ∧ omittedMode d = 0) :
    omittedMode (f t) = 0 := by
  apply ext_inner_left ℝ
  intro w
  let P := (innerSL ℝ w).comp omittedMode
  have hh : ∀ s ∈ Icc 0 T, HasDerivAt (fun u => P (f u)) 0 s := by
    intro s hs
    obtain ⟨d,h,hz⟩ := hd s hs
    refine (P.hasFDerivAt.comp_hasDerivAt s h).congr_deriv ?_
    simp [P,hz]
  have he := trace_affine ht hh
  simpa [hf,P] using he

variable {M T t : ℝ} {x : ℝ → State Ocean} (hx : OrdinaryMotion (swell M) 0 0 T x)
    (ht : t ∈ Icc 0 T)
include hx ht

theorem swell_path :
    HasDerivAt (fun s => swellDown (x s)) (swellField M (swellDown (x t))) t ∧
    swellUp (swellDown (x t)) = x t := by
  have hp := (ordinary_path_iff (swellLift M)).mp hx
  refine ⟨(swellDown.hasFDerivAt.comp_hasDerivAt t (hp.2 t ht).2).congr_deriv
    (swell_project M (x t)),?_⟩
  have hv (u : ℝ) (hu : u ∈ Icc 0 T) : omittedMode (x u).2.1 = 0 := by
    apply omitted_path hu (f:=fun s => (x s).2.1) (by simp [hx.1,start])
    intro s hs
    refine ⟨_,first_rate (second_rate (hp.2 _ hs).2),?_⟩
    change omittedMode ((swellLift M).accel ((x s).1,(x s).2.1,(x s).2.2)) = 0
    rw [swell_drive,omitted_zero]
  have hq := omitted_path ht (f:=fun s => (x s).1) (by simp [hx.1,start])
    (fun s hs => ⟨_,(hx.2 s hs).2.1,hv s hs⟩)
  have fixed (u : Ocean) (hu : omittedMode u = 0) : swellPut (swellCoords u) = u :=
    (sub_eq_zero.mp (show u - swellPut (swellCoords u) = 0 from hu)).symm
  exact Prod.ext (fixed _ hq) (Prod.ext (fixed _ (hv _ ht)) rfl)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.swell_drive
#print axioms Kasumi.FreeBoundary.Medium.swell_rates
#print axioms Kasumi.FreeBoundary.Medium.swell_project
#print axioms Kasumi.FreeBoundary.Medium.omitted_zero
#print axioms Kasumi.FreeBoundary.Medium.omitted_path
#print axioms Kasumi.FreeBoundary.Medium.swell_path
