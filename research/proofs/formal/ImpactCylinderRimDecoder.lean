import ImpactCylinderRimCapture

/-! Explicit rational inverse. It takes only the known width increment
and the five scalar flux-minus-work readings as arguments. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def heatWeights (p : ℝ) : Fin 5 → Channels :=
  ![![(p+1)/p,-1/p,0,0,0],
    ![0,35/(12*p),-175/(16*p),245/(24*p),-35/(16*p)],
    ![0,4729/(7776*p),49375/(10368*p),-110285/(15552*p),17843/(10368*p)],
    ![0,-8113/(7776*p),40985/(10368*p),-58555/(15552*p),8869/(10368*p)],
    ![-1/p,-40/(27*p),20/(9*p),35/(54*p),-7/(18*p)]]

def recoverHeat (p : ℝ) (s : Channels) : Channels := fun i => ∑ j, heatWeights p i j * s j

def amplification (p : ℝ) : Channels :=
  ![1+2/p,105/(4*p),110285/(7776*p),8309/(864*p),155/(27*p)]

variable {p : ℝ} (hp : 0 < p)

theorem heat_inverse (x : Channels) (h : p ≠ 0) : recoverHeat p (forwardHeat p x) = x := by
  funext k
  fin_cases k <;>
    simp [recoverHeat,heatWeights,forwardHeat,rawTotal,Fin.sum_univ_five] <;>
    field_simp <;> ring

theorem weight_norm (k : Fin 5) (h : 0 < p) :
    ∑ j, |heatWeights p k j| = amplification p k := by
  fin_cases k <;> simp [heatWeights,amplification,Fin.sum_univ_five,abs_div,abs_mul,
      abs_of_pos h,abs_of_pos (add_pos h one_pos)] <;>
    field_simp <;> ring

variable {r c} {T a b : ℝ}

theorem physical_eq (c : Arc) :
    physicalChannels (report r f c v T a b) =
      Flow.heats (flight r f c v) (traction r f c v) (Control.unit (window r c v T a b)) := by
  funext k
  fin_cases k <;> rfl

theorem five_recovered (hD : r.D = 0) (hb : Band c a b)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    recoverHeat p (capture p hp r f c v T a b) =
      Flow.heats (flight r f c v) (traction r f c v) (Control.unit (window r c v T a b)) := by
  rw [measured_heats f v hp hD hb hT ht,heat_inverse _ hp.ne',physical_eq]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.heat_inverse
#print axioms Kasumi.Impact.Atlas.Cylinder.weight_norm
#print axioms Kasumi.Impact.Atlas.Cylinder.physical_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.five_recovered
