import ImpactCylinderRimJoint

/-! The competing instrument may inspect the entire family of C¹ chambers.
Only the width at the seam and the transverse length are capped. In
particular, away from the seam there is no upper bound for competitors.
The proposed instrument needs only five globally capped chambers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


structure View (c : Arc) (p a b : ℝ) where
  chamber : Lens
  frame : Vec
  low : ℝ
  high : ℝ
  interval : Band c low high
  size : high-low ≤ b-a
  seam : chamber.span 1 ∈ Icc (1:ℝ) (1+p)

def scan (r : Rig) (f : Profile) (c : Arc) (p T a b : ℝ) (d : View c p a b) :=
  thermalRead d.chamber r f c d.frame T d.low d.high

variable {r c} {p T a b : ℝ}

def selected (hp : 0 < p) (hb : Band c a b) (i : Fin 5) : View c p a b where
  chamber := compactLens p hp i
  frame := v
  low := a
  high := b
  interval := hb
  size := le_rfl
  seam := global_cap hp i 1

def fromFive (hp : 0 < p) (hb : Band c a b) (y : View c p a b → ℝ) :=
  closedDecode p fun i => y (selected v hp hb i)

theorem recover_scan (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    fromFive v hp hb (scan r f c p T a b) =
      physicalChannels (report r f c v T a b) := by
  change closedDecode p (fun k => thermalRead (compactLens p hp k) r f c v T a b) = _
  rw [capped_measure f v hp hD hb hT ht,compact_inverse _ hp.ne']

theorem closed_sub (p : ℝ) (x y : Channels) :
    closedDecode p (x-y) = closedDecode p x - closedDecode p y := by
  funext k
  simp only [closedDecode,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem compact_upper (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) {y : Channels} {ε : ℝ}
    (hy : ∀ k, |y k - thermalRead (compactLens p hp k) r f c v T a b| ≤ ε) (i : Fin 5) :
    |closedDecode p y i - physicalChannels (report r f c v T a b) i| ≤ compactCost p i * ε := by
  let s := fun k => thermalRead (compactLens p hp k) r f c v T a b
  have he : closedDecode p s = _ := recover_scan f v hp hb hD hT ht
  rw [← he]
  change |(closedDecode p y - closedDecode p s) i| ≤ _
  rw [← closed_sub,← compact_norm i hp,closedDecode,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.recover_scan
#print axioms Kasumi.Impact.Atlas.Cylinder.closed_sub
#print axioms Kasumi.Impact.Atlas.Cylinder.compact_upper
