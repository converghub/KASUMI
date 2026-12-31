import ImpactPortDistance
import ImpactCylinderRimExperiment

/-! Application to the curved three-phase weak solutions. The cell uses the observed band mass. Power consistency follows by integrating the continuum fields. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def strength (r : Rig) (a b : ℝ) := blockMass r a b*r.d.α^2

def budget (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) (m n j : ℕ) :=
  run (report r f c v T a b) (amplitude r a b) (mesh m (strength r a b))
    r.d.ν r.d.k T (meshStep T n) n j

theorem strength_pos (r : Rig) (hb : a < b) : 0 < strength r a b :=
  mul_pos (block_positive r hb) (pow_pos r.d.shear _)

theorem match_band (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    Matched (report r f c v T a b) (amplitude r a b) (strength r a b) r.d.ν r.d.k T := by
  obtain ⟨_,hf,hs,_⟩ := chamber_laws f c v hD hb.ordered hT
  refine ⟨(band_balance f v hb hT ht).2.2.1,stored_constant f c v hD,
    drag_exact f v c hD hb.ordered hT,?_,?_⟩
  · rw [hf,liquid,strength]
    ring
  rw [hs,material,strength]
  ring

theorem band_lift (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    budget r f c v T a b m n j =
      lift (meshStep T n) m n j (physicalChannels (report r f c v T a b)) :=
  factorization (match_band f v hD hb hT ht) (amplitude_positive r hb.ordered)
    (strength_pos r hb.ordered) r.d.viscosity.le r.d.stiffness.le
    (div_pos hT (Nat.cast_pos.mpr hn)) hm hn (last_step hn) j

theorem band_sum (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    let u := amplitude r a b
    let h := meshStep T n
    let z := numerical u (mesh m (strength r a b)) r.d.ν r.d.k T h (approx u h j)
    (∑ i, budget r f c v T a b m n j i) =
      Balance.reading z n (report r f c v T a b) :=
  (signed (match_band f v hD hb hT ht) (amplitude_positive r hb.ordered)
    (room hm (strength_pos r hb.ordered)).le r.d.viscosity.le r.d.stiffness.le
    (div_pos hT (Nat.cast_pos.mpr hn)) hn (last_step hn) j).1

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.strength_pos
#print axioms Kasumi.Impact.Port.match_band
#print axioms Kasumi.Impact.Port.band_lift
#print axioms Kasumi.Impact.Port.band_sum
