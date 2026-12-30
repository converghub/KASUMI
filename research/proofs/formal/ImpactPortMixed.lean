import ImpactPortMixMap
import ImpactLensExact

/-! Two broad thermal measurements and three actual finite-volume outputs determine all eight terms. Only the flat and uniformly enlarged shear-layer shapes are needed. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

open scoped Topology

def device (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ)
    (m n j : ℕ) : Heat :=
  let y := LensExact.readings LensExact.broad_legal hp r f c v T a b
  let z := observe r T a b m n j
  ![y 0,y 1,z 0,z 1,z 2]

theorem device_eq (hp : 0 < p) (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    device hp r f c v T a b m n j =
      mixed (meshStep T n) p m n j (physicalChannels (report r f c v T a b)) := by
  simp only [device,LensExact.calibrated LensExact.broad_legal f v hp hD hb hT ht,
    sampled f v hD hb hT ht hm hn]
  funext i
  fin_cases i
  · simp [mixed,LensExact.simulate]
    ring
  · simp [mixed,LensExact.simulate]
    ring
  all_goals rfl

theorem physical_mixed (hp : 0 < p) (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    let h := meshStep T n
    let y := device hp r f c v T a b m n j
    let x := decodeMix h p m n j y
    x = physicalChannels (report r f c v T a b) ∧
      lift h m n j x = budget r f c v T a b m n j ∧
      triple (lift h m n j x) = infer h n j (side y) := by
  have hh : 0 < meshStep T n := div_pos hT (Nat.cast_pos.mpr hn)
  simp only [device_eq f v hp hD hb hT ht hm hn,left_inverse hp hh hm hn hj,side_eq,three hh hn hj,
    band_lift f v hD hb hT ht hm hn,and_self]

theorem neighbourhood (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Heat, dist y (device hp r f c v T a b m n j) ≤ δ →
      ∃ q g, Alternative r f c v T q g ∧ device hp q g c v T a b m n j = y := by
  have hh : 0 < meshStep T n := div_pos hr.start (Nat.cast_pos.mpr hn)
  let U := restoration hp hh hm hn hj
  have hU := U.toLinearMap.continuous_of_finiteDimensional
  have ht := hr.duration.le.trans (min_le_left _ _)
  let x := physicalChannels (report r f c v T a b)
  let S := sensor (meshStep T n) p m n j
  have hz := hU.tendsto (S x)
  change Filter.Tendsto U _ (𝓝 (restoration hp hh hm hn hj (sensor (meshStep T n) p m n j x))) at hz
  rw [restore_sensor] at hz
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hz.eventually (physical_interior f v hr hb))
  rw [device_eq f v hp hr.fixed hb hr.start ht hm hn]
  refine ⟨δ/2,half_pos hδ,fun y hy => ?_⟩
  obtain ⟨q,g,hq,he⟩ := hd (hy.trans_lt (half_lt_self hδ))
  have ha := hq.admissible
  refine ⟨q,g,hq,?_⟩
  rw [device_eq g v hp ha.fixed hb ha.start (ha.duration.le.trans (min_le_left _ _)) hm hn,he]
  exact (LinearEquiv.ofBijective _ (sensor_bijective hp hh hm hn hj)).apply_symm_apply y

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.device_eq
#print axioms Kasumi.Impact.Port.physical_mixed
#print axioms Kasumi.Impact.Port.neighbourhood
