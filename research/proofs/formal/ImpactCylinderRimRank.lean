import ImpactCylinderRimProportional

/-! A local linear rank obstruction realized by genuine coupled states.
The same indistinguishable pair works for all transverse subbands and
frames on each chosen width profile. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open scoped Topology

def lensForm (c : Arc) (g : Lens) : Channels →ₗ[ℝ] ℝ where
  toFun := fun x => x 0 + sectionMoment g c driftZone/2 * x 1 +
    3*sectionMoment g c (lossZone false) * x 2 +
    3/7*sectionMoment g c (lossZone true) * x 3 + g.span 1 * x 4
  map_add' := fun x y => by simp only [Pi.add_apply]; ring
  map_smul' := fun t x => by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def lensDesign {n : ℕ} (c : Arc) (S : Fin n → Lens) : Channels →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => lensForm c (S i)

theorem null_heat {n : ℕ} (hn : n < 5) (S : Fin n → Lens) :
    ∃ z : Channels, z ≠ 0 ∧ lensDesign c S z = 0 := by
  by_contra! h
  have hi : Function.Injective (lensDesign c S) := by
    intro x y he
    by_contra hx
    exact h (x-y) (sub_ne_zero.mpr hx) (by rw [map_sub,he,sub_self])
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  simp [Channels] at hk
  omega

variable {r c} {T a b : ℝ}

theorem shape_scaled (w : Vec) (hr : InteriorRun r c T) (h : a < b) (g : Lens)
    {u z : ℝ} (hz : Band c u z) :
    (b-a) * thermalRead g r f c w T u z =
      (z-u) * lensForm c g (physicalChannels (report r f c v T a b)) := by
  rw [shape_response f w _ hr.fixed hz hr.start (hr.duration.le.trans (min_le_left _ _))]
  have he := congrArg (lensForm c g) (width_scale f c v w hr.fixed h hz.ordered hr.start)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  exact he

theorem rank_obstruction (hr : InteriorRun r c T) (hb : Band c a b) {n : ℕ}
    (hn : n < 5) (S : Fin n → Lens) :
    ∃ q g, Alternative r f c v T q g ∧
      physicalChannels (report r f c v T a b) ≠ physicalChannels (report q g c v T a b) ∧
      ∀ i w u z, Band c u z → thermalRead (S i) r f c w T u z = thermalRead (S i) q g c w T u z := by
  let x := physicalChannels (report r f c v T a b)
  obtain ⟨y,hy,he⟩ := null_heat c hn S
  have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • y := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨t,hp,q,g,hq,hg⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (physical_interior f v hr hb))).exists
  refine ⟨q,g,hq,?_,fun i w u z hz => ?_⟩
  · rw [hg]
    exact fun h => smul_ne_zero (ne_of_gt (show 0 < t from hp)) hy (left_eq_add.mp h)
  apply mul_left_cancel₀ (sub_pos.mpr hb.ordered).ne'
  rw [shape_scaled f v w hr hb.ordered _ hz,shape_scaled g v w hq.admissible hb.ordered _ hz,hg,
    map_add,map_smul,show lensForm c (S i) y = 0 from congrFun he i,smul_zero,add_zero]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.null_heat
#print axioms Kasumi.Impact.Atlas.Cylinder.shape_scaled
#print axioms Kasumi.Impact.Atlas.Cylinder.rank_obstruction
