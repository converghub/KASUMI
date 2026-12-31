import ImpactCylinderRimCalibrated

/-! A fourth observation is necessary with exact initial amplitude.
The extra row is the drag coordinate. The two physical alternatives
then have identical calibrations, even when entire normalized solver
paths are available in addition to the chamber readings. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Topology

theorem null_fixed {n : ℕ} (hn : n < 4) (S : Fin n → Lens) :
    ∃ z : Channels, z ≠ 0 ∧ z 1 = 0 ∧ lensDesign c S z = 0 := by
  let A : Channels →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    LinearMap.pi (Fin.cons (LinearMap.proj 1) (fun i => lensForm c (S i)))
  by_contra! h
  have hi : Function.Injective A := by
    intro x y he
    by_contra hx
    have hz : A (x-y) = 0 := by rw [map_sub,he,sub_self]
    apply h (x-y) (sub_ne_zero.mpr hx) (congrFun hz 0)
    funext i
    simpa [A,lensDesign] using congrFun hz i.succ
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  simp [Channels] at hk
  omega

variable {r c} {T a b : ℝ}

theorem rank_fixed (hr : InteriorRun r c T) (hb : Band c a b) {n : ℕ}
    (hn : n < 4) (S : Fin n → Lens) :
    ∃ q g, Alternative r f c v T q g ∧ amplitude q a b = amplitude r a b ∧
      physicalChannels (report r f c v T a b) ≠ physicalChannels (report q g c v T a b) ∧
      ∀ i w u z, Band c u z → thermalRead (S i) r f c w T u z = thermalRead (S i) q g c w T u z := by
  let x := physicalChannels (report r f c v T a b)
  obtain ⟨y,hy,h₁,he⟩ := null_fixed c hn S
  have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • y := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨t,hp,q,g,hq,hg⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (physical_interior f v hr hb))).exists
  refine ⟨q,g,hq,?_,?_,fun i w u z hz => ?_⟩
  · apply same_amplitude f v hr hb (g:=g) hq.admissible
    simpa [x,h₁,physicalChannels] using congrFun hg 1
  · rw [hg]
    exact fun h => smul_ne_zero (ne_of_gt (show 0 < t from hp)) hy (left_eq_add.mp h)
  apply mul_left_cancel₀ (sub_pos.mpr hb.ordered).ne'
  rw [shape_scaled f v w hr hb.ordered _ hz,shape_scaled g v w hq.admissible hb.ordered _ hz,hg,
    map_add,map_smul,show lensForm c (S i) y = 0 from congrFun he i,smul_zero,add_zero]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.null_fixed
#print axioms Kasumi.Impact.Atlas.Cylinder.rank_fixed
