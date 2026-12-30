import ImpactAdaptiveReach
import ImpactAdaptiveAll

/-! Every realized history of a sufficiently large trial must have full rank, including early stopping and arbitrarily inconsistent repeat errors within the stated radii. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
open Atlas.Realization (Admissible Tail)
open Design (Grid)
local notation "Channel" => Design.Channel
variable {T p a B t s : ℝ} {x v : Heat} {d : Grid} {n : ℕ} {R : EightVector}
variable {e y : Channel → ℝ} {tree : Survey Channel n}

open Coupled Atlas
open Crossing (Profile)
open Rail (Rig)
open Hull (Setting Trial)
open Realization (anchor Calibration visible all_integrals)
variable {S : Setting} {g : Profile} {r : Rig} {hp : 0 < p}


open scoped Classical
variable {qs : List Channel} {z : EightVector}

theorem rank_trace (h : Guards S T hp d e tree B)
    (hx : x ∈ realizable S T) (hr : Reach (realizable S T) x B)
    (ht : Trace (Design.response T p x) e tree qs z) :
    Function.Injective (route T p qs.dedup) := by
  by_contra hn
  obtain ⟨v,j,hj,hv,hk⟩ := Design.kernel_vector hn
  obtain ⟨c,hd,ha⟩ := hr v hv
  have hm : Trace (Design.response T p (x+c • v)) e tree qs z := by
    refine transport ht (fun i hi => ?_)
    let L := Design.scalar T p i
    have hv' : L v = 0 := null_readings hk i (List.mem_dedup.mpr hi)
    change L x = L (x+c • v)
    rw [map_add,map_smul,hv',smul_zero,add_zero]
  have hl := (bound_iff.mp h x hx qs z ht).2 (j.castLE (by decide))
  have hu := (bound_iff.mp h _ ha qs z hm).2 (j.castLE (by decide))
  rw [initial,abs_le] at hl hu
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hj,mul_one] at hu
  exact (not_le.mpr hd) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem needed (hc : Configured S) (hT : 0 < T) (h : Guards S T hp d e tree B)
    (ht : Trial S T x r g) (hs : 2*B < scaleAt (excess S T x))
    (hr : Trace (sensors hp S T r g) e tree qs z) :
    Required T p qs.dedup := by
  have hn := (abs_nonneg _).trans ((h x (Set.mem_univ _) r g ht qs z hr).2 0)
  rw [hardware hp T S x r g ht] at hr
  have hx : x ∈ realizable S T := ⟨_,_,ht⟩
  have hi := rank_trace h hx (tilted hc hT hx hn hs) hr
  exact ⟨hi,le_of_not_gt (fun hu => Design.short_path hu _ hi),
    (chambers hi).1,(chambers hi).2,Hull.Acquisition.three hi,independent hi⟩

theorem at_least_five (hc : Configured S) (hT : 0 < T) (h : Guards S T hp d e tree B)
    (he : 0 ≤ e) : 5 ≤ n := by
  obtain ⟨x,hx,hr⟩ := outside hc hT B
  let y := Design.response T p x
  have hh := rank_trace h hx hr (fixed (y:=y) tree fun i => by simpa [y] using he i)
  exact le_trans (le_of_not_gt (fun hn => Design.short_path hn _ hh)) (used_budget y tree)

theorem five (hc : Configured S) (hT : 0 < T) (hp : 0 < p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hl : Design.refined t s ≤ e)
    (hu : e ≤ Design.charge t s) (d : Grid) :
    IsLeast {n | ∃ tree : Survey Channel n, Guards S T hp d e tree (Design.ceiling p t s)} 5 := by
  refine ⟨⟨_,always S hT hp ht hs hu d⟩,?_⟩
  rintro n ⟨tree,h⟩
  exact at_least_five hc hT h ((Design.charge_pos ht hs).trans hl)

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.rank_trace
#print axioms Kasumi.Impact.Port.Adaptive.needed
#print axioms Kasumi.Impact.Port.Adaptive.at_least_five
#print axioms Kasumi.Impact.Port.Adaptive.five
