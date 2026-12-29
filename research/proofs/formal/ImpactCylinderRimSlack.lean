import ImpactCylinderRimStrict

/-! Every finite set of views leaves strictly positive room above the
nominal drag ambiguity at any positive noise level. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Topology

def hardDirection (p : ℝ) := dragFloor p • dragMode p

variable {p ε δ : ℝ} {c : Arc} {a b : ℝ}

theorem strict_drag (c : Arc) (hp : 0 < p) {g : Lens} (hg : withinCap p g) :
    |lensForm c g (dragMode p)| < p*contrast/2 := by
  let G := fun y => g.span y - (1+p/2)
  have hc : Continuous G := g.smooth.continuous.sub continuous_const
  have he (y : ℝ) : |G y| ≤ p/2 := by
    unfold G
    rw [abs_le]
    constructor <;> linarith [(hg y).1,(hg y).2]
  have hl := strict_weight hp le_rfl cut_intervals.1 (by rw [cut_low_cube]; norm_num) hc he
  have hh := strict_weight hp zero_le_one cut_intervals.2 (by rw [cut_high_cube]; norm_num) hc he
  rw [drag_pairing]
  refine (abs_add_le _ _).trans_lt ((add_lt_add hl hh).trans_eq ?_)
  unfold contrast
  ring

theorem strict_unit (hp : 0 < p) (d : CappedView c p a b) :
    |lensForm c d.val.chamber (hardDirection p)| < 1 := by
  rw [hardDirection,map_smul,smul_eq_mul,abs_mul,abs_of_pos (drag_floor_pos hp)]
  refine (mul_lt_mul_of_pos_left (strict_drag c hp d.property) (drag_floor_pos hp)).trans_eq ?_
  have hc := contrast_range.1
  unfold dragFloor
  field_simp

theorem room_on_route (hp : 0 < p) (hε : 0 < ε) (hδ : ε < δ)
    {n : ℕ} (D : Fin n → CappedView c p a b) :
    ∃ t ∈ Ioo ε δ, ∀ i, t*|lensForm c (D i).val.chamber (hardDirection p)| ≤ ε := by
  have h : ∀ᶠ t in 𝓝[>] ε, ∀ i,
      t*|lensForm c (D i).val.chamber (hardDirection p)| ≤ ε := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous fun t => t*|lensForm c (D i).val.chamber (hardDirection p)| :=
      continuous_id.mul continuous_const
    have he := mul_lt_of_lt_one_right hε (strict_unit hp (D i))
    exact ((ht.continuousAt.eventually (eventually_lt_nhds he)).filter_mono
      nhdsWithin_le_nhds).mono fun _ h' => h'.le
  exact ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)).and h).exists

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.strict_drag
#print axioms Kasumi.Impact.Atlas.Cylinder.strict_unit
#print axioms Kasumi.Impact.Atlas.Cylinder.room_on_route
