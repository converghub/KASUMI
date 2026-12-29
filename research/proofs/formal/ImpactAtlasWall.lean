import ImpactAtlasDivergence

/-! A control volume is any finite intersection of strict graph sides. The first wall owns a coincident patch. The trace comes from the interior. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

structure Wall where
  g : Graph
  s : ℝ
  sign : Sign s

def site (w : Wall) := side w.g w.s

def cell : List Wall → Set X
  | [] => univ
  | w::ws => site w ∩ cell ws

def inclusion (w b : Wall) : Set Vec :=
  {y | if b.s = 1 then ¬ look w.g b.g w.s y ≤ 0 else look w.g b.g w.s y ≤ 0}

def visible (w : Wall) : List Wall → Set Vec
  | [] => univ
  | b::bs => inclusion w b ∩ visible w bs

theorem cell_open (ws : List Wall) : IsOpen (cell ws) := by
  induction ws with
  | nil => exact isOpen_univ
  | cons w ws ih => exact (side_open w.g w.s).inter ih

theorem inclusion_meas (w b : Wall) : MeasurableSet (inclusion w b) := by
  have h := measurableSet_le (look_meas w.g b.g w.s) (measurable_const (a := (0 : ℝ)))
  by_cases hb : b.s = 1
  · simpa only [inclusion,if_pos hb] using h.compl
  simpa only [inclusion,if_neg hb] using h

theorem visible_meas (w : Wall) (ws : List Wall) : MeasurableSet (visible w ws) := by
  induction ws with
  | nil => exact MeasurableSet.univ
  | cons b bs ih => exact (inclusion_meas w b).inter ih

theorem enters (w b : Wall) :
    ∀ᵐ y ∂volume, ∀ᶠ t in 𝓝[>] 0,
      (offset w.g y (w.s*t) ∈ site b ↔ y ∈ inclusion w b) := by
  filter_upwards [side_limit w.g b.g w.s w.sign] with y hy
  filter_upwards [hy] with t ht
  rcases b.sign with hb|hb
  · simpa only [site,side,mem_setOf,hb,one_mul,inclusion,if_true,not_le] using
      (not_congr ht.1)
  norm_num [site,side,hb,inclusion]
  exact ⟨fun h => ht.1.mp h.le,fun h => lt_of_le_of_ne (ht.1.mpr h) ht.2⟩

theorem enters_all (w : Wall) (ws : List Wall) :
    ∀ᵐ y ∂volume, ∀ᶠ t in 𝓝[>] 0,
      (offset w.g y (w.s*t) ∈ cell ws ↔ y ∈ visible w ws) := by
  induction ws with
  | nil => simp [cell,visible]
  | cons b bs ih =>
    filter_upwards [enters w b,ih] with y h j
    filter_upwards [h,j] with t a c
    exact and_congr a c

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.cell_open
#print axioms Kasumi.Impact.Atlas.Control.inclusion_meas
#print axioms Kasumi.Impact.Atlas.Control.visible_meas
#print axioms Kasumi.Impact.Atlas.Control.enters
#print axioms Kasumi.Impact.Atlas.Control.enters_all
