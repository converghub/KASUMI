import ImpactCylinderRimExperiment

/-! Concrete budget choice. The strict width threshold is bracketed by
rationals. The smallest integer increment permitting exact finite
attainment is three, i.e. the half-width lies between one and four. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


theorem contrast_bracket :
    contrast ∈ Ioo (4446641/10000000:ℝ) (4446643/10000000) := by
  have hL : cutLow ∈ Ioo (7937005/10000000:ℝ) (7937006/10000000) := by
    constructor
    · by_contra! h
      have hh := pow_le_pow_left₀ cut_intervals.1.1.le h 3
      rw [cut_low_cube] at hh
      norm_num at hh
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7937006/10000000) h 3
    rw [cut_low_cube] at hh
    norm_num at hh
  have hH : cutHigh ∈ Ioo (16509636/10000000:ℝ) (16509637/10000000) := by
    constructor
    · by_contra! h
      have hh := pow_le_pow_left₀ (zero_le_one.trans cut_intervals.2.1.le) h 3
      rw [cut_high_cube] at hh
      norm_num at hh
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16509637/10000000) h 3
    rw [cut_high_cube] at hh
    norm_num at hh
  unfold contrast
  constructor <;> linarith [hL.1,hL.2,hH.1,hH.2]

theorem threshold_bracket :
    2/contrast-2 ∈ Ioo (249777/100000:ℝ) (249778/100000) := by
  obtain ⟨h₁,h₂⟩ := contrast_bracket
  rw [mem_Ioo,lt_sub_iff_add_lt,lt_div_iff₀ contrast_range.1,
    sub_lt_iff_lt_add,div_lt_iff₀ contrast_range.1]
  constructor <;> linarith

theorem integer_budget (m : ℕ) : 2/contrast-2 < m ↔ 3 ≤ m := by
  obtain ⟨h₁,h₂⟩ := threshold_bracket
  constructor
  · intro h
    by_contra! hh
    have hn : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    linarith
  intro h
  have hn : (3:ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem factor_three : globalFloor 3 = 5/3 := by
  have hk : 2/contrast-2 < 3 := by linarith [threshold_bracket.2]
  rw [(global_floor_iff (by norm_num : (0:ℝ) < 3)).mpr hk.le]
  norm_num

variable {r c} {T a b : ℝ}

theorem integer_experiment (hr : InteriorRun r c T) (hb : Band c a b)
    (m : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N, 0 < N →
      IsLeast {R | attainable r f c v m T a b ε N R} (globalFloor m * ε) ∧
      ∀ n, finiteAttainment r f c v m T a b ε N n ↔ 3 ≤ m ∧ 5 ≤ n := by
  obtain ⟨δ,hδ,h⟩ := (band_experiment f v (Nat.cast_pos.mpr hm) hr hb).noisy
  refine ⟨δ,hδ,fun ε hε N hn => ?_⟩
  obtain ⟨ha,_,ht⟩ := h ε hε N hn
  exact ⟨ha,fun n => (ht n).trans (and_congr_left' (integer_budget m))⟩


def Fourfold (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N, 0 < N →
    IsLeast {R | attainable r f c v 3 T a b ε N R} (5/3*ε) ∧
    IsLeast {R | attainableWithInput r f c v 3 T a b ε N R} (5/3*ε) ∧
    (∀ n, finiteAttainment r f c v 3 T a b ε N n ↔ 5 ≤ n) ∧
    (∀ n, ¬ finiteAttainment r f c v 2 T a b ε N n)

theorem fourfold_budget (hr : InteriorRun r c T) (hb : Band c a b) :
    Fourfold r f c v T a b := by
  obtain ⟨δ,hδ,h⟩ := (band_experiment f v (by norm_num : (0:ℝ) < 3) hr hb).noisy
  obtain ⟨κ,hκ,k⟩ := (band_experiment f v (by norm_num : (0:ℝ) < 2) hr hb).noisy
  refine ⟨min δ κ,lt_min hδ hκ,?_⟩
  intro ε hε N hn
  obtain ⟨ha,hs,ht⟩ := h ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩ N hn
  obtain ⟨_,_,hl⟩ := k ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩ N hn
  rw [factor_three] at ha
  rw [show (1:ℝ)+2/3 = 5/3 by norm_num] at hs
  refine ⟨ha,hs,fun n => (ht n).trans (and_iff_right ?_),fun n hₙ => ?_⟩
  · linarith [threshold_bracket.2]
  linarith [threshold_bracket.1,((hl n).mp hₙ).1]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.contrast_bracket
#print axioms Kasumi.Impact.Atlas.Cylinder.threshold_bracket
#print axioms Kasumi.Impact.Atlas.Cylinder.integer_budget
#print axioms Kasumi.Impact.Atlas.Cylinder.factor_three
#print axioms Kasumi.Impact.Atlas.Cylinder.integer_experiment
#print axioms Kasumi.Impact.Atlas.Cylinder.fourfold_budget
