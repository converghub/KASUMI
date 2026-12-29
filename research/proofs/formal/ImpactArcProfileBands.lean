import ImpactArcProfileAtan

/-! Interval semantics. The widening and elementary-function laws below are
explicit assumptions about an arithmetic implementation. The exact-real
implementation demonstrates consistency of all these assumptions. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

structure Band where
  lo : ℝ
  hi : ℝ

def Holds (z : Band) (x : ℝ) : Prop := x ∈ Icc z.lo z.hi

def exactBand (x : ℝ) : Band := ⟨x,x⟩

theorem point_band (x : ℝ) : Holds (exactBand x) x := ⟨le_rfl,le_rfl⟩

structure Outward where
  box : ℝ → ℝ → Band
  sqrtOf : Band → Band
  logOf : Band → Band
  contains : ∀ {x l h}, l ≤ x → x ≤ h → Holds (box l h) x
  zeroSign : ∀ {l h}, 0 ≤ l → 0 ≤ (box l h).lo
  onePos : ∀ {l h}, 1 ≤ l → 0 < (box l h).lo
  sqrtLaw : ∀ {z x}, Holds z x → 0 ≤ z.lo → Holds (sqrtOf z) (Real.sqrt x)
  sqrtSign : ∀ z, 0 ≤ (sqrtOf z).lo
  logLaw : ∀ {z x}, Holds z x → 0 < z.lo → Holds (logOf z) (Real.log x)

def exactOutward : Outward where
  box := Band.mk
  sqrtOf z := ⟨Real.sqrt z.lo,Real.sqrt z.hi⟩
  logOf z := ⟨Real.log z.lo,Real.log z.hi⟩
  contains hl hr := ⟨hl,hr⟩
  zeroSign h := h
  onePos h := lt_of_lt_of_le zero_lt_one h
  sqrtLaw hz _ := ⟨Real.sqrt_le_sqrt hz.1,Real.sqrt_le_sqrt hz.2⟩
  sqrtSign _ := Real.sqrt_nonneg _
  logLaw hz h := ⟨Real.log_le_log h hz.1,Real.log_le_log (h.trans_le hz.1) hz.2⟩

def bandGrid (S : ℤ) (z : Band) : Band :=
  ⟨(⌊S*z.lo⌋:ℝ)/S,(⌈S*z.hi⌉:ℝ)/S⟩

def bandNeg (z : Band) : Band := ⟨-z.hi,-z.lo⟩

variable (o : Outward)

def bandPlus (z w : Band) : Band := o.box (z.lo+w.lo) (z.hi+w.hi)

def bandSub (z w : Band) : Band := o.box (z.lo-w.hi) (z.hi-w.lo)

variable {z w : Band} {x y : ℝ}

theorem grid_band {S : ℤ} (hS : 0 < S) (hz : Holds z x) :
    Holds (bandGrid S z) x := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  exact ⟨(div_le_iff₀' hs).mpr ((Int.floor_le _).trans
    (mul_le_mul_of_nonneg_left hz.1 hs.le)),
    (le_div_iff₀' hs).mpr ((mul_le_mul_of_nonneg_left hz.2 hs.le).trans (Int.le_ceil _))⟩

theorem neg_band (hz : Holds z x) : Holds (bandNeg z) (-x) :=
  ⟨neg_le_neg hz.2,neg_le_neg hz.1⟩

theorem plus_band (hz : Holds z x) (hw : Holds w y) :
    Holds (bandPlus o z w) (x+y) := o.contains (add_le_add hz.1 hw.1) (add_le_add hz.2 hw.2)

theorem sub_band (hz : Holds z x) (hw : Holds w y) :
    Holds (bandSub o z w) (x-y) := o.contains (sub_le_sub hz.1 hw.2) (sub_le_sub hz.2 hw.1)

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.grid_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.neg_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.plus_band
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.sub_band
