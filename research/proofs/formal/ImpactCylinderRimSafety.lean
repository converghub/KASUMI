import ImpactCylinderRimEndpoints

/-! Three data-only checks keep the entire gain diamond in the
admissible set. Every packet coordinate can then move individually
by the full error budget. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Rim (Arc)

structure InteriorData (d : Arc) (T h L ε : ℝ) (s : Quartet) : Prop where
  lower : AdmissibleData d T h L (endpoint s ε)
  upper : AdmissibleData d T h L (endpoint s (-ε))
  headroom : demix s 2 + ε < 4*T*L*h

variable {d : Arc} {T h L ε : ℝ} {s x y : Quartet}

theorem radius_order (hh : 0 < h) (hb : 0 < x 3) (ha : x 3 < x 2)
    (hq : 0 < y 3) (hp : y 3 < y 2) (hs : y 3 ≤ x 3)
    (ht : x 2 - y 2 ≤ x 3 - y 3) :
    recoveredRadius h x ≤ recoveredRadius h y := by
  have he := hb.trans ha
  have he' := hq.trans hp
  rw [recoveredRadius,recoveredRadius,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (radius_monotone hb ha.le hq hs ht) hh.le]

theorem diamond_inside (hh : 0 < h) (hs : InteriorData d T h L ε s)
    (hx : |demix s 2 - x 2| + |demix s 3 - x 3| ≤ ε) :
    AdmissibleData d T h L x := by
  have hm : demix s 3 + ε < demix s 2 := hs.lower.main
  have hn : 0 < demix s 3 + -ε := hs.upper.side
  have h₁ := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hx)
  have h₂ := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hx)
  have h₃ := abs_le.mp (((scalar_diamond _ _ _).mpr hx).2)
  have hq : 0 < x 3 := by linarith
  have hp : x 3 < x 2 := by linarith
  refine ⟨hq,hp,hs.lower.lower.trans_le (radius_order hh hs.lower.side hs.lower.main hq hp ?_ ?_),
    lt_of_le_of_lt (radius_order hh hq hp hs.upper.side hs.upper.main ?_ ?_) hs.upper.upper,
    lt_of_le_of_lt (by linarith : x 2 ≤ demix s 2 + ε) hs.headroom⟩
  all_goals simp [endpoint]; linarith

def adjust (x : Quartet) (j : Four) (t : ℝ) : Quartet := x + Pi.single j t

theorem adjust_inside (hh : 0 < h) (hs : InteriorData d T h L ε s)
    (j : Four) {t : ℝ} (ht : |t| ≤ ε) :
    AdmissibleData d T h L (adjust (demix s) j t) := by
  apply diamond_inside hh hs
  have he := (abs_nonneg _).trans ht
  fin_cases j <;> simp [adjust,Pi.single_apply] <;> assumption

theorem adjust_signal (s : Quartet) (j : Four) (t : ℝ) (i : Four) :
    |s i - encode (adjust (demix s) j t) i| = |t| := by
  have he : encode (adjust (demix s) j t) i = s i + hadamard i j * t := by
    unfold adjust
    have ht : encode (demix s + Pi.single j t) i =
        encode (demix s) i + hadamard i j*t := by
      simp [encode,Pi.single_apply,mul_add,Finset.sum_add_distrib]
    rw [ht,encode_demix]
  rw [he]
  simp
  fin_cases j <;> fin_cases i <;> simp [hadamard]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.radius_order
#print axioms Kasumi.Impact.Atlas.Cylinder.diamond_inside
#print axioms Kasumi.Impact.Atlas.Cylinder.adjust_inside
#print axioms Kasumi.Impact.Atlas.Cylinder.adjust_signal
