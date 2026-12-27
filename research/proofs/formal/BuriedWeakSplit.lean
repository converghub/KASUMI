import BuriedWeakDecode

/-! Exact division of a scalar discrepancy between the reversible and irreversible terms. Their absolute differences sum to the absolute output discrepancy. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

def workFraction (p q : ℝ) := 16/((p+3)*(q+3))
def heatGain (a : Range) := 1-workFraction a.hi a.hi
def workGain (a : Range) := workFraction a.lo a.lo

variable {q : ℝ} (h : Admits a p) (u : Admits a q)

theorem fraction_between {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < workFraction p q ∧ workFraction p q < 1 := by
  have h₁ : 4 < p+3 := by linarith
  have h₂ : 4 < q+3 := by linarith
  have h₃ : 16 < (p+3)*(q+3) := by nlinarith
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith : 0 < (p+3)*(q+3))).mpr h₃⟩

theorem heat_gain (a : Range) : 0 < heatGain a ∧ heatGain a < 1 := by
  have ha := a.strong.trans_le a.valid
  have h₁ := fraction_between ha ha
  exact ⟨sub_pos.mpr h₁.2,sub_lt_self _ h₁.1⟩

theorem work_gain (a : Range) : 0 < workGain a ∧ workGain a < 1 :=
  fraction_between a.strong a.strong

include h u
theorem fraction_bounds :
    1-workFraction p q ≤ heatGain a ∧ workFraction p q ≤ workGain a := by
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  have hp := positive h
  have hq := positive u
  have hu : 0 < a.hi := hp.trans_le h.2
  obtain ⟨hp₁,hp₂⟩ := h
  obtain ⟨hq₁,hq₂⟩ := u
  unfold heatGain workGain workFraction
  constructor <;> gcongr

variable (L : I → ℝ) (i : I)
theorem heat_secant :
    irreversible i q - irreversible i p =
    (1-workFraction p q)*(output L i q - output L i p) := by
  have hp := positive h
  have hq := positive u
  unfold irreversible workFraction output rate
  field_simp
  ring

theorem work_secant :
    reversible L i q - reversible L i p =
    workFraction p q*(output L i q - output L i p) := by
  have he := heat_secant h u L i
  unfold reversible
  unfold output at *
  linear_combination -he

theorem heat_distance :
    |irreversible i q - irreversible i p| =
      (1-workFraction p q)*|output L i q - output L i p| := by
  rw [heat_secant h u L,abs_mul,
    abs_of_pos (sub_pos.mpr (fraction_between (strong h) (strong u)).2)]

theorem work_distance :
    |reversible L i q - reversible L i p| =
      workFraction p q*|output L i q - output L i p| := by
  rw [work_secant h u,abs_mul,abs_of_pos (fraction_between (strong h) (strong u)).1]

theorem exact_distance :
    |irreversible i q - irreversible i p| + |reversible L i q - reversible L i p| =
      |output L i q - output L i p| := by
  rw [heat_distance h u L,work_distance h u]
  ring

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.fraction_between
#print axioms Kasumi.BuriedWeak.heat_gain
#print axioms Kasumi.BuriedWeak.work_gain
#print axioms Kasumi.BuriedWeak.fraction_bounds
#print axioms Kasumi.BuriedWeak.heat_secant
#print axioms Kasumi.BuriedWeak.work_secant
#print axioms Kasumi.BuriedWeak.heat_distance
#print axioms Kasumi.BuriedWeak.work_distance
#print axioms Kasumi.BuriedWeak.exact_distance
