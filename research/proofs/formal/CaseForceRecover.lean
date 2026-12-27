import CaseForceCubeForce

/-! Recover the correctly rounded ideal linear RT contribution.
A single enclosure suffices for the ideal value. Its rounding cell
differs from that of the exact sum using the even lift. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64 Kasumi.WallLedger

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def written (u : Vec Edge) :=
  dot Edge (vec cube.l) ((scale:ℝ) • u) / (denom:ℝ)

def projected := dot Edge (vec cube.l) (exact cube admissible) / (denom:ℝ)

theorem recover (u : Vec Edge) : written u - drag u = projected := by
  rw [written,drag,component,map_sub,sub_div,sub_sub_cancel,projected]

def stage : ℤ := total fun i => cube.l i * pick rows 0 i

theorem stage_eq : written (field 0) = (stage:ℝ) / (denom:ℝ) := by
  rw [written,restore_field,polar_Z,stage,total_eq,gram]

theorem stage_ok :
    6142591191688068448151235269 * denom < ticks * stage ∧
    ticks * stage < 6142591191688068448151235270 * denom := by decide +kernel

theorem stage_location :
    6142591191688068448151235269 < (ticks:ℝ) * written (field 0) ∧
    (ticks:ℝ) * written (field 0) < 6142591191688068448151235270 := by
  rw [stage_eq,←mul_div_assoc,lt_div_iff₀ denom_pos,div_lt_iff₀ denom_pos]
  exact_mod_cast stage_ok

theorem solution_location :
    6142591191688068684819749900 < (ticks:ℝ) * projected ∧
    (ticks:ℝ) * projected < 6142591191688068684819750000 := by
  obtain ⟨a,b⟩ := stage_location
  obtain ⟨c,d,_⟩ := policy_bands
  rw [← recover (field 0)]
  constructor <;> linarith only [a,b,c,d]

theorem word_interior {n : ℤ} (hn : 2^52+2 < n) (hm : n < 2^53)
    {x : ℝ} (lo : n-1/2 < x * 2^57) (hi : x * 2^57 < n+1/2) :
    StrictRN x ((n:ℝ) / 2^57) := by
  have al : (n:ℝ) / 2^57 * 2^57 = n := div_mul_cancel₀ _ (by norm_num)
  have hn' : (2:ℝ)^52+2 < n := by exact_mod_cast hn
  have hc : |x - (n:ℝ)/2^57| * 2^57 < 1/2 := by
    have he : ∀ z : ℝ, |z| * 2^57 = |z * 2^57| := by
      intro z
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^57)]
    rw [he,sub_mul,al]
    exact abs_lt.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  apply nearest_grid (n:=57) _ ⟨n,al⟩
  · have hx : x * 2^57 ≤ |x| * 2^57 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by norm_num)
    linarith only [hn',hc,lo,hx]
  · linarith only [hc]
  · refine ⟨n,-57,?_,by decide,by decide,?_⟩
    · rw [abs_of_pos (by omega : 0 < n)]
      exact hm
    · rw [zpow_neg, div_eq_mul_inv]
      norm_num

/-- The recovered ideal contribution rounds one ulp above the even-lift sum.
The away-lift sum happens to round to the same value as the ideal. -/
theorem one_ulp :
    StrictRN (written (field 0)) (8852406848632216 / 2^57) ∧
    StrictRN projected (8852406848632217 / 2^57) ∧
    StrictRN (written (field awayCode)) (8852406848632217 / 2^57) := by
  obtain ⟨a,b⟩ := stage_location
  obtain ⟨c,d⟩ := solution_location
  obtain ⟨_,_,e,f⟩ := policy_bands
  have h := recover (field awayCode)
  have u := congrArg (fun t : ℝ => (ticks:ℝ)*t) h
  dsimp only at u
  norm_num [ticks] at a b c d e f u
  refine ⟨?_,?_,?_⟩
  · apply word_interior (n:=8852406848632216) (by decide) (by decide)
      <;> norm_num <;> linarith only [a,b]
  · apply word_interior (n:=8852406848632217) (by decide) (by decide)
      <;> norm_num <;> linarith only [c,d]
  · apply word_interior (n:=8852406848632217) (by decide) (by decide)
      <;> norm_num <;> linarith only [c,d,e,f,u]

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.recover
#print axioms Kasumi.CaseForce.Cube.stage_eq
#print axioms Kasumi.CaseForce.Cube.stage_ok
#print axioms Kasumi.CaseForce.Cube.stage_location
#print axioms Kasumi.CaseForce.Cube.solution_location
#print axioms Kasumi.CaseForce.Cube.word_interior
#print axioms Kasumi.CaseForce.Cube.one_ulp
