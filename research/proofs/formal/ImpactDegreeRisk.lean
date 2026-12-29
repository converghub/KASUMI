import ImpactDegreeTest
import ImpactEnvelopeMinimax

/-! Sharp recovery for a scalar range, including the minimal polynomial of the unique optimal report. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

variable {K L : FieldQ} {a b c u v x y z : ℝ}

def FitsRisk (X : ℝ → Prop) (guess radius : ℝ) :=
  ∀ x, X x → |x-guess| ≤ radius

structure Sharp (X : ℝ → Prop) (a b : ℝ) : Prop where
  order : a ≤ b
  values : ∀ x, X x ↔ x ∈ spread a b

def Mid (a b : ℝ) := (a+b)/2
def Rad (a b : ℝ) := (b-a)/2

structure DegreeBound (a b : ℝ) (k n : ℕ) : Prop where
  left : AtMost k a
  right : AtMost k b
  center : AtMost n (Mid a b)
  radius : AtMost n (Rad a b)

variable {X : ℝ → Prop}

theorem risk (h : Sharp X a b) (x y : ℝ) :
    FitsRisk X x y ↔ |Mid a b - x| + Rad a b ≤ y := by
  simp only [FitsRisk,h.values]
  simpa only [Mid,Rad,one_mul,abs_one,sub_eq_add_neg] using
    (affine_spread h.order 1 (-x) y)

theorem unique_optimal (h : Sharp X a b) {x y : ℝ} (hy : y ≤ Rad a b) :
    FitsRisk X x y ↔ x = Mid a b ∧ y = Rad a b := by
  rw [risk h]
  constructor
  · intro hv
    have he : |Mid a b - x| ≤ 0 := by linarith
    exact ⟨(sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm,
      le_antisymm hy (by linarith [abs_nonneg (Mid a b - x)])⟩
  rintro ⟨rfl,rfl⟩
  simp

theorem rescale (h : Sharp X a b) (hz : 0 < z) :
    Sharp (fun w => ∃ x, X x ∧ z*x = w) (z*a) (z*b) := by
  refine ⟨mul_le_mul_of_nonneg_left h.order hz.le,fun w => ?_⟩
  simp only [h.values, spread,mul_right_inj' hz.ne']
  split
  · simp [eq_comm]
  simp only [Set.mem_Ioo]
  constructor
  · rintro ⟨x,⟨h1,h2⟩,rfl⟩
    exact ⟨mul_lt_mul_of_pos_left h1 hz,mul_lt_mul_of_pos_left h2 hz⟩
  rintro ⟨h1,h2⟩
  exact ⟨w/z,⟨(lt_div_iff₀' hz).mpr h1,(div_lt_iff₀' hz).mpr h2⟩,mul_div_cancel₀ w hz.ne'⟩

theorem contrasts (hx : Binomial x) (hy : Binomial y) (hz : z^2 ∈ base) :
    DegreeBound x y 2 4 ∧ DegreeBound (z*x) (z*y) 4 8 := by
  have hp : (1/2:ℝ) ∈ base := base.div_mem base.one_mem (twice_mem base)
  have h1 := affine_binomial base.zero_mem hp hx
  have h2 := affine_binomial base.zero_mem (base.neg_mem hp) hx
  have h3 := affine_binomial base.zero_mem hp hy
  refine ⟨⟨bound_one hx,bound_one hy,?_,?_⟩,⟨root_factor hx hz,root_factor hy hz,?_,?_⟩⟩
  · convert bound_two h1 h3 using 1
    unfold Mid
    ring
  · convert bound_two h2 h3 using 1
    unfold Rad
    ring
  · convert bound_rate h1 h3 hz using 1
    unfold Mid
    ring
  convert bound_rate h2 h3 hz using 1
  unfold Rad
  ring

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.risk
#print axioms Kasumi.Impact.Envelope.Degree.unique_optimal
#print axioms Kasumi.Impact.Envelope.Degree.rescale
#print axioms Kasumi.Impact.Envelope.Degree.contrasts
