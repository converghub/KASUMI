import BuriedMixed
import BuriedPoisson

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (a : Range) (N : ℕ) (φ : ℝ)
def midpoint (a : Range) := (a.hi+a.lo)/2
def span (a : Range) := (a.hi-a.lo)/2
def weight (a : Range) := (√(a.hi+3)+√(a.lo+3))^2/4
def root (a : Range) := (√(a.hi+3)-√(a.lo+3))/(√(a.hi+3)+√(a.lo+3))
def scale (a : Range) := weight a*(1-root a^2)

theorem weight_pos : 0 < weight a := by
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  unfold weight
  positivity

theorem root_range : 0 ≤ root a ∧ root a < 1 := by
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  have hp := sqrt_pos_of_pos hl
  have hx : 0 < √(a.hi+3)+√(a.lo+3) := by positivity
  exact ⟨div_nonneg (sub_nonneg.mpr (sqrt_le_sqrt (add_le_add_right a.valid 3))) hx.le,
    (div_lt_one hx).mpr (by linarith)⟩

theorem root_pos (ha : a.lo < a.hi) : 0 < root a := by
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hl.le (by linarith))) (by positivity)

theorem scale_pos : 0 < scale a := by
  have h := root_range a
  exact mul_pos (weight_pos a) (sub_pos.mpr (pow_lt_one₀ h.1 h.2 (by decide)))

theorem chart (u : ℝ) :
    midpoint a + (-span a)*u + 3 = weight a*denominator (root a) u := by
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  have hh : 0 < a.hi+3 := by linarith only [hl,a.valid]
  have hx : 0 < √(a.hi+3)+√(a.lo+3) := by positivity
  have hr (b c : ℝ) (hb : 0 < b) :
      b^2/4*denominator (c/b) u = (b^2-2*c*b*u+c^2)/4 := by
    unfold denominator
    field_simp
    ring
  rw [weight,root,hr _ _ hx]
  unfold midpoint span
  linear_combination -(1+u)/2*sq_sqrt hl.le -(1-u)/2*sq_sqrt hh.le

theorem on_grid (u : ℝ) (hl : -1 ≤ u) (hr : u ≤ 1) :
    Admits a (midpoint a+(-span a)*u) := by
  have hv : 0 ≤ span a := div_nonneg (sub_nonneg.mpr a.valid) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hr hv
  have ht := mul_le_mul_of_nonneg_left hl hv
  unfold span at *
  unfold midpoint
  exact ⟨by linarith,by linarith⟩

def ringTrain : Train a where
  points := grid N φ (midpoint a) (-span a)
  valid := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact on_grid a _ (neg_one_le_cos _) (cos_le_one _)

theorem ring_count : (ringTrain a N φ).points.length = N := List.length_ofFn

end Kasumi.Buried
#print axioms Kasumi.Buried.weight_pos
#print axioms Kasumi.Buried.root_range
#print axioms Kasumi.Buried.root_pos
#print axioms Kasumi.Buried.scale_pos
#print axioms Kasumi.Buried.chart
#print axioms Kasumi.Buried.on_grid
#print axioms Kasumi.Buried.ring_count
