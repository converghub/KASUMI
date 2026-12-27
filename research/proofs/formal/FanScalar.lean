import FanUpdate

/-! Every Picard iterate, including the initial pulled guess, has positive phase temperatures throughout the window. The missing iteration index denotes the unique fully implicit step. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ} {m : Option ℕ}

def iterate (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1-x*iterate x n
def attenuation (x : ℝ) : Option ℕ → ℝ
  | none => 1/(1+x)
  | some n => iterate x n
def meanScale (t δ : ℝ) := δ*thin (t+δ)
def gapScale (a : Range) (t δ : ℝ) := δ*damping a (t+δ)
structure Stencil (a : Range) (t δ : ℝ) : Prop where
  time : 0 ≤ t
  step : 0 ≤ δ
  stop : t+δ ≤ window a

theorem iterate_error (n : ℕ) (x : ℝ) :
    (1+x)*iterate x n=1-(-x)^(n+1) := by
  induction n with
  | zero => rw [iterate];ring
  | succ n ih =>
    rw [iterate,pow_succ _ (n+1)]
    linear_combination -x*ih

theorem iterate_bounds (n : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    1-x ≤ iterate x n ∧ iterate x n ≤ 1 := by
  induction n with
  | zero => simp [iterate,hx]
  | succ n ih =>
    rw [iterate]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ih.2 hx],
      sub_le_self _ (mul_nonneg hx (by linarith only [hu,ih.1]))⟩

theorem iterate_decrease (n : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    0 ≤ iterate x n-iterate y n ∧ iterate x n-iterate y n ≤ y-x := by
  induction n with
  | zero => simp [iterate,hxy]
  | succ n ih =>
    have hh := iterate_bounds n (hx.trans hxy) hy
    have hu := sub_nonneg.mpr hxy
    rw [iterate,iterate]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ih.2 hx,
      mul_le_mul_of_nonneg_left hh.1 hu,mul_nonneg hu (by linarith only [hxy,hy] : 0 ≤ 1-y-x)],
      by linarith only [mul_nonneg hx ih.1,mul_le_mul_of_nonneg_left hh.2 hu]⟩

theorem attenuation_positive (m : Option ℕ) (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    0 < attenuation x m := by
  cases m with
  | none => rw [attenuation];positivity
  | some n => rw [attenuation];linarith only [(iterate_bounds n hx hu).1,hu]

theorem attenuation_decreases (m : Option ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    attenuation y m ≤ attenuation x m := by
  cases m with
  | none =>
    rw [attenuation,attenuation]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hxy])
  | some n => exact sub_nonneg.mp (iterate_decrease n hx hxy hy).1

theorem above_picard (m : Option ℕ) (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    1-x ≤ attenuation x m := by
  cases m with
  | none => rw [attenuation,le_div_iff₀ (by positivity)];nlinarith only [sq_nonneg x]
  | some n => exact (iterate_bounds n hx hu).1

theorem implicit_strict (hx : 0 < x) : 1-x < attenuation x none := by
  rw [attenuation,lt_div_iff₀ (by positivity)]
  nlinarith only [sq_pos_of_pos hx]

theorem scale_bounds (h : Stencil a t δ) :
    0 ≤ meanScale t δ ∧ meanScale t δ ≤ gapScale a t δ ∧ gapScale a t δ ≤ 1/4 := by
  have ht := add_nonneg h.time h.step
  have hd := h.step
  have hb := thin_pos (t+δ)
  have hf := span_pos ht
  have hr := BuriedFV.density_pos a
  have h₁ : thin (t+δ) ≤ 1 := by
    rw [density_thin ht,inv_le_one₀ (by linarith)]
    linarith only [ht]
  have h₂ : 2*span (t+δ)/BuriedFV.density a ≤ 1 :=
    (div_le_iff₀ hr).mpr (by unfold span;linarith only [h.stop,window_lt a,BuriedFV.density_gt a])
  unfold meanScale gapScale damping
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hd,
    by linarith only [mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_left h₂ hd,
      h.stop,h.time,window_lt a]⟩

theorem updated_profile (h : Stencil a t δ) (m : Option ℕ) (hp : admissibleProfile c d) :
    admissibleProfile (c*attenuation (meanScale t δ) m) (d*attenuation (gapScale a t δ) m) := by
  obtain ⟨hx,hxy,hy⟩ := scale_bounds h
  have h₁ := attenuation_positive m hx (hxy.trans hy)
  have h₂ := attenuation_positive m (hx.trans hxy) hy
  have h₃ := attenuation_decreases m hx hxy hy
  exact ⟨mul_nonneg hp.1 h₂.le,by
    linarith only [mul_lt_mul_of_pos_right hp.2 h₁,mul_le_mul_of_nonneg_left h₃ hp.1]⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.iterate_error
#print axioms Kasumi.Fan.iterate_bounds
#print axioms Kasumi.Fan.iterate_decrease
#print axioms Kasumi.Fan.attenuation_positive
#print axioms Kasumi.Fan.attenuation_decreases
#print axioms Kasumi.Fan.above_picard
#print axioms Kasumi.Fan.implicit_strict
#print axioms Kasumi.Fan.scale_bounds
#print axioms Kasumi.Fan.updated_profile
