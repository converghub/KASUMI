import FanPath

/-! A single Picard iterate reproduces the exact mean at every step, whereas the unique implicit endpoint stays strictly above it after any positive elapsed time. A computable sum bounds the iteration defect for variable stopping policies. -/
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
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

def tailFactor (x : ℝ) : Option ℕ → ℝ
  | some n => x^(n+1)
  | none => 0
def tails (σ : Policy) : ℝ → List ℝ → ℝ
  | _,[] => 0
  | t,δ::ds => tailFactor (meanScale t δ) (σ t δ)+tails σ (t+δ) ds

theorem attenuation_unit (m : Option ℕ) (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    attenuation x m ≤ 1 := by
  cases m with
  | none => rw [attenuation,div_le_iff₀ (by positivity)];linarith only [hx]
  | some n => exact (iterate_bounds n hx hu).2

theorem iteration_residual (n : ℕ) (hx : 0 ≤ x) :
    attenuation x (some n)-attenuation x none =
      -(-x)^(n+1)*attenuation x none := by
  rw [attenuation,attenuation]
  have hp : 0 < 1+x := by positivity
  field_simp
  linarith only [iterate_error n x]

theorem factor_error (m : Option ℕ) (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    |attenuation x m-attenuation x none| ≤ tailFactor x m := by
  cases m with
  | none => simp [tailFactor]
  | some n =>
    rw [iteration_residual n hx,abs_mul,abs_neg,abs_pow,abs_neg,abs_of_nonneg hx,
      abs_of_pos (attenuation_positive _ hx hu),tailFactor]
    exact mul_le_of_le_one_right (by positivity) (attenuation_unit _ hx hu)

variable (σ : Policy)
theorem product_bounds (hs : Schedule a t H) :
    0 < product σ meanScale t H ∧ product σ meanScale t H ≤ 1 := by
  induction H generalizing t with
  | nil => simp [product]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    obtain ⟨hx,hxy,hy⟩ := scale_bounds h₁
    obtain ⟨hp,hu⟩ := ih h₂
    rw [product]
    exact ⟨mul_pos (attenuation_positive _ hx (hxy.trans hy)) hp,
      (mul_le_of_le_one_left hp.le (attenuation_unit _ hx (hxy.trans hy))).trans hu⟩

theorem product_error (hs : Schedule a t H) :
    |product σ meanScale t H-product implicitRule meanScale t H| ≤ tails σ t H := by
  induction H generalizing t with
  | nil => simp [product,tails]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    obtain ⟨hx,hxy,hy⟩ := scale_bounds h₁
    have he := factor_error (σ t δ) hx (hxy.trans hy)
    have hd := product_bounds σ h₂
    let X := product σ meanScale (t+δ) H
    let Y := product implicitRule meanScale (t+δ) H
    let u := attenuation (meanScale t δ) (σ t δ)
    let v := attenuation (meanScale t δ) none
    rw [product,product,tails]
    change |u*X-v*Y| ≤ _
    rw [show u*X-v*Y=(u-v)*X+v*(X-Y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (show 0<X from hd.1),
      abs_of_pos (show 0<v from attenuation_positive _ hx (hxy.trans hy))]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hd.2).trans he)
      ((mul_le_of_le_one_left (abs_nonneg _) (attenuation_unit _ hx (hxy.trans hy))).trans (ih h₂))

theorem first_factor (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    attenuation (meanScale t δ) (some 1)=span t*thin (t+δ) := by
  rw [attenuation,iterate,iterate,meanScale,span]
  linear_combination -reciprocal (add_nonneg ht hδ)

theorem first_product (hs : Schedule a t H) :
    product (picardRule 1) meanScale t H=span t*thin (t+H.sum) := by
  induction H generalizing t with
  | nil => rw [product,List.sum_nil,add_zero,span_reciprocal hs.time]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    rw [product,show picardRule 1 t δ=some 1 from rfl,first_factor h₁.time h₁.step,ih h₂,
      List.sum_cons,←add_assoc]
    linear_combination span t*thin (t+δ+H.sum)*span_reciprocal h₂.time

theorem lower_product (hs : Schedule a t H) :
    product (picardRule 1) meanScale t H ≤ product σ meanScale t H := by
  induction H generalizing t with
  | nil => simp [product]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    obtain ⟨hx,hxy,hy⟩ := scale_bounds h₁
    rw [product,product,show picardRule 1 t δ=some 1 from rfl,attenuation,iterate,iterate,mul_one]
    exact mul_le_mul (above_picard _ hx (hxy.trans hy)) (ih h₂)
      (product_bounds _ h₂).1.le (attenuation_positive _ hx (hxy.trans hy)).le

theorem strict_product (hs : Schedule a t H) (hh : 0 < H.sum) :
    product (picardRule 1) meanScale t H < product implicitRule meanScale t H := by
  induction H generalizing t with
  | nil => simp at hh
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    rcases h₁.step.eq_or_lt with he|hp
    · subst δ
      simpa [product,picardRule,implicitRule,meanScale,attenuation,iterate] using
        ih h₂ (by simpa using hh)
    rw [product,product,show picardRule 1 t δ=some 1 from rfl,attenuation,iterate,iterate,mul_one]
    have hc : 0 < meanScale t δ := mul_pos hp (thin_pos _)
    exact (mul_lt_mul_of_pos_right (implicit_strict hc) (product_bounds _ h₂).1).trans_le
      (mul_le_mul_of_nonneg_left (lower_product _ h₂) (by rw [attenuation];positivity))

end Kasumi.Fan
#print axioms Kasumi.Fan.attenuation_unit
#print axioms Kasumi.Fan.iteration_residual
#print axioms Kasumi.Fan.factor_error
#print axioms Kasumi.Fan.product_bounds
#print axioms Kasumi.Fan.product_error
#print axioms Kasumi.Fan.first_factor
#print axioms Kasumi.Fan.first_product
#print axioms Kasumi.Fan.lower_product
#print axioms Kasumi.Fan.strict_product
