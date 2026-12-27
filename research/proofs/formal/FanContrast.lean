import FanProducts

/-! The cancellation of two energy errors after the first Picard iterate does not extend to the phase state. Thermal contrast is strictly too small for every nonzero duration. -/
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

def gapDecay (a : Range) (t : ℝ) := thin t*decay a t

theorem gap_pos (a : Range) (t : ℝ) : 0 < gapDecay a t :=
  mul_pos (thin_pos t) (exp_pos _)

theorem update_decay (a : Range) (t δ : ℝ) :
    decay a (t+δ)=decay a t*exp (-(δ*(2*span (t+δ)-δ))/BuriedFV.density a) := by
  rw [decay,decay,←exp_add]
  congr 1
  unfold span
  ring

theorem contrast_strict (h : Stencil a t δ) (hp : 0 < δ) :
    gapDecay a t*attenuation (gapScale a t δ) (some 1) < gapDecay a (t+δ) := by
  let x := δ*(2*span (t+δ)-δ)/BuriedFV.density a
  let R := span t*thin (t+δ)
  have hr := BuriedFV.density_pos a
  have hd : 0 < x := div_pos (mul_pos hp (by unfold span;linarith only [h.time,hp])) hr
  have hu : R ≤ 1 := by
    unfold R
    rw [←first_factor h.time h.step,attenuation,iterate,iterate,mul_one]
    exact sub_le_self _ (scale_bounds h).1
  have hv : 0 < R := mul_pos (span_pos h.time) (thin_pos _)
  have hx : x < δ*(2*span (t+δ)/BuriedFV.density a) := by
    rw [←mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hr).mpr (by nlinarith only [sq_pos_of_pos hp])
  have he : attenuation (gapScale a t δ) (some 1) < R*exp (-x) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) hv.le
    have hg : attenuation (gapScale a t δ) (some 1)=R-δ*(2*span (t+δ)/BuriedFV.density a) := by
      unfold R
      rw [←first_factor h.time h.step,attenuation,iterate,iterate,attenuation,iterate,iterate,
        meanScale,gapScale,damping]
      ring
    rw [hg]
    linarith only [hh,hx,mul_le_of_le_one_left hd.le hu]
  rw [gapDecay,gapDecay,update_decay,neg_div]
  apply (mul_lt_mul_of_pos_left he (gap_pos a t)).trans_eq
  unfold gapDecay R x
  linear_combination decay a t*thin (t+δ)*
    exp (-(δ*(2*span (t+δ)-δ)/BuriedFV.density a))*span_reciprocal h.time

theorem contrast_nonincrease (hs : Schedule a t H) :
    0 < product (picardRule 1) (gapScale a) t H ∧
    gapDecay a t*product (picardRule 1) (gapScale a) t H ≤ gapDecay a (t+H.sum) ∧
    (0 < H.sum → gapDecay a t*product (picardRule 1) (gapScale a) t H < gapDecay a (t+H.sum)) := by
  induction H generalizing t with
  | nil => simp [product]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    rcases h₁.step.eq_or_lt with he|hp
    · subst δ
      simpa [product,picardRule,gapScale,attenuation,iterate] using ih h₂
    obtain ⟨hx,hxy,hy⟩ := scale_bounds h₁
    obtain ⟨hv,hu,_⟩ := ih h₂
    rw [product,List.sum_cons,←add_assoc,←mul_assoc]
    have hh := (mul_lt_mul_of_pos_right (contrast_strict h₁ hp) hv).trans_le hu
    exact ⟨mul_pos (attenuation_positive _ (hx.trans hxy) hy) hv,hh.le,fun _ => hh⟩

theorem distinct_contrast (hs : Schedule a 0 H) (hh : 0 < H.sum) :
    finalT a α (picardRule 1) H 0 < exactT a α H.sum 0 := by
  have hc := (contrast_nonincrease hs).2.2 hh
  rw [show gapDecay a 0=1 by simp [gapDecay,density_thin le_rfl,decay],one_mul,zero_add,
    gapDecay] at hc
  rw [finalT,exactT,first_product hs]
  norm_num [profile,mode,s,span]
  linarith only [mul_lt_mul_of_pos_left hc (gap_floor a)]

theorem distinct_cell (hs : Schedule a 0 H) (hh : 0 < H.sum) :
    finalCell a D B z α (picardRule 1) H ≠ exactCell a D B z α H.sum := by
  intro he
  have hh' := congrArg (EulerRay.temp (g (fun _ => 0) (fun _ => le_rfl))) he
  rw [finalCell,exactCell,row_temp _ _ _ _ _ _ _ _ (final_positive α _ hs),
    row_temp _ _ _ _ _ _ _ _ (exact_positive α a (end_time hs).1)] at hh'
  exact (distinct_contrast α hs hh).ne (congrFun hh' 0)

end Kasumi.Fan
#print axioms Kasumi.Fan.gap_pos
#print axioms Kasumi.Fan.update_decay
#print axioms Kasumi.Fan.contrast_strict
#print axioms Kasumi.Fan.contrast_nonincrease
#print axioms Kasumi.Fan.distinct_contrast
#print axioms Kasumi.Fan.distinct_cell
