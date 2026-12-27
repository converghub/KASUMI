import FanLocal

/-! The upper temperature bound and slip reserve depend only on the chosen pressure range. The seed correction normalizes the initial integrated kinetic energy. -/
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

def span (t : ℝ) := 1+t
def start (a : Range) := 1-2*window a
def Ψ (x : ℝ) := x * log x - x
def preT (p : ℝ) := 1 / upstream p
def postT (p : ℝ) := p / compressed p
def jump (p : ℝ) := postT p - preT p
def ceiling (a : Range) := 1 + a.hi*(a.hi+3)/(2*(a.lo-1)^2)
def reserve (a : Range) := 10 + 16*ceiling a
def seed (a : Range) (p : ℝ) :=
  reserve a+4*jump p*(p-1)*(Ψ (start a)-Ψ 1)/load a

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

theorem span_pos (ht : 0 ≤ t) : 0 < span t := by unfold span; linarith

theorem span_reciprocal (ht : 0 ≤ t) : span t*thin t=1 := by
  rw [mul_comm]; exact reciprocal ht

theorem log_upper (ht : t ∈ Icc (0:ℝ) (window a)) : log (span t) ≤ 1 := by
  have := log_le_sub_one_of_pos (span_pos ht.1)
  unfold span at *
  linarith only [this,ht.2,window_lt a]

theorem start_lower (a : Range) : 1/2 < start a := by
  unfold start
  linarith only [window_lt a]

theorem log_lower {y : ℝ} (hy : 1/2 < y) : -1 ≤ log y := by
  have hp : 0 < y := by linarith
  have hh : y⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hy]
  linarith only [one_sub_inv_le_log_of_pos hp,hh]

theorem Ψ_floor {y : ℝ} (hy : 0 < y) : 0 ≤ Ψ y-Ψ 1 := by
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hy) hy.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hy.ne'] at hh
  simp only [Ψ,log_one]
  linarith only [hh]

theorem ceiling_pos (a : Range) : 1 < ceiling a := by
  have : 0 < a.hi := by linarith only [a.strong,a.valid]
  have hu := sub_pos.mpr a.strong
  rw [ceiling,lt_add_iff_pos_right]
  positivity

theorem guard_bound (a : Range) : 1/guard a ≤ ceiling a := by
  apply le_trans _ (ceiling_pos a).le
  rw [div_le_iff₀ (guard_pos a),Buried.guard]
  linarith only [a.strong,a.valid]

theorem θ_guard (a : Range) : 0 < 1/guard a := div_pos zero_lt_one (guard_pos a)

include h
theorem preT_pos : 0 < preT p := div_pos zero_lt_one (rho_pre (strong h))

theorem postT_pos : 0 < postT p := div_pos (Buried.positive h) (rho_post (strong h))

theorem jump_id : 2*jump p*(p-1)=p+1 := by
  have hp := sub_pos.mpr (strong h)
  have hh := Buried.positive h
  unfold jump postT preT compressed upstream
  field_simp
  ring

theorem jump_pos : 0 < jump p := by
  apply pos_of_mul_pos_left (b:=2*(p-1)) _ (by linarith only [strong h])
  linarith only [jump_id h,Buried.positive h]

theorem postT_bound : postT p ≤ ceiling a := by
  have hp := sub_pos.mpr (strong h)
  have hl := sub_pos.mpr a.strong
  have hh := Buried.positive h
  have hd : postT p = p*(p+3)/(2*(p-1)^2) := by
    unfold postT compressed
    field_simp
  rw [hd,ceiling]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  have hp' := hh.trans_le h.2
  refine le_trans (div_le_div_of_nonneg_right
    (show p*(p+3) ≤ a.hi*(a.hi+3) from mul_le_mul h.2
      (by linarith only [h.2]) (by positivity) hp'.le) (by positivity)) ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
      (by linarith only [h.1]) 2) (by norm_num))

theorem preT_bound : preT p ≤ ceiling a := by
  have he := jump_pos h
  unfold jump at he
  linarith only [he,postT_bound h]

theorem seed_lower : reserve a ≤ seed a p := by
  have hl : 0 < load a := div_pos (mul_pos (by norm_num) (guard_pos a)) (by norm_num)
  have hf := Ψ_floor (show 0 < start a by linarith only [start_lower a])
  rw [seed]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (jump_pos h).le)
      (sub_pos.mpr (strong h)).le) hf) hl.le)

end Kasumi.Fan
#print axioms Kasumi.Fan.span_pos
#print axioms Kasumi.Fan.span_reciprocal
#print axioms Kasumi.Fan.log_upper
#print axioms Kasumi.Fan.start_lower
#print axioms Kasumi.Fan.log_lower
#print axioms Kasumi.Fan.Ψ_floor
#print axioms Kasumi.Fan.ceiling_pos
#print axioms Kasumi.Fan.guard_bound
#print axioms Kasumi.Fan.θ_guard
#print axioms Kasumi.Fan.preT_pos
#print axioms Kasumi.Fan.postT_pos
#print axioms Kasumi.Fan.jump_id
#print axioms Kasumi.Fan.jump_pos
#print axioms Kasumi.Fan.postT_bound
#print axioms Kasumi.Fan.preT_bound
#print axioms Kasumi.Fan.seed_lower
