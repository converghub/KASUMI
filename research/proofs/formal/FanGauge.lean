import FanPieces

/-! The strength can be inverted from the temperature behind an ordinary compressive front. The same continuous formula recovers the expansion factor in every other zone without external time information. -/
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

def inversion (θ : ℝ) := (4*θ-2)/(4*θ+3+√(32*θ+9))
def scale (P R : ℝ) := max (1/2) (P*max (inversion (P/R)) (min 1 (3-2*P)))

theorem inversion_lt {θ : ℝ} (h : 0 < θ) : inversion θ < 1 := by
  rw [inversion,div_lt_one (by positivity)]
  linarith only [sqrt_nonneg (32*θ+9)]

theorem scale_pos (P R : ℝ) : 0 < scale P R := lt_max_of_lt_left (by norm_num)

theorem scale_continuous {P R : ℝ} (hp : 0 < P) (hr : 0 < R) :
    ContinuousAt (fun x : ℝ × ℝ => scale x.1 x.2) (P,R) := by
  have hh : 0 < P/R := div_pos hp hr
  have hq : 4*(P/R)+3+√(32*(P/R)+9) ≠ 0 := by positivity
  unfold scale inversion
  fun_prop (disch := simp only [Ne]; first | exact hq | exact hr.ne' | positivity)

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

include h
theorem postT_root : √(32*postT p+9)=(5*p+3)/(p-1) := by
  have hp := sub_pos.mpr (strong h)
  have hv := Buried.positive h
  rw [show 32*postT p+9=((5*p+3)/(p-1))^2 by
    unfold postT compressed
    field_simp
    ring]
  exact sqrt_sq (by positivity)

theorem postT_inverse : inversion (postT p) = 1/p := by
  have hp := sub_pos.mpr (strong h)
  have hv := Buried.positive h
  rw [inversion,postT_root h]
  unfold postT compressed
  field_simp
  ring

omit h in
theorem thin_upper (ht : 0 ≤ t) : thin t ≤ 1 := by
  rw [density_thin ht,inv_le_one₀ (by linarith)]
  linarith

include ht
omit h in
theorem thin_lower : 1/2 ≤ thin t := by
  have hh := thin_pos t
  have hu : 1+t ≤ 2 := by linarith only [ht.2,window_lt a]
  linarith only [mul_le_mul_of_nonneg_left hu hh.le,reciprocal ht.1]

theorem small_time : 64*t ≤ p-1 := by
  have hw : 64*window a = (a.lo-1)-48*window a*(a.lo-1) := by
    have he := Buried.horizon a
    rw [Buried.fast a.strong] at he
    have ha := sub_pos.mpr a.strong
    field_simp at he
    linarith only [he]
  linarith only [hw,h.1,ht.2,mul_pos (window_pos a) (sub_pos.mpr a.strong)]

theorem pressure_gap : 1+((p-1)/2) ≤ p*thin t := by
  have ht' : 0 ≤ t := ht.1
  have hu : (1+t) ≤ 33/32 := by linarith only [ht.2,window_lt a]
  apply le_of_mul_le_mul_right _ (show 0 < 1+t by linarith)
  rw [mul_assoc p,reciprocal ht.1,mul_one]
  linarith only [small_time h ht,strong h,
    mul_le_mul_of_nonneg_right hu (sub_pos.mpr (strong h)).le]

theorem scale_inner : scale (p*thin t) (compressed p*thin t)=thin t := by
  have hp := Buried.positive h
  have hh := thin_pos t
  have he : 3-2*(p*thin t) ≤ 1/p := by
    rw [le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right (pressure_gap h ht) hp.le,sq_nonneg (p-1)]
  rw [scale,mul_div_mul_right _ _ hh.ne',show p/compressed p=postT p from rfl,postT_inverse h,
    max_eq_left ((min_le_right ..).trans he)]
  rw [show (p*thin t)*(1/p)=thin t by field_simp,max_eq_right (thin_lower ht)]

omit h in
theorem scale_outer {R : ℝ} (hr : 0 < R) : scale (1*thin t) R=thin t := by
  rw [one_mul,scale,min_eq_left (by linarith only [thin_upper ht.1]),
    max_eq_right (inversion_lt (div_pos (thin_pos t) hr)).le,mul_one,
      max_eq_right (thin_lower ht)]

end Kasumi.Fan
#print axioms Kasumi.Fan.inversion_lt
#print axioms Kasumi.Fan.scale_pos
#print axioms Kasumi.Fan.scale_continuous
#print axioms Kasumi.Fan.postT_root
#print axioms Kasumi.Fan.postT_inverse
#print axioms Kasumi.Fan.thin_upper
#print axioms Kasumi.Fan.thin_lower
#print axioms Kasumi.Fan.small_time
#print axioms Kasumi.Fan.pressure_gap
#print axioms Kasumi.Fan.scale_inner
#print axioms Kasumi.Fan.scale_outer
