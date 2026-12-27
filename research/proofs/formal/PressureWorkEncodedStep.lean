import PressureWorkEncoded

/-! Position and residual agree with the standard real CG recurrence after decoding. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {M L a b : ℝ} (hM : 0 < M) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
  (p : Vec V)

variable (e : Encoded V) (hd : 0 < e.den) (hr : 0 < productRD e)
  (hc : 0 < curvature g e M)

open ExactCG

omit [Fintype E] in
include hr in
theorem active_r : e.r ≠ 0 := by
  intro hz
  simp [productRD,hz] at hr

omit [Fintype E] in
include hr in
theorem active_norm : 0 < normR e := dot_pos e.r (active_r e hr)

omit [Fintype E] in
include hL hd in
theorem decode_zero : (decode p e M L).r=0 ↔ e.r=0 := by
  have hp : (1:ℝ)/(L*e.den) ≠ 0 := (one_div_pos.mpr (mul_pos hL hd)).ne'
  simp only [decode,smul_eq_zero,hp,false_or]

theorem energy_smul (r : ℝ) (v : Vec V) : energy g (r • v)=r^2*energy g v := by
  rw [energy,map_smul,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,energy]
  ring

include hM in
theorem decoded_curvature (hp : 0 < energy g (decode p e M L).p) :
    0 < curvature g e M := by
  refine mul_pos hM ?_
  change 0 < energy g (factorD e L • e.d) at hp
  rw [energy_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

include hM hL hd hr hc
theorem scaled_alpha :
    alpha (dot V) (A g) (decode p e M L)*factorD e L =
      M*productRD e/(L*e.den*curvature g e M) := by
  have he : energy g e.d=curvature g e M/M := by rw [curvature,mul_div_cancel_left₀ _ hM.ne']
  have hn := active_norm e hr
  rw [alpha]
  change dot V ((1/(L*e.den)) • e.r) ((1/(L*e.den)) • e.r) /
    energy g (factorD e L • e.d) * factorD e L=_
  rw [energy_smul,he,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ←normR,factorD]
  field_simp
  ring

include ha
theorem advance_x :
    (decode p (shifted g e M a b) M L).x=(decode p e M L).x+
      alpha (dot V) (A g) (decode p e M L) • (decode p e M L).p := by
  change p+(M/(L*nextDen g e M a)) • nextX g e M a =
    (p+(M/(L*e.den)) • e.x)+
      alpha (dot V) (A g) (decode p e M L) • (factorD e L • e.d)
  rw [smul_smul,scaled_alpha g hM hL p e hd hr hc,nextX,nextDen]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem advance_r :
    (decode p (shifted g e M a b) M L).r=
      ExactCG.residual (dot V) (A g) (decode p e M L) := by
  change (1/(L*nextDen g e M a)) • nextR g e M a =
    ((1/(L*e.den)) • e.r)-alpha (dot V) (A g) (decode p e M L) • A g (factorD e L • e.d)
  rw [map_smul,smul_smul,scaled_alpha g hM hL p e hd hr hc,nextR,nextDen]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.active_r
#print axioms Kasumi.PressureWork.active_norm
#print axioms Kasumi.PressureWork.decode_zero
#print axioms Kasumi.PressureWork.energy_smul
#print axioms Kasumi.PressureWork.decoded_curvature
#print axioms Kasumi.PressureWork.scaled_alpha
#print axioms Kasumi.PressureWork.advance_x
#print axioms Kasumi.PressureWork.advance_r
