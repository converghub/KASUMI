import BuriedData

/-! Strict separation of both shocks, contacts and exterior layers throughout a common positive observation window. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

include h
theorem extent : 0 < core a p 0 ∧ core a p 0 ≤ 1/16 := by
  simp only [core,lag,zero_div,add_zero]
  have hv := high (strong h)
  have hw := window_pos a
  exact ⟨by positivity,by linarith only [horizon a,hw,mul_le_mul_of_nonneg_right (fastest h) hw.le]⟩

theorem lower_density : 0 < guard a-upstream p := by
  linarith only [guard_pos a,compression (strong h),spare h]

theorem space : 3/16 ≤ width a p ∧ width a p ≤ 1/2 := by
  have hv := extent h
  have hk := spare h
  have hh := guard_pos a
  have hf := compression (strong h)
  have ht := rho_pre (strong h)
  rw [width,le_div_iff₀ (lower_density h),div_le_iff₀ (lower_density h)]
  exact ⟨by linarith only [ht,mul_le_mul_of_nonneg_left hv.2 hh.le,mul_pos (ht.trans hf) hv.1],
    by linarith only [hf,hk,mul_pos (sub_pos.mpr (by linarith only [hh,hk] :
      compressed p < guard a)) hv.1]⟩

theorem width_balance :
    compressed p * core a p 0 + upstream p * width a p +
      guard a*(1-(core a p 0+width a p)) = load a := by
  have hv := (div_eq_iff (lower_density h).ne').mp (show
    (guard a/4-(guard a-compressed p)*core a p 0)/(guard a-upstream p) = width a p from rfl)
  unfold load
  linarith only [hv]

omit h in
theorem expansion (a : Range) (p t : ℝ) : core a p t = core a p 0 + speed p*t := by
  unfold core lag
  ring

include ht in
theorem partition : 0 < core a p t ∧ core a p t < meet a p t ∧
    meet a p t < outer t ∧ outer t < 2 := by
  have hw := mul_le_mul (fastest h) ht.2 ht.1 (high a.strong).le
  have hp := mul_nonneg (high (strong h)).le ht.1
  rw [expansion]
  unfold meet outer
  have hv := space h
  have hx := extent h
  exact ⟨by linarith only [hx,hp],by linarith only [hw,ht.2,horizon a,hv],
    by linarith only [hx,hv],by linarith only [ht.1]⟩

theorem mass_jump :
    upstream p*(1+speed p) = p-1 ∧ compressed p*speed p = p-1 := by
  have hh := sub_pos.mpr (strong h)
  have hp := positive h
  unfold speed upstream compressed
  constructor <;> field_simp <;> ring

theorem inside (t : ℝ) :
    compressed p * core a p t = 2*(p-1)*lag a t ∧
    (p-1)*core a p t = (p+3)*lag a t := by
  unfold core
  constructor
  · linear_combination 2*lag a t*(mass_jump h).2
  have hh := sub_pos.mpr (strong h)
  unfold speed
  field_simp
  ring

theorem junction (t : ℝ) :
    compressed p*core a p t + upstream p*(meet a p t-core a p t) +
      guard a*(outer t-meet a p t) = load a := by
  rw [expansion]
  unfold outer meet
  linear_combination width_balance h + t*(mass_jump h).2 - t*(mass_jump h).1

end Kasumi.Buried
#print axioms Kasumi.Buried.extent
#print axioms Kasumi.Buried.lower_density
#print axioms Kasumi.Buried.space
#print axioms Kasumi.Buried.width_balance
#print axioms Kasumi.Buried.expansion
#print axioms Kasumi.Buried.partition
#print axioms Kasumi.Buried.mass_jump
#print axioms Kasumi.Buried.inside
#print axioms Kasumi.Buried.junction
