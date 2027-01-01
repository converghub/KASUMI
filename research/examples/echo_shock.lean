import echo_core

/-! Cumulative shock heating in the clock of the incoming characteristic. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath

theorem echo_increment {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (b - echo b) - (a - echo a) ∈ Icc (0:ℝ) (b-a) := by
  have hp := ha.trans hb
  have he : echo b - echo a = (b-a)/((1+2*b)*(1+2*a)) := by
    unfold echo
    field_simp
    ring
  have hd : 1 ≤ (1+2*b)*(1+2*a) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hp]) (by linarith only [ha])
  have hx := div_le_self (sub_nonneg.mpr hb) hd
  have hy := div_nonneg (sub_nonneg.mpr hb) (zero_le_one.trans hd)
  constructor <;> linarith only [he,hx,hy]

theorem compression_range {a : ℝ} (ha : a ∈ Icc (2:ℝ) 4) :
    a - echo a - 2/3 ∈ Icc (14/15:ℝ) (26/9) := by
  have hl := (echo_increment (by norm_num : (0:ℝ) ≤ 2) ha.1).1
  have hu := (echo_increment (by linarith only [ha.1] : 0 ≤ a) ha.2).1
  norm_num [echo] at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem generation_eq (a : ℝ) : generation a = a * (a - echo a - 2/3)/256 := by
  unfold generation squeeze load offset
  ring

theorem generation_range {a : ℝ} (ha : a ∈ Icc (2:ℝ) 4) :
    generation a ∈ Icc (0.007:ℝ) 0.05 := by
  rw [generation_eq]
  obtain ⟨h₁,h₂⟩ := compression_range ha
  constructor
  · linarith only [mul_le_mul ha.1 h₁ (by norm_num) (by linarith only [ha.1] : 0 ≤ a)]
  · linarith only [mul_le_mul ha.2 h₂ (by linarith only [h₁] : 0 ≤ a - echo a - 2/3)
      (by norm_num)]

theorem generation_lipschitz {a b : ℝ} (ha : a ∈ Icc (2:ℝ) 4) (hb : b ∈ Icc (2:ℝ) 4) :
    |generation a - generation b| ≤ 0.05 * |a-b| := by
  have hc : |(a - echo a - 2/3) - (b - echo b - 2/3)| ≤ |a-b| := by
    rw [sub_sub_sub_cancel_right]
    rcases le_total a b with h|h
    · rw [abs_sub_comm,abs_sub_comm a b]
      have he := echo_increment (by linarith only [ha.1] : 0 ≤ a) h
      rw [abs_of_nonneg he.1,abs_of_nonneg (sub_nonneg.mpr h)]
      exact he.2
    · have he := echo_increment (by linarith only [hb.1] : 0 ≤ b) h
      rw [abs_of_nonneg he.1,abs_of_nonneg (sub_nonneg.mpr h)]
      exact he.2
  have hd : |a - echo a - 2/3| ≤ 3 := by
    obtain ⟨hl,hu⟩ := compression_range ha
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu]
  have hf : |b| ≤ 4 := abs_le.mpr ⟨by linarith only [hb.1],hb.2⟩
  rw [generation_eq,generation_eq,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<256)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 256)).mpr
  refine (abs_sub_le _ (b * (a - echo a - 2/3)) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg (a-b)),
    mul_le_mul hf hc (abs_nonneg _) (by norm_num),abs_nonneg (a-b)]

theorem generation_cont (w : Signal) : Continuous (fun s => generation (w.a s)) := by
  have h := w.cont
  have hp (s : ℝ) : 1+2*w.a s ≠ 0 := by linarith only [(w.range s).1]
  unfold generation squeeze load echo
  fun_prop (disch := exact hp)

end Kasumi.Echo
end
#print axioms Kasumi.Echo.echo_increment
#print axioms Kasumi.Echo.compression_range
#print axioms Kasumi.Echo.generation_eq
#print axioms Kasumi.Echo.generation_range
#print axioms Kasumi.Echo.generation_lipschitz
#print axioms Kasumi.Echo.generation_cont
