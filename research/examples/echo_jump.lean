import echo_shock

/-! A moving compression jump into an initially quiescent state. Both
shortening and momentum are densities per unit travel coordinate.
The low stiffness parameter can vary between material laws. Only the
case c = 1/2 is used by the thermal solver. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath

/-- Shortening where the two pressure branches coincide. -/
def transition (c : ℝ) := offset/(1-c^2)
def highStored (c E : ℝ) := E^2/2 - offset*E + offset*transition c/2
def dissipation (c a : ℝ) :=
  let v := velocity a (echo a)
  load a (echo a)*v - ratio a*(v^2/2 + highStored c (squeeze a))

variable {a b c M D : ℝ}

theorem joined_law (hc : c ∈ Ioo (0:ℝ) 1) :
    transition c - offset = c^2*transition c ∧
    highStored c (transition c) = c^2*(transition c)^2/2 := by
  have h : 0 < 1-c^2 := by nlinarith only [hc.1,hc.2]
  unfold highStored transition
  constructor <;> field_simp <;> ring

theorem ratio_bounds (ha : a ∈ Icc (2:ℝ) 4) :
    ratio a ∈ Icc (2/3:ℝ) (4/5) := by
  have hp : 0 < 1+a := by linarith only [ha.1]
  unfold ratio
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [ha.1]
  · apply (div_le_iff₀ hp).mpr
    linarith only [ha.2]

theorem front_jump (ha : a ∈ Icc (2:ℝ) 4) :
    velocity a (echo a) = ratio a * squeeze a ∧
    load a (echo a) = ratio a * velocity a (echo a) := by
  have h : 0 < a := by linarith only [ha.1]
  unfold velocity squeeze load ratio echo
  constructor <;> field_simp <;> ring

/-- With the incoming invariant fixed, the two jump balances determine
the speed of the shock and the reflected invariant simultaneously. -/
theorem unique_jump (ha : a ∈ Icc (2:ℝ) 4)
    (he : velocity a b = D*(offset + load a b)) (hp : load a b = D*velocity a b) :
    D = ratio a ∧ b = echo a := by
  have h : 0 < a := by linarith only [ha.1]
  unfold load velocity offset at he hp
  have hd : D = ratio a := by
    unfold ratio
    apply (eq_div_iff (by positivity : 1+a ≠ 0)).mpr
    linarith only [he,hp]
  refine ⟨hd,?_⟩
  rw [hd,ratio] at hp
  field_simp at hp
  unfold echo
  apply (eq_div_iff (by positivity : 1+2*a ≠ 0)).mpr
  linarith only [hp]

theorem front_law (ha : a ∈ Icc (2:ℝ) 4) (hc : c ∈ Ioo 0 (ratio a)) :
    c < ratio a ∧ ratio a < 1 ∧ transition c < squeeze a ∧
    dissipation c a = ratio a * offset * (squeeze a - transition c)/2 ∧
    0 < dissipation c a := by
  obtain ⟨hv,hp⟩ := front_jump ha
  have hd : ratio a < 1 := by linarith only [(ratio_bounds ha).2]
  have ho : 0 < offset := by norm_num [offset]
  have he : offset = (1 - (ratio a)^2) * squeeze a := by
    calc
      _ = squeeze a - load a (echo a) := by unfold squeeze; ring
      _ = _ := by rw [hp,hv]; ring
  have h₁ : 0 < 1 - (ratio a)^2 := by nlinarith only [hc.1,hc.2,hd]
  have h₂ : 0 < squeeze a := pos_of_mul_pos_right (he ▸ ho) h₁.le
  have h₃ : 0 < 1-c^2 := by nlinarith only [hc.1,hc.2,hd]
  have hs : transition c < squeeze a := by
    apply (div_lt_iff₀ h₃).mpr
    rw [he,mul_comm]
    exact mul_lt_mul_of_pos_left (by nlinarith only [hc.1,hc.2]) h₂
  have hl : dissipation c a = ratio a * offset * (squeeze a - transition c)/2 := by
    unfold dissipation
    dsimp only
    unfold highStored
    rw [hp,hv]
    linear_combination (ratio a * squeeze a / 2)*he
  refine ⟨hc.2,hd,hs,hl,?_⟩
  rw [hl]
  exact div_pos (mul_pos (mul_pos (hc.1.trans hc.2) ho) (sub_pos.mpr hs)) (by norm_num)

theorem fixed_loss (ha : a ∈ Icc (2:ℝ) 4) :
    (1+a)*dissipation (1/2) a = generation a := by
  have hc : (1/2:ℝ) ∈ Ioo 0 (ratio a) :=
    ⟨by norm_num,by linarith only [(ratio_bounds ha).1]⟩
  have hh : transition (1/2) = 4*offset/3 := by norm_num [transition,offset]
  have hx : 0 < a := by linarith only [ha.1]
  rw [(front_law ha hc).2.2.2.1,hh,generation,ratio]
  field_simp
  ring

/-- Changing the upstream sound speed realizes any supersonic incident
Mach number locally. This does not vary the law in the thermal calculation. -/
theorem specified_mach (ha : a ∈ Icc (2:ℝ) 4) (hm : 1 < M) :
    ∃ c : ℝ, c ∈ Ioo 0 (ratio a) ∧ ratio a / c = M ∧
    transition c < squeeze a ∧ 0 < dissipation c a := by
  have hp : 0 < ratio a := by linarith only [(ratio_bounds ha).1]
  have hm' : 0 < M := zero_lt_one.trans hm
  have hc : ratio a / M ∈ Ioo 0 (ratio a) :=
    ⟨div_pos hp hm',div_lt_self hp hm⟩
  have hl := front_law ha hc
  refine ⟨_,hc,?_,hl.2.2.1,hl.2.2.2.2⟩
  field_simp

end Kasumi.Echo
end
#print axioms Kasumi.Echo.joined_law
#print axioms Kasumi.Echo.ratio_bounds
#print axioms Kasumi.Echo.front_jump
#print axioms Kasumi.Echo.unique_jump
#print axioms Kasumi.Echo.front_law
#print axioms Kasumi.Echo.fixed_loss
#print axioms Kasumi.Echo.specified_mach
