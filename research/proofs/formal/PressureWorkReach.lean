import PressureWorkSwing

/-! Sharp attainability of all intermediate work values, including zero circulation and acyclic graphs. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

def HasCycle := ∃ z, Cyclic g z ∧ z ≠ 0

theorem root_line {s r y : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hl : loss s r ≤ y) (hu : y ≤ gain s r) :
    ∃ a, a^2 ≤ r^2 ∧ -s*a-a^2/2=y := by
  rw [loss] at hl
  rw [gain] at hu
  have hp : (s-min s r)^2 ≤ s^2-2*y := by linarith only [hu]
  have h₀ := (sq_nonneg _).trans hp
  let k := Real.sqrt (s^2-2*y)
  have hk : k^2=s^2-2*y := Real.sq_sqrt h₀
  have ha : s-min s r ≤ k := by
    have hv := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (sub_nonneg.mpr (min_le_left ..))] at hv
    exact hv
  have hb : k ≤ s+r := Real.sqrt_le_iff.mpr
    ⟨add_nonneg hs hr,by linarith only [hl]⟩
  refine ⟨k-s,?_,by linarith only [hk]⟩
  have h₁ : 0 ≤ k-s+r := by linarith only [ha,min_le_right s r]
  have h₂ : 0 ≤ r-(k-s) := by linarith only [hb]
  nlinarith only [mul_nonneg h₁ h₂]

theorem range_fill (hcy : HasCycle g) {r y : ℝ} (hr : 0 ≤ r)
    (hl : loss (speed g u) r ≤ y) (hu : y ≤ gain (speed g u) r) :
    ∃ z, Cyclic g z ∧ sqN (R g) z ≤ r^2 ∧ increment g u z=y := by
  obtain ⟨a,ha,hh⟩ := root_line (speed_nn g u) hr hl hu
  by_cases hc : circulation g u=0
  · obtain ⟨z,hz,hn⟩ := hcy
    have hp : 0 < len (R g) z := Real.sqrt_pos.mpr (sq_pos _ _ (R_pos g) hn)
    have he : sqN (R g) ((a/len (R g) z) • z) = a^2 := by
      rw [sq_scale,←len_squared z (R_nn g),←mul_pow,div_mul_cancel₀ _ hp.ne']
    refine ⟨_,?_,he.le.trans ha,?_⟩
    · rw [Cyclic,map_smul,show B g z=0 from hz,smul_zero]
    rw [increment,hc,map_zero,LinearMap.zero_apply,he]
    rw [speed,hc,len,sq_origin,Real.sqrt_zero] at hh
    linarith only [hh]
  have he := line_work g u ((speed_pos ..).mpr hc) a
  exact ⟨_,line_free g u a,he.1.le.trans ha,he.2.trans hh⟩

theorem cycle_reachable {r y : ℝ} (hr : 0 ≤ r) :
    (∃ z, Cyclic g z ∧ sqN (R g) z ≤ r^2 ∧ increment g u z=y) ↔
    y=0 ∨ HasCycle g ∧ loss (speed g u) r ≤ y ∧ y ≤ gain (speed g u) r := by
  constructor
  · rintro ⟨z,hz,hb,rfl⟩
    by_cases hn : z=0
    · left
      simp [increment,hn,sq_origin]
    exact Or.inr ⟨⟨z,hz,hn⟩,swing g u hr hb⟩
  rintro (rfl|⟨hc,hl,hu⟩)
  · exact ⟨0,by simp [Cyclic],by rw [sq_origin]; exact sq_nonneg _,by simp [increment,sq_origin]⟩
  exact range_fill g u hc hr hl hu

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.root_line
#print axioms Kasumi.PressureWork.range_fill
#print axioms Kasumi.PressureWork.cycle_reachable
