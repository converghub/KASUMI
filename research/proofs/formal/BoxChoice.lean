import BoxIdentity

/-! A rational formula gives a center and places its load inside the actual measurement interval. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

structure Window (q r : ℝ) (C : Limits ℝ) (x : ℝ) : Prop where
  domain : x∈Icc C.load.lo C.load.hi
  guard : C.load.hi-r≤x ∧ x≤C.load.lo+r
  combine : C.heat.hi+C.work.hi-2*r≤q*x ∧ q*x≤C.heat.lo+C.work.lo+2*r

include P
theorem limits : C.heat.hi+C.work.hi-q*C.load.hi≤C.heat.hi-C.heat.lo ∧
    q*C.load.lo-C.heat.lo-C.work.lo≤C.heat.hi-C.heat.lo := by
  obtain ⟨p,hp,ep⟩ := P.work.high
  obtain ⟨z,hz,ez⟩ := P.work.low
  have hh := mul_le_mul_of_nonneg_left (P.load.encloses p hp).2 P.pos.le
  have hl := mul_le_mul_of_nonneg_left (P.load.encloses z hz).1 P.pos.le
  exact ⟨by linarith only [ep,hh,(P.heat.encloses _ hp).1],
         by linarith only [ez,hl,(P.heat.encloses _ hz).2]⟩

theorem choose (h : coherent q C≤r) : Window q r C (pick q C r) := by
  have hv := (fit P.pos).mp h
  have h₁ := (limits P).1.trans hv.heat
  have h₂ := (limits P).2.trans hv.heat
  have ht := feasible P.load
  have hr := (price_nonneg P).trans ((le_max_left _ _).trans h)
  have hu : pick q C r≤C.load.hi := by
    rw [pick,costLeft,max_le_iff,max_le_iff,div_le_iff₀ P.pos]
    exact ⟨ht,sub_le_self _ hr,by linarith only [h₁]⟩
  have hc : pick q C r≤C.load.lo+r := by
    rw [pick,costLeft,max_le_iff,max_le_iff,div_le_iff₀ P.pos]
    exact ⟨le_add_of_nonneg_right hr,by linarith only [hv.load],by linarith only [hv.upper]⟩
  have he : pick q C r≤costRight q C r := by
    rw [pick,costLeft,costRight,max_le_iff,max_le_iff,div_le_div_iff_of_pos_right P.pos,
      le_div_iff₀ P.pos,le_div_iff₀ P.pos]
    exact ⟨by linarith only [h₂],by linarith only [hv.lower],
      by linarith only [hv.heat,hv.work]⟩
  rw [costRight,le_div_iff₀ P.pos,mul_comm] at he
  refine ⟨⟨le_max_left _ _,hu⟩,⟨le_max_of_le_right (le_max_left _ _),hc⟩,?_,he⟩
  rw [mul_comm q,←div_le_iff₀ P.pos]
  exact le_max_of_le_right (le_max_right _ _)

theorem divide (h : coherent q C≤r) (hw : Window q r C x) :
    Common D u f q x (split q C r x) (q*x-split q C r x) r := by
  have hv := (fit P.pos).mp h
  rw [Common,coverage P.load,coverage P.heat,coverage P.work,split]
  refine ⟨hw.guard,⟨le_max_left _ _,max_le (by linarith only [hv.heat])
    (by linarith only [hw.combine.2])⟩,?_,?_⟩
  · rw [le_sub_comm]
    exact max_le (by linarith only [hw.combine.1]) (by linarith only [hv.work])
  rw [sub_le_comm]
  exact le_max_of_le_right (by linarith)

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.limits
#print axioms Kasumi.PressureBox.choose
#print axioms Kasumi.PressureBox.divide
