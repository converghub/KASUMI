import BoxExtents

/-! Two additional constraints arise from requiring the three reported quantities to obey one balance. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

def costLeft (q : K) (C : Limits K) (r : K) := (C.heat.hi+C.work.hi-2*r)/q
def costRight (q : K) (C : Limits K) (r : K) := (C.heat.lo+C.work.lo+2*r)/q
def pick (q : K) (C : Limits K) (r : K) :=
  max C.load.lo (max (C.load.hi-r) (costLeft q C r))
def split (q : K) (C : Limits K) (r x : K) :=
  max (C.heat.hi-r) (q*x-C.work.lo-r)

structure Fits (q r : ℝ) (C : Limits ℝ) : Prop where
  load : C.load.hi-C.load.lo≤2*r
  heat : C.heat.hi-C.heat.lo≤2*r
  work : C.work.hi-C.work.lo≤2*r
  upper : C.heat.hi+C.work.hi-q*C.load.lo≤r*(2+q)
  lower : q*C.load.hi-C.heat.lo-C.work.lo≤r*(2+q)

theorem fit (hp : 0<q) : coherent q C≤r ↔ Fits q r C := by
  simp only [coherent,free,max_le_iff,Span.radius,div_le_iff₀ (by positivity : (0:ℝ)<2+q),
    div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  rw [mul_comm r 2]
  exact ⟨fun ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ => ⟨h₁,h₂,h₃,h₄,h₅⟩,
    fun h => ⟨⟨h.load,h.heat,h.work⟩,h.upper,h.lower⟩⟩

include P
theorem mandatory (h : Common D u f q x y (q*x-y) r) : coherent q C≤r := by
  obtain ⟨h₁,h₂⟩ := (coverage P.load).mp h.1
  obtain ⟨h₃,h₄⟩ := (coverage P.heat).mp h.2.1
  obtain ⟨h₅,h₆⟩ := (coverage P.work).mp h.2.2
  have hh := mul_le_mul_of_nonneg_left h₁ P.pos.le
  have ht := mul_le_mul_of_nonneg_left h₂ P.pos.le
  rw [fit P.pos]
  constructor <;> linarith only [hh,ht,h₁,h₂,h₃,h₄,h₅,h₆]

theorem price_nonneg : 0≤free C :=
  le_max_of_le_left (div_nonneg (sub_nonneg.mpr (feasible P.load)) (by norm_num))

theorem plus : C.heat.lo+C.work.lo≤q*C.load.lo ∧ q*C.load.hi≤C.heat.hi+C.work.hi := by
  obtain ⟨p,hp,ep⟩ := P.load.low
  obtain ⟨z,hz,ez⟩ := P.load.high
  rw [←ep,←ez]
  exact ⟨by linarith only [(P.heat.encloses _ hp).1,(P.work.encloses _ hp).1],
         by linarith only [(P.heat.encloses _ hz).2,(P.work.encloses _ hz).2]⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.fit
#print axioms Kasumi.PressureBox.mandatory
#print axioms Kasumi.PressureBox.price_nonneg
#print axioms Kasumi.PressureBox.plus
