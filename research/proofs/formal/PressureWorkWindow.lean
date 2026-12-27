import PressureWorkDictionary
import PressureWorkSigned

/-! The same finite coefficient solve minimizes the width of the work interval for every fixed defect cap. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {I : Type*} [Fintype I] (x : I → Joint V E)

variable (z : Joint V E) (v : I → Vec V) (a : Vec I)
  {u : Vec E} {p q : Vec V}
  (hz : Carries g u p z) (hx : ∀ i, Carries g u p (x i))
  (hq : Solves g u q)

def spanWidth (u : Vec E) (p : Vec V) :=
  square g (combined x z a)-variation g u p (tested v a)

include hz hx
theorem span_width :
    spanWidth g x z v a u p = mismatch g (combined x z a) (tested v a) :=
  (dual_gap g (mix_valid g x z a hz hx) _).symm

theorem span_least :
    spanWidth g x z v (fittedWeights g x z v) u p ≤ spanWidth g x z v a u p := by
  rw [span_width g x z v _ hz hx,span_width g x z v _ hz hx]
  exact width_min ..

include hq
theorem span_bounds :
    variation g u p (tested v a) ≤ energy g (p-q) ∧
    energy g (p-q) ≤ square g (combined x z a) := by
  rw [energy_swap]
  exact ⟨lower_pressure g u p hq _,error_upper g (mix_valid g x z a hz hx) hq⟩

theorem span_work (f : Vec E) {D : ℝ}
    (hd : sqN (R g) (defect g u p f) ≤ D) :
    WorkBand g u p f (square g (combined x z a)) D
      (variation g u p (tested v a)/2) q :=
  work_band g u p f hq (span_bounds g x z v a hz hx hq).2 hd
    (div_le_div_of_nonneg_right (lower_pressure g u p hq _) zero_le_two)

omit hq in
theorem optimal_work (f : Vec E) (D : ℝ) :
    let parts (b : Vec I) := signed g u p f+D/2-variation g u p (tested v b)/2 -
      (signed g u p f-square g (combined x z b)/2)
    parts (fittedWeights g x z v) ≤ parts a := by
  have h := span_least g x z v a hz hx
  unfold spanWidth at h
  dsimp
  linarith only [h]

theorem span_exact :
    spanWidth g x z v a u p=0 ↔
      G g (tested v a)=G g (q-p) ∧ S g (tested v a)=S g (q-p) ∧
      (combined x z a).1=J g (q-p) ∧ S g (combined x z a).2=S g (q-p) := by
  have hm : energy g (q-p-tested v a) =
      energy g (q-p)-variation g u p (tested v a) := by
    rw [energy_sub,self_adjoint g (q-p),solve_change g u p hq,variation]
    ring
  have hf := mix_valid g x z a hz hx
  rw [spanWidth,←sharp_iff g hf hq,eq_comm (a:=G g (tested v a)),
    eq_comm (a:=S g (tested v a))]
  rw [←and_assoc (a:=G g (q-p)=G g (tested v a)),
    ←sub_eq_zero (a:=G g (q-p)),←sub_eq_zero (a:=S g (q-p)),←map_sub,←map_sub,
    ←show energy g (q-p-tested v a)=0 ↔
      G g (q-p-tested v a)=0 ∧ S g (q-p-tested v a)=0 from kernel ..,hm]
  constructor
  · intro h
    have he := error_upper g hf hq
    have h₁ := lower_pressure g u p hq (tested v a)
    constructor <;> linarith only [h,h₁,he]
  rintro ⟨h₁,h₂⟩
  linarith only [h₁,h₂]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.span_width
#print axioms Kasumi.PressureWork.span_least
#print axioms Kasumi.PressureWork.span_bounds
#print axioms Kasumi.PressureWork.span_work
#print axioms Kasumi.PressureWork.optimal_work
#print axioms Kasumi.PressureWork.span_exact
