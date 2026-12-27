import PressureWorkBlend

/-! Storage can receive face imbalance even when only some cells have positive storage. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

def CanAbsorb (r : Vec V) := ∀ i, g.s i=0 → r i=0
def absorb (r : Vec V) : Vec V := fun i => r i/g.s i
def route (h : Vec E) (b : ℝ) := (1-b) • h
def shift (t : Vec V) (h : Vec E) (b : ℝ) := t+b • absorb g (B g h)

omit [Fintype V] [Fintype E] in
theorem absorb_iff (r : Vec V) :
    CanAbsorb g r ↔ S g (absorb g r)=r := by
  constructor
  · intro hc
    funext i
    rw [mem_S,absorb]
    by_cases hz : g.s i=0
    · rw [hz,hc i hz,zero_mul]
    exact mul_div_cancel₀ _ hz
  intro he i hz
  rw [←he,mem_S,hz,zero_mul]

omit [Fintype V] [Fintype E] in
theorem all_positive (r : Vec V) (hs : ∀ i, 0 < g.s i) : CanAbsorb g r :=
  fun i hz => False.elim ((hs i).ne' hz)

omit [Fintype E] in
theorem sq_reaction (t : Vec V) :
    sqN g.s t = ∑ i, (S g t i)^2 / g.s i := by
  rw [sq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mem_S]
  by_cases hs : g.s i=0
  · simp [hs]
  field_simp
  ring

omit [Fintype V] in
theorem routable (hc : CanAbsorb g (B g h)) (b : ℝ) (hx : Valid g p f h t) :
    Valid g p f (route h b) (shift g t h b) := by
  rw [Valid,show balance g p f=_ from hx,route,shift,map_smul,map_add,map_smul,
    (absorb_iff ..).mp hc]
  module

include cert in
omit [Fintype V] in
theorem full_shift (hc : CanAbsorb g (B g h)) :
    S g (shift g t h 1) = balance g p f := by
  rw [shift,one_smul,map_add,(absorb_iff ..).mp hc,show balance g p f=_ from cert,add_comm]

include cert in
theorem endpoint_cost (hc : CanAbsorb g (B g h)) :
    cost g u p f 0 (shift g t h 1) =
      sqN (R g) (defect g u p f)+∑ i, (balance g p f i)^2 / g.s i := by
  rw [cost,sub_zero,sq_reaction,full_shift g cert hc]

theorem separation (hc : CanAbsorb g (B g h)) :
    square g (correction g u p f h t-correction g u p f 0 (shift g t h 1)) =
      sqN (R g) h+∑ i, (B g h i)^2/g.s i := by
  rw [square_diff,squares,Prod.fst_sub,Prod.snd_sub,correction,correction,shift,one_smul]
  simp only [zero_sub,add_sub_cancel_left]
  rw [show -defect g u p f-(h-defect g u p f) = -h by abel,sq_reaction,
    (absorb_iff ..).mp hc]
  simp [sqN]

omit [Fintype V] in
theorem correction_mix (b : ℝ) :
    correction g u p f (route h b) (shift g t h b) =
      convex b (correction g u p f h t) (correction g u p f 0 (shift g t h 1)) := by
  rw [convex,correction,correction,correction,route,shift,shift]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
    module

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.absorb_iff
#print axioms Kasumi.PressureWork.all_positive
#print axioms Kasumi.PressureWork.sq_reaction
#print axioms Kasumi.PressureWork.routable
#print axioms Kasumi.PressureWork.full_shift
#print axioms Kasumi.PressureWork.endpoint_cost
#print axioms Kasumi.PressureWork.separation
#print axioms Kasumi.PressureWork.correction_mix
