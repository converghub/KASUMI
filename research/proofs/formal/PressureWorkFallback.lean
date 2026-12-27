import PressureWorkEvidence

/-! Zero storage needs no division. With mixed storage at least the faces joining active cells can be rerouted. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

variable {D Y Z : ℝ} (hd : sqN (R g) (defect g u p f) ≤ D)
  (hy : sqN (R g) h ≤ Y) (hz : sqN g.s t ≤ Z)

include cert hq hd hy hz in
theorem fallback {U : ℝ} (hu : cost g u p f h t ≤ U) :
    energy g (p-q) ≤ U ∧
    len (R g) (f-corrected g u q) ≤ min (Real.sqrt (D+Y+Z/2))
      ((Real.sqrt D+Real.sqrt Y+Real.sqrt U)/2) := by
  refine ⟨(bounds_both g cert hq).1.trans hu,le_min ?_ ?_⟩
  · exact Real.sqrt_le_sqrt (mixed_square g cert hq hd hy hz)
  have hb := inexpensive g cert hq
  have hc := add_le_add (add_le_add (len_cap _ hd) (len_cap _ hy)) (Real.sqrt_le_sqrt hu)
  linarith only [hb,hc]

def localFace (h : Vec E) : Vec E := fun k =>
  if 0 < g.s (g.src k) ∧ 0 < g.s (g.dst k) then h k else 0

omit [Fintype V] in
theorem local_routing (h : Vec E) : CanAbsorb g (B g (localFace g h)) := by
  intro i hi
  rw [net]
  refine sum_eq_zero fun k _ => ?_
  rw [localFace]
  split_ifs with hk
  · have hn : g.src k ≠ i := fun he => hk.1.ne' (he.symm ▸ hi)
    have hm : g.dst k ≠ i := fun he => hk.2.ne' (he.symm ▸ hi)
    simp [degreeWeight,hn,hm]
  exact mul_zero _

include cert in
omit [Fintype V] in
theorem reroute {y : Vec E} (hs : CanAbsorb g (B g y)) (b : ℝ) :
    Valid g p f (h-b • y) (shift g t y b) := by
  rw [Valid,show balance g p f=_ from cert,map_sub,map_smul,shift,map_add,map_smul,
    (absorb_iff ..).mp hs]
  abel

include cert in
omit [Fintype V] in
theorem partial_storage (b : ℝ) :
    Valid g p f (h-b • localFace g h) (shift g t (localFace g h) b) :=
  reroute g cert (local_routing g h) b

omit [Fintype V] in
theorem pure_reaction (ha : CanAbsorb g (balance g p f)) :
    Valid g p f 0 (absorb g (balance g p f)) := by
  rw [Valid,map_zero,zero_add,(absorb_iff ..).mp ha]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.fallback
#print axioms Kasumi.PressureWork.local_routing
#print axioms Kasumi.PressureWork.reroute
#print axioms Kasumi.PressureWork.partial_storage
#print axioms Kasumi.PressureWork.pure_reaction
