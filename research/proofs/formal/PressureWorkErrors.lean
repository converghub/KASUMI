import PressureWorkCertificate

/-! Reference-free mixed error identity for independently stored pressures and fluxes, with nonnegative storage and an arbitrary equilibrating certificate. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable {u f h : Vec E} {p q t : Vec V}
  (cert : Valid g p f h t) (hq : Solves g u q)

omit [Fintype V] [Fintype E] in
theorem face_error (u f : Vec E) (p q : Vec V) :
    f-corrected g u q-defect g u p f = J g (q-p) := by
  rw [corrected,defect,map_sub]
  abel

omit [Fintype V] [Fintype E] in
theorem face_change (u f h : Vec E) (p q : Vec V) (t : Vec V) :
    correction g u p f h t-lift g (q-p) =
      (-(f-h-corrected g u q),p+t-q) := by
  rw [correction,lift_apply,Prod.mk_sub_mk,←face_error g u f]
  congr 1 <;> abel

include cert hq

theorem exact_error :
    energy g (p-q) + sqN (R g) (f-h-corrected g u q) + sqN g.s (p+t-q) =
      sqN (R g) (defect g u p f-h) + sqN g.s t := by
  have he := error_exact g ((valid_iff g u p f h t).mp cert) hq
  rw [face_change,squares,←cost_eq,cost,energy_swap] at he
  simp only [sqN,map_neg,LinearMap.neg_apply,neg_neg] at he
  exact (add_assoc ..).trans he

theorem bounds_both :
    energy g (p-q) ≤ cost g u p f h t ∧
    sqN (R g) (f-h-corrected g u q) ≤ cost g u p f h t ∧
    sqN g.s (p+t-q) ≤ cost g u p f h t := by
  have hh := exact_error g cert hq
  have hp := energy_nn g (p-q)
  have hf := sq_nonnegative (f-h-corrected g u q) (R_nn g)
  have ht := sq_nonnegative (p+t-q) g.nn
  unfold cost
  exact ⟨by linarith,by linarith,by linarith⟩

theorem stored_flux :
    len (R g) (f-corrected g u q) ≤ Real.sqrt (cost g u p f h t)+
      min (len (R g) h) (len (R g) (defect g u p f)) := by
  rw [←min_add_add_left]
  obtain ⟨hp,hf,_⟩ := bounds_both g cert hq
  apply le_min
  · refine (error_triangle _ h (R_nn g)).trans (add_le_add_right ?_ _)
    rw [sub_right_comm]
    exact Real.sqrt_le_sqrt hf
  refine (error_triangle _ (defect g u p f) (R_nn g)).trans (add_le_add_right ?_ _)
  rw [face_error]
  rw [energy_swap,expandedJ] at hp
  exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonnegative _ g.nn)).trans hp)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.face_error
#print axioms Kasumi.PressureWork.face_change
#print axioms Kasumi.PressureWork.exact_error
#print axioms Kasumi.PressureWork.bounds_both
#print axioms Kasumi.PressureWork.stored_flux
