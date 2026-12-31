import ImpactFieldBoundary
import ImpactEntropyProbe

/-! A single C¹ test on the joined double strip. It is positive at
the shared lip and vanishes on all exposed walls. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable {S : Stack} (w : Window S)

def probe (b : Bool) (z : X) := w.probe (point z ((y b z + 1) / 2))

theorem probe_smooth (b : Bool) : ContDiff ℝ 1 (probe w b) := by
  refine w.probe_smooth.comp (f := fun z => point z ((y b z + 1) / 2)) ?_
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact contDiff_apply ℝ ℝ (0 : Slot)
  · exact contDiff_apply ℝ ℝ (1 : Slot)
  · exact ((y_smooth b).add contDiff_const).div_const _
  exact contDiff_apply ℝ ℝ (3 : Slot)

theorem probe_joined : Joined (probe w) := by
  intro z
  rw [probe,probe,lip_eq,lip_eq]
  rfl

theorem probe_zero : OuterZero w (probe w) := by
  intro b z hz
  apply w.probe_supported
  rintro ⟨u,v,l,r,p,q,s,t⟩
  rcases hz with e|e|e|e|e|e|e
  · exact u.ne e.symm
  · exact v.ne e
  · exact l.ne e.symm
  · exact r.ne e
  · change 0 < (y b z + 1) / 2 at p
    change (y b z + 1) / 2 < 1 at q
    cases b <;> norm_num [y,e] at p q
  · exact s.ne e.symm
  exact t.ne e

theorem probe_nonneg (b : Bool) (z : X) : 0 ≤ probe w b z := w.probe_nonneg _

theorem probe_pos (b : Bool) {z : X} (hz : w.inside z) : 0 < probe w b z := by
  obtain ⟨u,v,l,r,p,q,s,t⟩ := hz
  refine (w.probe_pos _).mpr ⟨u,v,l,r,?_,?_,s,t⟩
  · change 0 < (y b z + 1) / 2
    cases b <;> simp only [y,Bool.false_eq_true,if_false,if_true] <;> linarith only [p]
  change (y b z + 1) / 2 < 1
  cases b <;> simp only [y,Bool.false_eq_true,if_false,if_true] <;> linarith only [q]

theorem box_interior : ∀ᵐ z ∂volume.restrict w.box, w.inside z := by
  have hn (i : Slot) (v : ℝ) : ∀ᵐ z : X ∂volume.restrict w.box, z i ≠ v :=
    ae_restrict_of_ae (Measure.ae_eval_ne (fun _ : Slot => (volume : Measure ℝ)) i v)
  have hm : MeasurableSet w.box := by rw [w.box_eq]; exact measurableSet_Icc
  filter_upwards [ae_restrict_mem hm,hn 0 w.start,hn 0 w.finish,hn 1 w.left,hn 1 w.right,
    hn 2 0,hn 2 1,hn 3 0,hn 3 1] with z hz a b c d e f g h
  obtain ⟨⟨t,u⟩,⟨l,r⟩,⟨p,q⟩,s,v⟩ := hz
  rw [still_pos] at l r
  exact ⟨t.lt_of_ne a.symm,u.lt_of_ne b,l.lt_of_ne c.symm,r.lt_of_ne d,
    p.lt_of_ne e.symm,q.lt_of_ne f,s.lt_of_ne g.symm,v.lt_of_ne h⟩

theorem probe_shock (h : S.Oriented) (b : Bool) : 0 < w.heat (probe w b) := by
  have hn := probe_nonneg w b
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_
    (Row.heat_nonneg w.during_valid hn)) (Row.heat_nonneg (w.after_valid h) hn)
  simp only [Window.before,Row.heat,Row.surfaces,Row.east,mul_zero,zero_add,add_zero]
  apply mul_pos _ (S.gas.a.heat_pos S.gas.strong)
  obtain ⟨t,ha,hb⟩ := exists_between w.early
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  apply span_positive_at _ (probe_smooth w b).continuous hn ![t,1/2,1/2] ⟨ha,hb⟩ hh hh
  refine probe_pos w b ⟨ha,hb.trans (S.time_pos.trans w.late),?_,?_,hh.1,hh.2,hh⟩
  · change w.left < pos (path 0 0 S.gas.s) t
    rw [path_pos,zero_add,sub_zero]
    exact w.initial.trans_lt (mul_lt_mul_of_pos_left ha S.gas.speed_pos)
  change pos (path 0 0 S.gas.s) t < w.right
  rw [path_pos,zero_add,sub_zero]
  exact (mul_neg_of_pos_of_neg S.gas.speed_pos hb).trans (S.deep.trans w.right_gt)

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.probe_smooth
#print axioms Kasumi.Impact.Film.probe_joined
#print axioms Kasumi.Impact.Film.probe_zero
#print axioms Kasumi.Impact.Film.probe_nonneg
#print axioms Kasumi.Impact.Film.probe_pos
#print axioms Kasumi.Impact.Film.box_interior
#print axioms Kasumi.Impact.Film.probe_shock
