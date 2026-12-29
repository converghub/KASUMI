import ImpactSecondSources

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! One pair of smooth tests sees all bulk mechanisms and the actual
slip plane. They vanish at the outer faces and at both end times.
The constant test also detects all six terms. -/

open Entropy

variable {S : Stack} (w : Window S)

structure Detects (φ : Bool → Scalar) : Prop where
  interior : ∀ b z, w.inside z → 0 < φ b z
  seam : ∀ t x v : ℝ, w.start < t → t < 0 → 0 < x → x < S.depth → 0 < v → v < 1 →
    0 < φ false ![t,x,1,v]

def probe (b : Bool) : Scalar := fun z =>
  gate w.start w.finish (z 0) * (gate w.left w.right (z 1) *
    (gate (-1) 1 (y b z) * gate 0 1 (z 3)))

theorem probe_smooth (b : Bool) : ContDiff ℝ 1 (probe w b) :=
  ((gate_smooth _ _).comp (contDiff_apply ℝ ℝ (0 : Slot))).mul
    (((gate_smooth _ _).comp (contDiff_apply ℝ ℝ (1 : Slot))).mul
      (((gate_smooth _ _).comp (y_smooth b)).mul
        ((gate_smooth _ _).comp (contDiff_apply ℝ ℝ (3 : Slot)))))

theorem probe_join : Joined (probe w) := by
  intro z
  simp only [probe,lip_eq]
  rfl

theorem probe_nonneg (b : Bool) (z : X) : 0 ≤ probe w b z :=
  mul_nonneg (gate_nonneg _ _ _) (mul_nonneg (gate_nonneg _ _ _)
    (mul_nonneg (gate_nonneg _ _ _) (gate_nonneg _ _ _)))

theorem probe_pos (b : Bool) (z : X) :
    0 < probe w b z ↔ w.start < z 0 ∧ z 0 < w.finish ∧ w.left < z 1 ∧ z 1 < w.right ∧
      -1 < y b z ∧ y b z < 1 ∧ 0 < z 3 ∧ z 3 < 1 := by
  simp only [probe,mul_pos_iff,not_lt.mpr (gate_nonneg _ _ _),false_and,or_false,
    gate_pos,and_assoc]

theorem probe_boundary : InteriorTest w (probe w) := by
  have h (b : Bool) (z : X) (hne : ¬ 0 < probe w b z) : probe w b z = 0 :=
    le_antisymm (le_of_not_gt hne) (probe_nonneg w b z)
  refine ⟨?_,fun b z he => h b z (fun hp => ((probe_pos w b z).mp hp).1.ne he.symm),
    fun b z he => h b z (fun hp => ((probe_pos w b z).mp hp).2.1.ne he),
    fun b z he => h b z (fun hp => ((probe_pos w b z).mp hp).2.2.1.ne he.symm),
    fun b z he => h b z (fun hp => ((probe_pos w b z).mp hp).2.2.2.1.ne he)⟩
  intro b z hz
  apply h
  intro hp
  obtain ⟨_,_,_,_,l,r,u,v⟩ := (probe_pos w b z).mp hp
  rcases hz with he|he|he
  · cases b <;> simp [y,he] at l r
  · exact u.ne he.symm
  exact v.ne he

theorem probe_detects : Detects w (probe w) := by
  constructor
  · intro b z hz
    obtain ⟨a,e,l,r,u,v,p,q⟩ := hz
    rw [probe_pos]
    refine ⟨a,e,l,r,?_,?_,p,q⟩ <;> cases b <;> simp [y] <;> linarith only [u,v]
  intro t x v ha he hl hr hu hv
  rw [probe_pos]
  exact ⟨ha,he.trans (S.time_pos.trans w.late),w.left_neg.trans hl,hr.trans w.right_gt,
    by change (-1 : ℝ) < 1 + -1; norm_num,by change (1 : ℝ) + -1 < 1; norm_num,hu,hv⟩

theorem unit_detects : Detects w ones :=
  ⟨fun _ _ _ => one_pos,fun _ _ _ _ _ _ _ _ _ => one_pos⟩

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.probe_smooth
#print axioms Kasumi.Impact.Film.Second.probe_join
#print axioms Kasumi.Impact.Film.Second.probe_nonneg
#print axioms Kasumi.Impact.Film.Second.probe_pos
#print axioms Kasumi.Impact.Film.Second.probe_boundary
#print axioms Kasumi.Impact.Film.Second.probe_detects
#print axioms Kasumi.Impact.Film.Second.unit_detects
