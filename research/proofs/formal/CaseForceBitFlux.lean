import CaseForceCube
import CaseForceParadox

/-! A second nearest-rounding experiment. In masks 3 → 2 the even
candidate replaces the odd one at free face 41 (archive face 65).
The residual pair is positive here. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64 Kasumi.WallLedger

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem bit_endpoints : cube.inc.dst 41 = 57 ∧ cube.inc.src 41 = 105 := by decide +kernel

theorem bit_field :
    field 2 41 = field 3 41 + 1 / 2^59 ∧
    ∀ e : Edge, e ≠ 41 → field 2 e = field 3 e := by
  constructor
  · have h : (pick rows 2 41 - pick rows 3 41) * 2^59 = scale := by decide +kernel
    rw [←sub_eq_iff_eq_add',field,field,←decode_sub,decode,
      div_eq_div_iff scale_pos.ne' (by positivity),one_mul]
    exact_mod_cast h
  · have h : every (fun e => decide (e ≠ 41 → useAlt 2 e = useAlt 3 e)) = true := by
      decide +kernel
    intro e hn
    have he : e ≠ 41 → useAlt 2 e = useAlt 3 e := of_decide_eq_true ((every_eq _).mp h e)
    rw [field,field,pick,pick,he hn]

theorem bit_delta (i : Fin 116) :
    residual (field 2) i - residual (field 3) i =
      ((if i = 57 then 1 else 0) - (if i = 105 then 1 else 0)) * (1 / 2^59) := by
  rw [residual,residual,sub_sub_sub_cancel_right,←Pi.sub_apply,←map_sub,net,
      Finset.sum_eq_single (41:Edge)]
  · have hl : (57:Cell) = i.castSucc ↔ i = 57 := by
      change (57:Fin 116).castSucc = i.castSucc ↔ i = 57
      rw [Fin.castSucc_inj,eq_comm]
    have hr : (105:Cell) = i.castSucc ↔ i = 105 := by
      change (105:Fin 116).castSucc = i.castSucc ↔ i = 105
      rw [Fin.castSucc_inj,eq_comm]
    simp only [degreeWeight,model,bit_endpoints.1,bit_endpoints.2,hl,hr,Pi.sub_apply,
      bit_field.1,add_sub_cancel_left]
  · intro e _ hn
    rw [Pi.sub_apply,bit_field.2 e hn,sub_self,mul_zero]
  · simp

theorem bit_cells :
    (∀ i : Fin 116, i ≠ 57 → i ≠ 105 → residual (field 3) i = residual (field 2) i) ∧
    residual (field 3) 57 + residual (field 3) 105 =
      residual (field 2) 57 + residual (field 2) 105 ∧
    residual (field 3) 57 < residual (field 2) 57 ∧
    residual (field 2) 57 < residual (field 2) 105 ∧
    residual (field 2) 105 < residual (field 3) 105 ∧
    0 < residual (field 3) 57 := by
  have hm : cellZ 2 57 < cellZ 2 105 ∧ 0 < cellZ 3 57 := by decide +kernel
  have ha := bit_delta 57
  have hb := bit_delta 105
  have hn : (57:Fin 116) ≠ 105 := by decide
  norm_num [hn,hn.symm] at ha hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hl hr
    have h := bit_delta i
    rw [if_neg hl,if_neg hr,sub_self,zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  · linarith only [ha,hb]
  · linarith only [ha]
  · rw [residual_eq,residual_eq]
    exact decode_order hm.1
  · linarith only [hb]
  · rw [residual_eq]
    simpa only [decode,Int.cast_zero,zero_div] using decode_order hm.2

theorem bit_midpoint :
    Rounded (field 2) ∧ Rounded (field 3) ∧
    Tie (input 41) (field 2 41) (field 3 41) ∧
    peak (field 3) = peak (field 2) := by
  refine ⟨fields_nearest 2,fields_nearest 3,?_,?_⟩
  · have a : useAlt 2 41 = false := by decide +kernel
    have b : useAlt 3 41 = true := by decide +kernel
    have t := midpoint 41 (by decide +kernel)
    rw [even_eq] at t
    rw [field,field,pick,pick,Row.pick,Row.pick,a,b,if_neg Bool.false_ne_true,if_pos rfl]
    exact t
  · exact (faithful_peak _ (rounded_faithful (fields_nearest 3))).1.trans
      (faithful_peak _ (rounded_faithful (fields_nearest 2))).1.symm

theorem bit_contraction :
    Pinch 105 57 (-residual (field 3)) (-residual (field 2)) := by
  obtain ⟨a,b,c,d,e,f⟩ := bit_cells
  constructor
  · intro i h₁ h₂
    simp only [Pi.neg_apply,a i h₂ h₁]
  · simp only [Pi.neg_apply]
    linarith only [b]
  · exact neg_lt_neg e
  · exact neg_lt_neg d
  · exact neg_lt_neg c
  · exact neg_neg_of_pos f

theorem bit_convex (F : (Fin 116 → ℝ) → ℝ) (hc : ConvexOn ℝ Set.univ F)
    (hs : ∀ σ : Equiv.Perm (Fin 116), ∀ x, F (x ∘ σ) = F x) :
    F (residual (field 2)) ≤ F (residual (field 3)) := by
  have hc' : ConvexOn ℝ Set.univ (fun x => F (-x)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simpa only [neg_add,smul_neg] using
      hc.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  simpa only [neg_neg] using
    bit_contraction.decreases hc' (hs (Equiv.swap 105 57) (- -residual (field 3)))

theorem bit_strict (F : (Fin 116 → ℝ) → ℝ) (hc : StrictConvexOn ℝ Set.univ F)
    (hs : ∀ σ : Equiv.Perm (Fin 116), ∀ x, F (x ∘ σ) = F x) :
    F (residual (field 2)) < F (residual (field 3)) := by
  have hc' : StrictConvexOn ℝ Set.univ (fun x => F (-x)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ h a b ha hb hab
    simpa only [neg_add,smul_neg] using
      hc.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (neg_injective.ne h) ha hb hab
  simpa only [neg_neg] using
    bit_contraction.strict hc' (hs (Equiv.swap 105 57) (- -residual (field 3)))

theorem bit_powers (p : ℝ) (hp : 1 < p) :
    (∑ t, |residual (field 2) t| ^ p) < ∑ t, |residual (field 3) t| ^ p := by
  simpa only [Pi.neg_apply,abs_neg] using bit_contraction.strict_powers p hp

theorem bit_one :
    (∑ t, |residual (field 2) t|) = ∑ t, |residual (field 3) t| := by
  simpa only [Pi.neg_apply,abs_neg] using bit_contraction.one_equal

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.bit_endpoints
#print axioms Kasumi.CaseForce.Cube.bit_field
#print axioms Kasumi.CaseForce.Cube.bit_delta
#print axioms Kasumi.CaseForce.Cube.bit_cells
#print axioms Kasumi.CaseForce.Cube.bit_midpoint
#print axioms Kasumi.CaseForce.Cube.bit_contraction
#print axioms Kasumi.CaseForce.Cube.bit_convex
#print axioms Kasumi.CaseForce.Cube.bit_strict
#print axioms Kasumi.CaseForce.Cube.bit_powers
#print axioms Kasumi.CaseForce.Cube.bit_one
