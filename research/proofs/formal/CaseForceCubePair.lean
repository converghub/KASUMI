import CaseForceCubeWindow

/-! Exactly one midpoint moves between masks 20 and 28. Free edge 114
(archive face 156) sends one grid step from cell 111 to cell 69. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork

/-- Only the 116 volume elements are included. Vertex 116 is exterior.
The load already subtracts the integrated P2 divergence. -/
def residual (u : Vec Edge) (i : Fin 116) :=
  B (model cube admissible) u i.castSucc - decode (cube.b i.castSucc)

def cellZ (s : Code) (i : Fin 116) : ℤ :=
  sparse incoming outgoing (pick rows s) i.castSucc - cube.b i.castSucc

theorem residual_eq (s : Code) (i : Fin 116) : residual (field s) i = decode (cellZ s i) := by
  rw [residual,cellZ,decode_sub,sparse_eq cube incoming_ok outgoing_ok,netAt_eq]
  congr 1
  have h := congrFun (divergence_Z cube admissible (pick rows s)) i.castSucc
  rw [←restore_field,map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact (eq_div_iff scale_pos.ne').mpr ((mul_comm _ _).trans h)

theorem decode_order {a b : ℤ} (h : a < b) : decode a < decode b :=
  (div_lt_div_iff_of_pos_right scale_pos).mpr (by exact_mod_cast h)

theorem pair_endpoints : cube.inc.dst 114 = 69 ∧ cube.inc.src 114 = 111 := by decide +kernel

theorem pair_field :
    field 28 114 = field 20 114 + 1 / 2^59 ∧
    ∀ e : Edge, e ≠ 114 → field 28 e = field 20 e := by
  constructor
  · have h : (pick rows 28 114 - pick rows 20 114) * 2^59 = scale := by decide +kernel
    rw [←sub_eq_iff_eq_add',field,field,←decode_sub,decode,
      div_eq_div_iff scale_pos.ne' (by positivity),one_mul]
    exact_mod_cast h
  · have h : every (fun e => decide (e ≠ 114 → useAlt 28 e = useAlt 20 e)) = true := by
      decide +kernel
    intro e hn
    have he : e ≠ 114 → useAlt 28 e = useAlt 20 e := of_decide_eq_true ((every_eq _).mp h e)
    rw [field,field,pick,pick,he hn]

theorem pair_delta (i : Fin 116) :
    residual (field 28) i - residual (field 20) i =
      ((if i = 69 then 1 else 0) - (if i = 111 then 1 else 0)) * (1 / 2^59) := by
  rw [residual,residual,sub_sub_sub_cancel_right,←Pi.sub_apply,←map_sub,net,
      Finset.sum_eq_single (114:Edge)]
  · have hl : (69:Cell) = i.castSucc ↔ i = 69 := by
      change (69:Fin 116).castSucc = i.castSucc ↔ i = 69
      rw [Fin.castSucc_inj,eq_comm]
    have hr : (111:Cell) = i.castSucc ↔ i = 111 := by
      change (111:Fin 116).castSucc = i.castSucc ↔ i = 111
      rw [Fin.castSucc_inj,eq_comm]
    simp only [degreeWeight,model,pair_endpoints.1,pair_endpoints.2,hl,hr,Pi.sub_apply,
      pair_field.1,add_sub_cancel_left]
  · intro e _ hn
    rw [Pi.sub_apply,pair_field.2 e hn,sub_self,mul_zero]
  · simp

theorem pair_cells :
    (∀ i : Fin 116, i ≠ 69 → i ≠ 111 → residual (field 20) i = residual (field 28) i) ∧
    residual (field 20) 69 + residual (field 20) 111 =
      residual (field 28) 69 + residual (field 28) 111 ∧
    residual (field 20) 69 < residual (field 28) 69 ∧
    residual (field 28) 69 < residual (field 28) 111 ∧
    residual (field 28) 111 < residual (field 20) 111 ∧
    residual (field 20) 111 < 0 := by
  have hm : cellZ 28 69 < cellZ 28 111 ∧ cellZ 20 111 < 0 := by decide +kernel
  have ha := pair_delta 69
  have hb := pair_delta 111
  have hn : (69:Fin 116) ≠ 111 := by decide
  norm_num [hn,hn.symm] at ha hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hl hr
    have h := pair_delta i
    rw [if_neg hl,if_neg hr,sub_self,zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  · linarith only [ha,hb]
  · linarith only [ha]
  · rw [residual_eq,residual_eq]
    exact decode_order hm.1
  · linarith only [hb]
  · rw [residual_eq]
    simpa only [decode,Int.cast_zero,zero_div] using decode_order hm.2

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.residual_eq
#print axioms Kasumi.CaseForce.Cube.decode_order
#print axioms Kasumi.CaseForce.Cube.pair_endpoints
#print axioms Kasumi.CaseForce.Cube.pair_field
#print axioms Kasumi.CaseForce.Cube.pair_delta
#print axioms Kasumi.CaseForce.Cube.pair_cells
