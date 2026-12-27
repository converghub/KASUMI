import CaseForceCubeChoices

/-! All nearest fields use one primal solution. Each force component needs
one dual witness. An exact seven-term shift transports its center without
changing the residual bound or recomputing the projection. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.WallLedger

theorem admissible : valid cube := accept_weights cube weights_ok
theorem graph_ok : checks cube := accept_flows cube primal_ok dual_ok
theorem transverse_ok : checks lateral := accept_flows lateral primal_ok side_ok

def denom : ℤ := scale * unitL
def ticks : ℤ := 10^29

theorem denom_pos : 0 < (denom:ℝ) := by norm_num [denom,scale,unitL]
theorem ticks_pos : 0 < (ticks:ℝ) := by norm_num [ticks]

theorem restore_field (s : Code) : (scale:ℝ) • field s = vec (pick rows s) := by
  ext e
  exact mul_div_cancel₀ _ scale_pos.ne'

variable (c : Input Cell Edge)

def gain (s : Code) : ℤ := total fun j : Slot =>
  if bit s j then c.l (point j) * ((rows (point j)).alt.units - (rows (point j)).lift.units)
  else 0

def anchor : ℤ :=
  total (fun e => c.l e * (c.v e - pred c e)) +
    total (fun e => difference c c.z e * c.h e) +
    total (fun e => c.l e * writeDiff c e)

def spanSq : ℤ :=
  total (fun e => c.h e * c.h e) * total (fun e => c.m e * c.m e)

def score (s : Code) : ℤ := anchor c + gain c s

theorem anchor_eq : anchor c = centerZ c + installed c := by
  simp only [anchor,centerZ,installed,gram,total_eq,Pi.sub_apply]

theorem span_eq : spanSq c = radiusZ c := by
  simp only [spanSq,radiusZ,gram,total_eq]

theorem gain_eq (hc : ∀ e, c.change e = (rows e).lift.units) (s : Code) :
    gain c s = gram c.l (pick rows s - c.change) := by
  let f (e : Edge) := c.l e * ((pick rows s - c.change) e)
  have h : ∑ e ∈ Finset.univ.image point, f e = ∑ e, f e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ hn
    have he : slot e = none := by
      cases hk : slot e with
      | none => rfl
      | some j => exact (hn (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,point_of_slot hk⟩)).elim
    simp only [f,Pi.sub_apply,hc,pick,useAlt,he,Row.pick,Bool.false_eq_true,
      if_false,sub_self,mul_zero]
  rw [Finset.sum_image (fun _ _ _ _ he => point_inj he)] at h
  refine Eq.trans ?_ h
  rw [gain,total_eq]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,Pi.sub_apply,hc,pick,useAlt,at_point,Row.pick]
  split_ifs <;> simp

variable (hw : valid c)

/-- A dimensionless component of the frozen weak-force error. -/
def component (u : Vec Edge) :=
  dot Edge (vec c.l) ((scale:ℝ) • u - exact c hw) / (denom:ℝ)

def drag := component cube admissible
def side := component lateral admissible

theorem same_projection : exact lateral admissible = exact cube admissible := rfl

theorem component_shift (hu : vec c.u = 0) (hc : ∀ e, c.change e = (rows e).lift.units)
    (s : Code) :
    component c hw (field s) * denom = after c hw + (gain c s:ℝ) := by
  have he : vec (pick rows s - c.change) = vec (pick rows s) - vec c.change := by
    ext i
    simp only [vec,Pi.sub_apply,Int.cast_sub]
  rw [component,div_mul_cancel₀ _ denom_pos.ne',restore_field,gain_eq c hc,
      ←polar_Z,he,after,hu,zero_add,map_sub,map_sub,map_sub]
  abel

theorem force_square (ok : checks c) (hu : vec c.u = 0)
    (hc : ∀ e, c.change e = (rows e).lift.units) (s : Code) :
    (component c hw (field s) * denom - (score c s:ℝ))^2 ≤ (spanSq c:ℝ) := by
  rw [component_shift c hw hu hc,score,anchor_eq,Int.cast_add,Int.cast_add,offset_Z,span_eq,
    add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact force_window c hw ok

def mark (s : Code) : ℝ := ((ticks * score c s : ℤ) : ℝ) / (denom:ℝ)

theorem force_enclosure (ok : checks c) (hu : vec c.u = 0)
    (hc : ∀ e, c.change e = (rows e).lift.units)
    (size : spanSq c * ticks^2 < (4*denom)^2) (s : Code) :
    |(ticks:ℝ) * component c hw (field s) - mark c s| < 4 := by
  have h := mul_le_mul_of_nonneg_right (force_square c hw ok hu hc s) (sq_nonneg (ticks:ℝ))
  have r : (spanSq c:ℝ) * (ticks:ℝ)^2 < (4*(denom:ℝ))^2 := by exact_mod_cast size
  have hb := h.trans_lt r
  rw [←mul_pow] at hb
  have a := abs_lt_of_sq_lt_sq hb (mul_nonneg (by norm_num) denom_pos.le)
  apply lt_of_mul_lt_mul_right _ denom_pos.le
  rw [←abs_of_pos denom_pos,←abs_mul,abs_of_pos denom_pos,sub_mul,mark,
      div_mul_cancel₀ _ denom_pos.ne',Int.cast_mul]
  convert a using 2
  ring

theorem bracket {a b : ℤ} {x : ℝ} {s : Code}
    (h : |(ticks:ℝ) * x - mark c s| < 4)
    (k : (a+4) * denom < ticks * score c s ∧ ticks * score c s < (b-4) * denom) :
    (a:ℝ) < ticks * x ∧ (ticks:ℝ) * x < (b:ℝ) := by
  have lo : (a:ℝ) + 4 < mark c s := by
    rw [mark,lt_div_iff₀ denom_pos]
    exact_mod_cast k.1
  have hi : mark c s < (b:ℝ) - 4 := by
    rw [mark,div_lt_iff₀ denom_pos]
    exact_mod_cast k.2
  obtain ⟨hl,hh⟩ := abs_lt.mp h
  constructor <;> linarith only [hl,hh,lo,hi]

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.admissible
#print axioms Kasumi.CaseForce.Cube.graph_ok
#print axioms Kasumi.CaseForce.Cube.transverse_ok
#print axioms Kasumi.CaseForce.Cube.denom_pos
#print axioms Kasumi.CaseForce.Cube.ticks_pos
#print axioms Kasumi.CaseForce.Cube.restore_field
#print axioms Kasumi.CaseForce.Cube.anchor_eq
#print axioms Kasumi.CaseForce.Cube.span_eq
#print axioms Kasumi.CaseForce.Cube.gain_eq
#print axioms Kasumi.CaseForce.Cube.same_projection
#print axioms Kasumi.CaseForce.Cube.component_shift
#print axioms Kasumi.CaseForce.Cube.force_square
#print axioms Kasumi.CaseForce.Cube.force_enclosure
#print axioms Kasumi.CaseForce.Cube.bracket
