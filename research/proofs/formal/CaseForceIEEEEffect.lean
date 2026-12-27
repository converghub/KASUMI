import CaseForceIEEEDirected

/-! Relate the physical flux lattice to the signed frozen force functional.
Every faithful subtraction field in a one-offset case is one of two vectors. -/
noncomputable section
namespace Kasumi.CaseForce.Binary64
open Kasumi.PressureWork

variable {V E : Type*} (c : Input V E)

theorem restore (z : ℤ) : (fluxScale:ℝ) * read z = (z:ℝ) :=
  mul_div_cancel₀ _ flux_pos.ne'

theorem restore_difference :
    (fluxScale:ℝ) • difference64 c = vec c.v - vec c.u := by
  ext e
  simp only [difference64,Pi.smul_apply,smul_eq_mul,mul_sub,restore,Pi.sub_apply,vec]

theorem restore_written :
    (fluxScale:ℝ) • written64 c = vec c.change := by
  ext e
  exact restore _

variable [Fintype V] [Fintype E] (hw : valid c)

/-- The argument is in flux units. The result is in the original integer
certificate units so its sign is the sign of the normalized functional. -/
def response (z : Vec E) :=
  dot E (vec c.l) (vec c.u + (fluxScale:ℝ) • z - exact c hw)

theorem response_before : response c hw (difference64 c) = before c hw := by
  rw [response, restore_difference,add_sub_cancel,before]

theorem response_after : response c hw (written64 c) = after c hw := by
  rw [response,restore_written,after]

theorem response_other (r : ℝ) :
    response c hw (other c r) = (1+r)*before c hw - r*after c hw := by
  rw [←response_before,←response_after]
  simp only [response,other,map_sub,map_add,map_smul,smul_eq_mul]
  ring

/-- A full classification of the possible signs under any choice of a
neighbor on every edge. -/
def Split (r : ℝ) : Prop :=
  (∀ e, RoundEven (difference64 c e) (written64 c e)) ∧
  (∀ e, Up (difference64 c e) (written64 c e)) ∧
  (∀ e, Down (difference64 c e) (other c r e)) ∧
  0 < before c hw ∧ after c hw < 0 ∧
  response c hw (other c r) = (1+r)*before c hw - r*after c hw ∧
  0 < response c hw (other c r) ∧
  ∀ z, (∀ e, Faithful (difference64 c e) (z e)) →
    (response c hw z < 0 ↔ z = written64 c) ∧
    (0 < response c hw z ↔ z = other c r)

theorem split_signs [DecidableEq E] {i : E} {b : ℕ} {r : ℝ}
    (h : OneOffset c i b) (hr : 0 ≤ r)
    (hrn : ∀ e, RoundEven (difference64 c e) (written64 c e))
    (hd : Down (difference64 c i) (other c r i))
    (flip : 0 < before c hw ∧ after c hw < 0) : Split c hw r := by
  have hu := directed_upper c h hrn
  have hl := directed_lower c r h hd
  have hp : 0 < response c hw (other c r) := by
    rw [response_other]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hr flip.2.le)
      (mul_pos (by positivity) flip.1))
  have hn : response c hw (written64 c) < 0 := (response_after c hw).trans_lt flip.2
  refine ⟨hrn,hu,hl,flip.1,flip.2,response_other c hw r,hp,fun z hz => ?_⟩
  have pair := (only_two c r h hu hl z).mp hz
  constructor
  · constructor
    · intro neg
      refine pair.resolve_left (fun eq => ?_)
      rw [eq] at neg
      exact (not_lt.mpr hp.le) neg
    · rintro rfl
      exact hn
  · constructor
    · intro pos
      refine pair.resolve_right (fun eq => ?_)
      rw [eq] at pos
      exact (not_lt.mpr hn.le) pos
    · rintro rfl
      exact hp

end Kasumi.CaseForce.Binary64

#print axioms Kasumi.CaseForce.Binary64.restore
#print axioms Kasumi.CaseForce.Binary64.restore_difference
#print axioms Kasumi.CaseForce.Binary64.restore_written
#print axioms Kasumi.CaseForce.Binary64.response_before
#print axioms Kasumi.CaseForce.Binary64.response_after
#print axioms Kasumi.CaseForce.Binary64.response_other
#print axioms Kasumi.CaseForce.Binary64.split_signs
