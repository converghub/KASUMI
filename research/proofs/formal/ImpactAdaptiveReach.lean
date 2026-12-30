import ImpactAdaptiveMixed

/-! Translate only the shock coordinate by the unavoidable load of the prescribed gas samples. Necessity will include the physically attainable lower shear face. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
open Atlas.Realization (Admissible Tail)
open Design (Grid)
local notation "Channel" => Design.Channel
variable {T p a B t s : ℝ} {x v : Heat} {d : Grid} {n : ℕ} {R : EightVector}
variable {e y : Channel → ℝ} {tree : Survey Channel n}

open Coupled Atlas
open Crossing (Profile)
open Rail (Rig)
open Hull (Setting Trial)
open Realization (anchor Calibration visible all_integrals)
variable {S : Setting} {g : Profile} {r : Rig} {hp : 0 < p}


theorem transport {Q : Type} {F H e : Q → ℝ} {qs : List Q} {z : EightVector}
    {tr : Survey Q n} (h : Trace F e tr qs z)
    (he : ∀ i ∈ qs, F i = H i) : Trace H e tr qs z := by
  induction h with
  | done => exact .done _
  | @step _ i _ _ _ _ hb _ ih =>
    rw [he i List.mem_cons_self] at hb
    exact .step hb (ih fun j hj => he j (List.mem_cons_of_mem _ hj))

def excess (S : Setting) (T : ℝ) (x : Heat) : Heat :=
  x - ![floorHeat S T,0,0,0,0]

theorem available (hc : Configured S) (hT : 0 < T) :
    Admissible (excess S T x) ↔ x ∈ realizable S T := by
  rw [range_iff hc hT]
  simp [excess,Admissible,Tail,sub_pos]

theorem tilted (hc : Configured S) (hT : 0 < T) (hx : x ∈ realizable S T)
    (hn : 0 ≤ B) (hb : 2*B < scaleAt (excess S T x)) :
    Reach (realizable S T) x B := by
  intro v hv
  obtain ⟨c,hc',hx'⟩ := tilt ((available hc hT).mpr hx) hn hb v hv
  refine ⟨c,hc',(available hc hT).mp ?_⟩
  rw [excess,add_sub_right_comm]
  exact hx'

theorem outside (hc : Configured S) (hT : 0 < T) (B : ℝ) :
    ∃ x ∈ realizable S T, Reach (realizable S T) x B := by
  let a := 2*|B|+|floorHeat S T|+1
  have ha : 0 < a := by unfold a; positivity
  have hf : floorHeat S T < a := by
    unfold a
    linarith only [le_abs_self (floorHeat S T),abs_nonneg B]
  have hx : core a ∈ realizable S T := by
    simpa only [add_zero] using in_lab (v:=0) hc hT ha hf (fun i => by simpa using ha.le)
  refine ⟨_,hx,fun v hv => ⟨a,?_,in_lab hc hT ha hf (fun i => ?_)⟩⟩
  · rw [abs_of_pos ha]
    unfold a
    linarith only [le_abs_self B,abs_nonneg (floorHeat S T)]
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le (hv i)

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.transport
#print axioms Kasumi.Impact.Port.Adaptive.available
#print axioms Kasumi.Impact.Port.Adaptive.tilted
#print axioms Kasumi.Impact.Port.Adaptive.outside
