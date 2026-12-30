import ImpactSurveyTarget

/-! A separate forward experiment. Its formula uses the port and the finite iteration, with no heat allocations, comparison against a reference solution or inversion. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}


def kinetic (e : Legal z) := amount e * (z.drift:ℝ)^2

def forwardIncrements (T U C ν k : ℝ) (d : Grid) :=
  let h := meshStep T d.n
  let θ := (1+h*(h/(1+h))^d.j)/(1+h)
  U*(1-θ^(2*d.n)) - U*cut h*(1-Real.exp (-2*T)) -
    C/(12*(d.m:ℝ)^2)*T*(2*ν-k*(T+h)/2)

theorem kinetic_id : (amp e)^2 = kinetic e := by
  rw [amp,mul_pow,Real.sq_sqrt (amount_pos e).le,kinetic]

theorem closed_output (d : Grid) :
    output e d = forwardIncrements z.duration (kinetic e) (load e) z.nu z.stiffness d := by
  have hh : 0 < meshStep z.duration d.n :=
    div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps)
  rw [output,series,numerical,increment_eq _ _ _ (feasible (amp_pos e) hh d.j d.n),
    total_port _ _ _ _ hh d.n,last_step d.steps,release,square_decay,
    approx,Relax.stopped,mul_pow,kinetic_id]
  simp only [forwardIncrements,Relax.factor,eps,Relax.fraction,bias,lag,mesh,
    Nat.mul_comm 2 d.n,pow_mul]
  ring

def Consistent (x : Fin 8 → ℝ) : Prop :=
  (∀ i : Fin 5, 0 < x (Fin.castLE (by decide) i)) ∧
  7*x 2 ≤ 2*x 3 ∧ x 3 < 7*x 2 ∧
  x 5 < 0 ∧ 0 < x 6 ∧ x 7 < 0

theorem signs (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (d : Grid) :
    Consistent (book e q d) := by
  have ha := all_pos e hq
  have hr := ratio_range e q
  rw [as_eight e hq]
  obtain ⟨hx,hy,hz,_⟩ := signed_lift d.layers d.steps (show 0 < meshStep z.duration d.n from
    div_pos (duration_pos e) (Nat.cast_pos.mpr d.steps)) (ha 1) (ha 2) (ha 3) hr.2.le d.j
  refine ⟨?_,hr.1,hr.2,hx,hy,hz⟩
  intro i
  fin_cases i
  · exact ha 0
  · exact ha 1
  · exact ha 2
  · exact ha 3
  exact ha 4

theorem filters {x lo hi : Fin 8 → ℝ} (hx : Consistent x) (hl : ∀ i, lo i ≤ x i)
    (hu : ∀ i, x i ≤ hi i) :
    (∀ i : Fin 5, 0 < hi (Fin.castLE (by decide) i)) ∧
    7*lo 2 ≤ 2*hi 3 ∧ lo 3 < 7*hi 2 ∧
    lo 5 < 0 ∧ 0 < hi 6 ∧ lo 7 < 0 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hx
  refine ⟨fun i => (ha i).trans_le (hu _),?_,?_,(hl _).trans_lt hd,he.trans_le (hu _),
    (hl _).trans_lt hf⟩
  · linarith only [hl 2,hu 3,hb]
  linarith only [hl 3,hu 2,hc]

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.kinetic_id
#print axioms Kasumi.Impact.Port.SurveyApp.closed_output
#print axioms Kasumi.Impact.Port.SurveyApp.signs
#print axioms Kasumi.Impact.Port.SurveyApp.filters
