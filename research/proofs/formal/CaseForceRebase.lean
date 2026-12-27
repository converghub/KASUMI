import CaseForceIEEE

/-! Compare a stored transfer with the minimum weighted correction required
by a different cell load, leaving every face and coefficient unchanged. -/
noncomputable section
namespace Kasumi.CaseForce.Patch
open Kasumi.PressureWork Kasumi.WallLedger Kasumi.CaseForce.Binary64

variable {V E : Type*} (c : Input V E) (b : V → ℤ) (h : E → ℤ)

def rebase : Input V E :=
  { c with b := b, h := h, u := fun _ => 0, v := fun e => c.v e - c.u e }

theorem same_subtraction :
    difference64 (rebase c b h) = difference64 c := by
  funext e
  simp [difference64,rebase,Binary64.read,sub_div]

theorem same_response_input (r : ℝ) :
    other (rebase c b h) r = other c r := by
  rw [other,other,same_subtraction]
  rfl

variable [Fintype V] [Fintype E] [DecidableEq V] (hw : valid c)

def margin : Prop :=
    centerZ c + |installed c| < 0 ∧ radiusZ c < (centerZ c + |installed c|)^2

def testMargin {n m : ℕ} (d : Input (Fin n) (Fin m)) : Bool :=
  let a := total (fun e => d.l e*(d.v e - pred d e)) + total (fun e => difference d d.z e*d.h e)
  let r := total (fun e => d.h e*d.h e) * total (fun e => d.m e*d.m e)
  let u := a + |total (fun e => d.l e*writeDiff d e)|
  decide (u < 0 ∧ r < u^2)

theorem accept_margin {n m : ℕ} (d : Input (Fin n) (Fin m))
    (ok : testMargin d = true) : margin d := by
  simpa only [testMargin,total_eq,decide_eq_true_eq,margin,centerZ,installed,radiusZ,gram,
    Pi.sub_apply] using ok

theorem below (ok : checks c) (enough : margin c) :
    before c hw < 0 ∧ after c hw < 0 ∧ response c hw (other c 1) < 0 := by
  have hi : (centerZ c:ℝ) + |(installed c:ℝ)| < 0 := by exact_mod_cast enough.1
  have hr : (radiusZ c:ℝ) < ((centerZ c:ℝ) + |(installed c:ℝ)|)^2 := by
    exact_mod_cast enough.2
  have hs : before c hw - (centerZ c:ℝ) < -((centerZ c:ℝ) + |(installed c:ℝ)|) := by
    by_contra! bad
    have u := pow_le_pow_left₀ (neg_nonneg.mpr hi.le) bad 2
    rw [neg_sq] at u
    linarith only [u,hr,force_window c hw ok]
  rw [response_other,offset_Z]
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,abs_nonneg (installed c:ℝ)]
  · linarith only [hs,le_abs_self (installed c:ℝ)]
  · linarith only [hs,neg_le_abs (installed c:ℝ)]

theorem least (ok : checks (rebase c b h)) :
    let d := rebase c b h
    B (model c hw) (exact d hw) = vec b ∧
    ∀ f, B (model c hw) f=vec b →
      (sqN (R (model c hw)) f ≤ sqN (R (model c hw)) (exact d hw) ↔ exact d hw=f) := by
  let d := rebase c b h
  have a := primal d hw ok
  refine ⟨target_load _ a,?_⟩
  intro f fe
  rw [pred_rule] at a
  have u := affine_unique _ _ _ _ _ _ a fe
  have zero : vec d.u = 0 := by ext; simp [d,rebase,vec]
  change sqN (R (model d hw)) (vec d.u-f) ≤
    sqN (R (model d hw)) (vec d.u-target (model d hw)
      (vec d.u-J (model d hw) (vec d.p)) (vec d.h)) ↔
    target (model d hw) (vec d.u-J (model d hw) (vec d.p)) (vec d.h)=f at u
  rw [←pred_rule,zero,zero_sub,zero_sub] at u
  have neg (x : Vec E) : sqN (R (model d hw)) (-x) = sqN (R (model d hw)) x := by
    simp [sq_sum]
  rw [neg,neg] at u
  exact u


/-- A midpoint reversal for the original load and *no* reversal for the
reintegrated load. The same faithful choices are used for both. -/
theorem uniform_negative [DecidableEq E] {i : E} {k : ℕ}
    (offset : OneOffset c i k) (old : Split c hw 1)
    (ok : checks (rebase c b h)) (size : margin (rebase c b h)) :
    let d := rebase c b h
    before d hw < 0 ∧
      ∀ z, (∀ e, Faithful (difference64 c e) (z e)) → response d hw z < 0 := by
  let d := rebase c b h
  obtain ⟨h₀,h₁,h₂⟩ := below d hw ok size
  refine ⟨h₀,fun z hz => ?_⟩
  rcases (only_two c 1 offset old.2.1 old.2.2.1 z).mp hz with rfl | rfl
  · rw [←same_response_input c b h]
    exact h₂
  · exact (response_after d hw).trans_lt h₁

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.same_subtraction
#print axioms Kasumi.CaseForce.Patch.same_response_input
#print axioms Kasumi.CaseForce.Patch.accept_margin
#print axioms Kasumi.CaseForce.Patch.below
#print axioms Kasumi.CaseForce.Patch.least
#print axioms Kasumi.CaseForce.Patch.uniform_negative
