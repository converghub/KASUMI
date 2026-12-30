import ImpactGridBoxReleaseBound

/-!
Projecting either velocity from the paired computation recovers the standalone
binary power exactly, down to the last dyadic endpoint.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable {b : Bool} {a : Jet} {A B : Box}

theorem jet_components (b : Bool) (p : ℕ) (a : Jet) (k n : ℕ) :
    (jet b p a k n).x = powBits b p a.x k n ∧
    (jet b p a k n).y = powBits b p a.y k n := by
  induction k generalizing n with
  | zero => simp [jet,powBits]
  | succ k ih =>
    obtain ⟨hx,hy⟩ := ih (n/2)
    simp only [jet,powBits]
    split_ifs <;> simp [pair,hx,hy]

theorem power_components (p n : ℕ) (A B : Box) :
    (powers p n A B).left = power p n A ∧ (powers p n A B).right = power p n B := by
  simp only [powers,power,(jet_components false p (base false p A.lo B.lo) n n).1,
    (jet_components true p (base true p A.hi B.hi) n n).1,
    (jet_components false p (base false p A.lo B.lo) n n).2,
    (jet_components true p (base true p A.hi B.hi) n n).2]
  exact ⟨rfl,rfl⟩

theorem implicitLoss_width (p : ℕ) (ht : 0 < T) (d : Grid) :
    width (implicitLoss p T d) ≤ (2*d.n:ℚ)*(4/scale p) := by
  obtain ⟨hl,hu⟩ := implicit_range (step_pos ht d)
  refine le_trans (narrow _ _ _) ?_
  rw [width_sub,point_width,zero_add,states,(power_components _ _ _ _).2]
  simpa only [Nat.cast_mul,Nat.cast_ofNat,powAt] using powAt_width p (2*d.n) hl.le hu.le

theorem stoppedLoss_width (p : ℕ) (ht : 0 < T) (d : Grid) (hj : d.j ≤ 32) :
    width (stoppedLoss p T d) ≤ (2*d.n:ℚ)*(4/scale p) := by
  obtain ⟨hl,hu⟩ := stopped_bounds p d.j (step_pos ht d)
  rw [stoppedLoss]
  split
  · rw [point_width]
    positivity
  refine le_trans (narrow _ _ _) ?_
  rw [width_sub,point_width,zero_add,states,(power_components _ _ _ _).1]
  have he : width (stoppedBase p d.j (step T d)) = 0 := by
    simp only [stoppedBase,correction,if_pos hj,add,point,width,sub_self]
  have ha := power_width p (2*d.n) (stopped_holds p d.j (step_pos ht d)) hl hu
  simpa only [he,zero_add,Nat.cast_mul,Nat.cast_ofNat] using ha

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.jet_components
#print axioms Kasumi.Impact.Port.GridBox.power_components
#print axioms Kasumi.Impact.Port.GridBox.implicitLoss_width
#print axioms Kasumi.Impact.Port.GridBox.stoppedLoss_width
