import ExtraLowerPlate

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {m s : ℕ}


/-- A unit slope on one period, zero before that and constant thereafter. -/
def ramp (w s x : ℕ) := min w (x-s)

theorem climb (w s x : ℕ) :
    (ramp w s (x+1) : ℝ) = ramp w s x +
      if s ≤ x ∧ x < s+w then (1:ℝ) else 0 := by
  unfold ramp
  split <;> norm_cast <;> omega

def shifted (f : Fin w → ℝ) (s : ℕ) (i : Fin w) := f (s+i)

omit [NeZero h] in
theorem shift_sum (f : Fin w → ℝ) (s : ℕ) :
    ∑ i, shifted f s i = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addLeft (s:Fin w)) f

def fringe (f : Fin w → ℝ) (s x : ℕ) :=
  prior (shifted f s) (ramp w s x)

omit [NeZero h] in
theorem fringe_step (f : Fin w → ℝ) (s x : ℕ) :
    fringe f s (x+1)-fringe f s x =
      (if s ≤ x ∧ x < s+w then (1:ℝ) else 0)*f x := by
  unfold fringe
  split
  · rename_i h
    rw [show ramp w s (x+1) = ramp w s x + 1 by unfold ramp; omega]
    have hx : ramp w s x = x-s := by unfold ramp; omega
    rw [prior,prior,sum_range_succ,add_sub_cancel_left,shifted,← Nat.cast_add,hx,
      Nat.add_sub_of_le h.1,one_mul]
  rw [show ramp w s (x+1) = ramp w s x by unfold ramp; omega,sub_self,zero_mul]

omit [NeZero h] in
theorem plateau (f : Fin w → ℝ) (hs : s+w ≤ m) :
    (∑ x ∈ range m, (ramp w s (x+1):ℝ)*f x) =
      ∑ i : Fin w, ((m-w-s:ℕ)+i.val+1:ℝ)*f ((m-w:ℕ)+i) := by
  let g (x : ℕ) := ((x+1-s:ℕ):ℝ)*f x
  let d (x : ℕ) := ((x+1-s-w:ℕ):ℝ)*f x
  have hw : (w : Fin w) = 0 := by ext; simp
  have he (x : ℕ) : (ramp w s (x+1):ℝ)*f x = g x-d x := by
    unfold g d
    rw [← sub_mul,← Nat.cast_sub (by omega)]
    congr 2
    unfold ramp
    omega
  have hd : ∑ i ∈ range m, d i = ∑ i ∈ range (m-w), g i := by
    conv_lhs => rw [show m = w+(m-w) by omega,sum_range_add]
    have h0 : ∑ i ∈ range w, d i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have ht := mem_range.mp hi
      simp [d,show i+1-s-w=0 by omega]
    rw [h0,zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp [d,g,show w+i+1-s-w=i+1-s by omega,hw]
  simp_rw [he]
  rw [sum_sub_distrib,hd]
  conv_lhs => lhs; rw [show m = m-w+w by omega,sum_range_add]
  rw [add_sub_cancel_left,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  unfold g
  rw [show m-w+i.val+1-s=m-w-s+i.val+1 by omega]
  simp only [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.plateau
#print axioms Kasumi.Grid.Deep.Tide.fringe_step
