import MomentCompact

/-! A moving threshold probe whose N-th derivative need not exist at the threshold. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def hinge (s : ℝ) (m : ℕ) (p : ℝ) := (max (s-p) 0)^m
def threshold (s : ℝ) (m : ℕ) : Jet :=
  fun i p => (m.choose i:ℝ)*hinge s (m-i) p

variable {s : ℝ}
theorem hinge_left (hx : x≤s) : hinge s n x=(s-x)^n := by
  rw [hinge,max_eq_left (sub_nonneg.mpr hx)]

theorem hinge_right (hx : s≤x) (hn : 0<n) : hinge s n x=0 := by
  rw [hinge,max_eq_right (sub_nonpos.mpr hx),zero_pow hn.ne']

theorem hinge_smooth (s x : ℝ) (hn : 2≤n) :
    HasDerivAt (hinge s n) (-n*hinge s (n-1) x) x := by
  have hp := (hasDerivAt_id' x).const_sub s |>.pow n
  rcases lt_trichotomy x s with h|rfl|h
  · rw [hinge_left h.le,neg_mul,←mul_neg_one]
    exact hp.congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds h] with t ht
      exact hinge_left ht.le)
  · rw [hinge_right le_rfl (by omega),mul_zero]
    have he : HasDerivAt (fun t => (x-t)^n) 0 x := by
      simpa only [sub_self,zero_pow (by omega : n-1≠0),mul_zero,zero_mul] using hp
    rw [←hasDerivWithinAt_univ,←Iic_union_Ici (a:=x)]
    exact (he.hasDerivWithinAt.congr (fun _ hz => hinge_left hz) (hinge_left le_rfl)).union
      ((hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr
        (fun _ hz => hinge_right hz (by omega)) (hinge_right le_rfl (by omega)))
  rw [hinge_right h.le (by omega),mul_zero]
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds h] with t ht
    exact hinge_right ht.le (by omega))

theorem threshold_smooth (a : Range) (s : ℝ) (N : ℕ) :
    Smooth a N (threshold s N) := by
  constructor
  · intro i _
    unfold threshold hinge
    fun_prop
  intro i hi x _
  have hd := (hinge_smooth s x (n:=N-i) (by omega)).const_mul (N.choose i:ℝ)
  have hb := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq N i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add_one] at hb
  unfold threshold
  rw [←Nat.sub_sub]
  convert hd using 1
  linear_combination -hinge s (N-i-1) x*hb

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.hinge_left
#print axioms Kasumi.Buried.Moment.hinge_right
#print axioms Kasumi.Buried.Moment.hinge_smooth
#print axioms Kasumi.Buried.Moment.threshold_smooth
