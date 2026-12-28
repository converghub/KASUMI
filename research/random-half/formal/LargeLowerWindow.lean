import LargeLowerCharge

/-! A linear taper on the cyclic coordinate. Subtracting a suitable
antiderivative of the zero-mean flux closes every translated period. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Window
variable {w : ℕ} [NeZero w]

def start (d : ℕ → ℝ) (w k r : ℕ) :=
  (w-(r:ℝ))*d k+r*d (k+1)

def point (d : ℕ → ℝ) (w x : ℕ) := start d w (x/w) (x%w+1)

def mesh (d : ℕ → ℝ) (w k r : ℕ) :=
  (2*(w:ℝ)^2*(∑ j ∈ range k, d j) + (w*(w+1:ℝ)+r*(2*(w:ℝ)-r-1))*d k +
    r*(r+1:ℝ)*d (k+1))/2

def primitive (d : ℕ → ℝ) (w x : ℕ) := mesh d w (x/w) (x%w)

def prior (f : Fin w → ℝ) (r : ℕ) := ∑ i ∈ range r, f i
def flow (d : ℕ → ℝ) (f : Fin w → ℝ) (k r : ℕ) :=
  start d w k r * f r + (d k-d (k+1))*prior f r

def lift (d : ℕ → ℝ) (f : Fin w → ℝ) (x : ℕ) := flow d f (x/w) (x%w)
def height (d : ℕ → ℝ) (w x : ℕ) :=
  let k := x/w
  let r := x%w
  start d w k r + |d k-d (k+1)| * (min r (w-r):ℕ)

theorem cycle (w : ℕ) [NeZero w] (F : ℕ → ℕ → ℝ) (he : ∀ k, F k w = F (k+1) 0)
    (x : ℕ) : F ((x+1)/w) ((x+1)%w) = F (x/w) (x%w+1) := by
  have h := Nat.mod_lt x (NeZero.pos w)
  have ht := Nat.mod_add_div x w
  have hv : x+1 = (x%w+1)+w*(x/w) := by omega
  rw [hv,Nat.add_mul_div_left _ _ (NeZero.pos w),Nat.add_mul_mod_self_left]
  rcases (show x%w+1 ≤ w by omega).eq_or_lt with hw|hw
  · rw [hw,Nat.div_self (NeZero.pos w),Nat.mod_self,add_comm,he]
  rw [Nat.div_eq_of_lt hw,Nat.mod_eq_of_lt hw,zero_add]

theorem primitive_diff (d : ℕ → ℝ) (x : ℕ) :
    primitive d w (x+1)-primitive d w x = point d w x := by
  have he (k : ℕ) : mesh d w k w = mesh d w (k+1) 0 := by
    unfold mesh
    rw [sum_range_succ]
    push_cast
    ring
  unfold primitive point
  rw [cycle w _ he]
  unfold mesh start
  push_cast
  ring

theorem prior_full (f : Fin w → ℝ) : prior f w = ∑ i, f i := by
  have h := Fin.sum_univ_eq_sum_range (fun i : ℕ => f i) w
  simpa only [prior,Fin.cast_val_eq_self] using h.symm

theorem lift_diff (d : ℕ → ℝ) (f : Fin w → ℝ) (hf : ∑ i, f i = 0) (x : ℕ) :
    lift d f (x+1) - lift d f x = point d w x*(f ((x:Fin w)+1)-f x) := by
  have h0 : (w : Fin w) = 0 := by ext; simp
  have he (k : ℕ) : flow d f k w = flow d f (k+1) 0 := by
    unfold flow
    rw [prior_full,hf,h0]
    simp [start,prior]
  have hx : ((x%w:ℕ) : Fin w) = x := by ext; simp
  unfold lift point
  rw [cycle w _ he]
  unfold flow start prior
  rw [sum_range_succ]
  push_cast
  rw [hx]
  ring

omit [NeZero w] in
theorem primitive_zero {d : ℕ → ℝ} (h : d 0=0) : primitive d w 0 = 0 := by
  simp [primitive,mesh,h]

theorem lift_zero {d : ℕ → ℝ} (h : d 0=0) (f : Fin w → ℝ) : lift d f 0 = 0 := by
  simp [lift,flow,start,prior,h]

theorem prior_bound (f : Fin w → ℝ) (hf : ∑ i, f i = 0) {R : ℝ} (hb : ∀ i, |f i| ≤ R)
    (r : ℕ) (hr : r ≤ w) : |prior f r| ≤ (min r (w-r) : ℕ)*R := by
  have ht (U : Finset ℕ) : |∑ i ∈ U, f (i:ℕ)| ≤ (U.card:ℝ)*R :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ _ => hb _)).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
  rcases le_total r (w-r) with h|h
  · rw [min_eq_left h]
    simpa only [card_range] using ht (range r)
  have hu : prior f r + (∑ i ∈ Ico r w, f (i:ℕ)) = 0 :=
    (sum_range_add_sum_Ico _ hr).trans ((prior_full f).trans hf)
  rw [min_eq_right h,eq_neg_of_add_eq_zero_left hu,abs_neg]
  simpa only [Nat.card_Ico] using ht (Ico r w)

omit [NeZero w] in
theorem start_nonneg {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) {r k : ℕ} (hr : r ≤ w) :
    0 ≤ start d w k r := by
  unfold start
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) (hd _))
    (mul_nonneg (Nat.cast_nonneg _) (hd _))

theorem point_nonneg {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (x : ℕ) :
    0 ≤ point d w x :=
  start_nonneg hd (Nat.mod_lt x (NeZero.pos w))

theorem lift_bound {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (f : Fin w → ℝ)
    (hf : ∑ i, f i = 0) {R : ℝ} (hb : ∀ i, |f i| ≤ R) (x : ℕ) :
    |lift d f x| ≤ height d w x * R := by
  have hr := Nat.mod_lt x (NeZero.pos w)
  unfold lift flow height
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (start_nonneg hd hr.le),add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb _) (start_nonneg hd hr.le))
    (mul_le_mul_of_nonneg_left (prior_bound f hf hb _ hr.le) (abs_nonneg _))

theorem primitive_nonneg {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (h0 : d 0 = 0) (x : ℕ) :
    0 ≤ primitive d w x := by
  induction x with
  | zero => rw [primitive_zero h0]
  | succ x ih =>
    exact ih.trans (sub_nonneg.mp ((point_nonneg hd x).trans_eq (primitive_diff d x).symm))

theorem lift_end {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (f : Fin w → ℝ)
    (hf : ∑ i, f i = 0) {R : ℝ} (hb : ∀ i, |f i| ≤ R) {x : ℕ} (hx : height d w x=0) :
    lift d f x = 0 := by
  have h := lift_bound hd f hf hb x
  rw [hx,zero_mul] at h
  exact abs_nonpos_iff.mp h

end Window

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Window.primitive_diff
#print axioms Kasumi.Grid.Large.Window.lift_diff
#print axioms Kasumi.Grid.Large.Window.lift_bound
