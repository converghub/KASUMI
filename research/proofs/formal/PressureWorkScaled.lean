import PressureWorkDensity
import PressureWorkColors
import PressureWorkReaction

/-! Pass from a scaled integer row identity to an exactly balanced certificate in real arithmetic. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

def saved (f : Vec E) (a : Vec V) (L : ℝ) : Vec V :=
  fun i => L*B g f i-a i

def productError (a : Vec V) (L : ℝ) : Vec V := fun i => a i - L*S g p i
def moved (H : Vec E) (m L : ℝ) := (1/(m*L)) • H
def areaTerm (i : V) (Q : ℝ) := if 0 < g.s i then Q else 0

variable {a : Vec V} {f H : Vec E} {L m Q η δ : ℝ}

omit [Fintype V] in
theorem scaled_balance (i : V) :
    saved g f a L i - L*balance g p f i = -productError g p a L i := by
  rw [saved,balance,Pi.sub_apply,productError]
  ring

omit [Fintype V] in
theorem row_tolerance (h6 : ∀ i, degree g i ≤ 6)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hd : ∀ e, |defect g u p f e| ≤ δ)
    (he : ∀ i, |productError g p a L i| ≤ η) (i : V) :
    |saved g f a L i - L*residual g u p i| ≤ η+6*L*δ := by
  rw [pressure_residual g u p f,Pi.sub_apply,mul_sub,←sub_add,scaled_balance]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_neg]; exact he i
  rw [abs_mul,abs_of_pos hL]
  linarith only [mul_le_mul_of_nonneg_left (six g h6 hδ hd i) hL.le]

omit [Fintype V] in
theorem moved_row (hm : 0 < m) (hL : 0 < L) (i : V) :
    (m*L)*B g (moved H m L) i = B g H i := by
  rw [moved,map_smul,Pi.smul_apply,smul_eq_mul,←mul_assoc,mul_one_div,
    div_self (mul_pos hm hL).ne',one_mul]

def remainder (a : Vec V) (L Q : ℝ) :=
  fun i => productError g p a L i - areaTerm g i Q
def adjust (a : Vec V) (L Q : ℝ) := absorb g (fun i => remainder g p a L Q i/L)
def Checks (f H : Vec E) (a : Vec V) (m L Q : ℝ) :=
  ∀ i, B g H i=m*(saved g f a L i+areaTerm g i Q)

omit [Fintype V] [Fintype E] in
theorem adjust_ok (ha : CanAbsorb g a) :
    S g (adjust g p a L Q) = fun i => remainder g p a L Q i/L := by
  apply (absorb_iff ..).mp
  intro i hi
  simp [remainder,productError,mem_S,areaTerm,hi,ha i hi]

omit [Fintype V] in
theorem integer_valid (hm : 0 < m) (hL : 0 < L) (ha : CanAbsorb g a)
    (ht : Checks g f H a m L Q) :
    Valid g p f (moved H m L) (adjust g p a L Q) := by
  rw [Valid,adjust_ok g p ha]
  funext i
  rw [Pi.add_apply,remainder]
  have hB := moved_row (H:=H) g hm hL i
  rw [ht i,mul_assoc] at hB
  have hh := mul_left_cancel₀ hm.ne' hB
  apply mul_left_cancel₀ hL.ne'
  rw [mul_add,hh,mul_div_cancel₀ _ hL.ne']
  linarith only [scaled_balance (a:=a) (f:=f) (L:=L) g p i]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.scaled_balance
#print axioms Kasumi.PressureWork.row_tolerance
#print axioms Kasumi.PressureWork.moved_row
#print axioms Kasumi.PressureWork.adjust_ok
#print axioms Kasumi.PressureWork.integer_valid
