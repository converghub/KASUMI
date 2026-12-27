import BuriedFVRational
import BuriedFVScaled

/-! Nested rational enclosures on every admissible partition. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord


def mult (n : ℕ) (ε : ℝ) (X : List ℝ) := (X.map (rational n ε)).prod

variable (n : ℕ) {X : List ℝ}

theorem mult_append (ε : ℝ) (X Y : List ℝ) :
    mult n ε (X++Y) = mult n ε X * mult n ε Y := by simp [mult]

theorem mult_cons (ε x : ℝ) (X : List ℝ) :
    mult n ε (x::X) = rational n ε x * mult n ε X := by simp [mult]

structure ProductCage (n : ℕ) (X : List ℝ) : Prop where
  floor : transfer X ≤ mult n 0 X
  left : mult n 0 X ≤ decay X.sum
  right : decay X.sum ≤ mult n 1 X
  top : mult n 1 X ≤ 1

variable (w : Small X)
include w
theorem product_cage : ProductCage n X := by
  induction X with
  | nil =>
    constructor <;> simp [mult,decay,transfer]
  | cons x X ih =>
    have hw := drop_head w
    have hb := ih hw
    have hx := w.nonneg x List.mem_cons_self
    have hu := point w List.mem_cons_self
    have hv : x ≤ 1 := by linarith only [hu]
    have he := rational_bounds n hx
    have hs := normalized n hx hv
    have hh := (transfer_pos hw).le
    have hf := hh.trans hb.floor
    have hp := hf.trans hb.left
    have hq := hp.trans hb.right
    have hd : decay (x+X.sum) = decay x * decay X.sum := by
      rw [decay,decay,decay,←exp_add]
      congr 1
      ring
    constructor <;> simp only [mult_cons,List.sum_cons,hd]
    · exact mul_le_mul (cage n hx hv).1 hb.floor hh hs.1
    · exact mul_le_mul he.1 hb.left hf (exp_pos _).le
    · exact mul_le_mul he.2 hb.right hp ((exp_pos _).le.trans he.2)
    exact (mul_le_of_le_one_left hq hs.2).trans hb.top

theorem product_width : mult n 1 X - mult n 0 X ≤ P X (n+1) := by
  induction X with
  | nil => simp [mult,P]
  | cons x X ih =>
    have hw := drop_head w
    have hb := product_cage n hw
    have hx := w.nonneg x List.mem_cons_self
    have hv : x ≤ 1 := by linarith only [point w (List.mem_cons_self (a := x))]
    have he := rational_bounds n hx
    have hs := normalized n hx hv
    rw [mult_cons,mult_cons,Pcons]
    linarith only [ih hw,(rational_width n hx).2,
      mul_le_of_le_one_right (sub_nonneg.mpr (he.1.trans he.2)) hb.top,
      mul_le_of_le_one_left (sub_nonneg.mpr (hb.left.trans hb.right)) (he.1.trans (he.2.trans hs.2))]

theorem product_nested : mult n 0 X ≤ mult (n+1) 0 X ∧ mult (n+1) 1 X ≤ mult n 1 X := by
  induction X with
  | nil => simp [mult]
  | cons x X ih =>
    have hw := drop_head w
    have hb := product_cage (n+1) hw
    have hx := w.nonneg x List.mem_cons_self
    have hv : x ≤ 1 := by linarith only [point w (List.mem_cons_self (a := x))]
    have hs := (transfer_pos hw).le
    have he := nested n hx hv
    simpa only [mult_cons] using
      And.intro (mul_le_mul he.1 (ih hw).1 (hs.trans (product_cage n hw).floor)
        (normalized (n+1) hx hv).1)
        (mul_le_mul he.2 (ih hw).2 (((hs.trans hb.floor).trans hb.left).trans hb.right)
          ((exp_pos _).le.trans (rational_bounds n hx).2))

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.mult_append
#print axioms Kasumi.BuriedFV.mult_cons
#print axioms Kasumi.BuriedFV.product_cage
#print axioms Kasumi.BuriedFV.product_width
#print axioms Kasumi.BuriedFV.product_nested
