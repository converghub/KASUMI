import LargeLowerTicks

/-! Exact integer interpolation of the anchored interval estimates. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Cert
variable {w : ℕ} (L B X : ℕ → ℕ) (R S D : ℕ)

def mapGuide (L B : ℕ → ℕ) (S : ℕ) : Guide := ⟨L,interp S B⟩

def reach (L B : ℕ → ℕ) (R w r : ℕ) : ℕ → ℕ
  | 0 => min r (w-r)*R
  | k+1 => min (reach L B R w r k)
      (min (B k + delta r (L k)*R) (B k + delta r (w-L k)*R))

def fee (L B X : ℕ → ℕ) (R w x k : ℕ) :=
  let i := x/w
  let r := x%w
  ((w-r)*X i + r*X (i+1))*R + delta (X i) (X (i+1))*reach L B R w r k

theorem reach_eq (w r k : ℕ) :
    (mapGuide L B S).budget (R/S:ℝ) w r k = (reach L B R w r k:ℝ)/S := by
  induction k with
  | zero => simp only [Guide.budget,reach,Nat.cast_mul,mul_div_assoc]
  | succ k ih =>
    rw [Guide.budget,ih]
    simp only [reach,mapGuide,interp,Nat.cast_min,Nat.cast_add,Nat.cast_mul,
      ← mul_div_assoc,← add_div,min_div_div_right (Nat.cast_nonneg S)]

theorem fee_eq [NeZero w] (x k : ℕ) :
    (mapGuide L B S).limit (R/S:ℝ) k (interp D X) w x = (fee L B X R w x k:ℝ)/(D*S) := by
  have hr := (Nat.mod_lt x (NeZero.pos w)).le
  rw [Guide.limit,reach_eq]
  simp only [fee,Window.start,interp,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr,
    delta_cast,← sub_div,abs_div,Nat.abs_cast]
  ring

end Cert

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.fee_eq
