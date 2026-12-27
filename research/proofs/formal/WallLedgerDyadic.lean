import WallLedgerStages

/-! Reexpress Q48 velocities and all decoded stage values on a finer
common lattice. For binary32 choose unit 2^-149 and ratio 2^101.
The arithmetic rules producing dp and added from the snapshot are outside
this algebraic result; any integer vectors for them are admitted. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {I V E : Type*}

def widen (r : ℤ) (x : I → ℤ) := fun i => r*x i

theorem widened (s : ℝ) (r : ℤ) (x : I → ℤ) :
    unpack s (widen r x) = unpack (s*r) x := by
  funext i
  simp [widen,unpack,mul_assoc]

theorem unpack_add (s : ℝ) (x y : I → ℤ) :
    unpack s (x+y) = unpack s x + unpack s y := by
  funext i
  simp [unpack,mul_add]

theorem unpack_sub (s : ℝ) (x y : I → ℤ) :
    unpack s (x-y) = unpack s x - unpack s y := by
  funext i
  simp [unpack,mul_sub]

variable (m : Incidence V E) [Fintype E] (s : ℝ) (r : ℤ) (w : Trace V E)

def stepStats (x y : E → ℤ) :=
  let a := unpack s x
  let b := unpack s y
  sqN (R (grid m)) b = s^2 * (gram y y : ℝ) ∧
  work (grid m) a b = s^2 * (↑(gram y y - gram x x : ℤ) : ℝ) / 2 ∧
  sqN (R (grid m)) (b-a) = s^2 * (gram (y-x) (y-x) : ℝ)

theorem exact_stats (x y : E → ℤ) : stepStats m s x y := by
  dsimp only [stepStats,work]
  rw [←unpack_sub,unpack_norm,unpack_norm,unpack_norm,Int.cast_sub,mul_sub]
  exact ⟨rfl,rfl,rfl⟩

/-- This polynomial is accumulated by exponent bucket, including the
zero, subnormal and cancellation cases. -/
theorem bin_equation (u p q : ℤ) :
    (u+p-q)^2 = u*u + p*p + q*q - 2*p*q + 2*u*p - 2*u*q := by ring

def StageFacts (a : V → ℤ) (dp added : E → ℤ) : Prop :=
  let u := widen r w.u
  let v := widen r w.v
  let c₀ := step m u a
  let c₁ := u+dp
  let c₂ := added
  unpack s u = unpack (s*r) w.u ∧
  unpack s v = unpack (s*r) w.v ∧
  unpack s c₀ = corrected (grid m) (unpack (s*r) w.u) (unpack s a) ∧
  unpack s c₁ = unpack (s*r) w.u + unpack s dp ∧
  stepStats m s u c₀ ∧ stepStats m s c₀ c₁ ∧
  stepStats m s c₁ c₂ ∧ stepStats m s c₂ v ∧ stepStats m s c₀ v

theorem exact_stages (a : V → ℤ) (dp added : E → ℤ) :
    StageFacts m s r w a dp added := by
  dsimp only [StageFacts]
  refine ⟨widened ..,widened ..,?_,?_,exact_stats ..,exact_stats ..,
    exact_stats ..,exact_stats ..,exact_stats ..⟩
  · rw [unpack_step,widened]
  rw [unpack_add,widened]

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.widened
#print axioms Kasumi.WallLedger.unpack_add
#print axioms Kasumi.WallLedger.unpack_sub
#print axioms Kasumi.WallLedger.exact_stats
#print axioms Kasumi.WallLedger.bin_equation
#print axioms Kasumi.WallLedger.exact_stages
