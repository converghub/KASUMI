import BuriedNoise

/-! Recover the latent power sums triangularly from the spatial moments of effective phase pressure. No pressure roots need be estimated. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {d x : ℝ} {n : ℕ}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (T : Train a) (t : ℝ) (k : Fits a d n x)

def powers (points : List ℝ) (n : ℕ) := testSum points (fun x => x^n)
def scan (n : ℕ) := read D b y α T t (pressureGauge 0 (·^n))
def decode (a : Range) (s : ℝ) (raw : ℕ → ℝ) : ℕ → ℝ
  | 0 => raw 0/4
  | m+1 => (raw (m+1)-raw m)/(2*lag a s)-3*decode a s raw m

theorem increments (p : ℝ) (m : ℕ) :
    pressurePoly (m+1) p = pressurePoly m p + (p^(m+1)+3*p^m) := by
  rw [pressurePoly,pow_succ]
  linear_combination pressure_identity m p

theorem zero_power (xs : List ℝ) : powers xs 0 = xs.length := by
  simp only [powers,pow_zero,test_constant,mul_one]

theorem scan_formula (m : ℕ) :
    scan D b y α T t m =
      4*T.points.length + (2*lag a t)*testSum T.points (pressurePoly m) := by
  simp [scan,moment,j]

theorem scan_update (m : ℕ) :
    scan D b y α T t (m+1) - scan D b y α T t m =
      (2*lag a t)*(powers T.points (m+1)+3*powers T.points m) := by
  rw [scan_formula,scan_formula,show pressurePoly (m+1) = _ from funext
    (fun z => increments z m),test_add,test_add,test_scale,powers,powers]
  ring

theorem decoded (m : ℕ) (ht : 0 ≤ t) :
    decode a t (scan D b y α T t) m = powers T.points m := by
  have hv : 0 < lag a t := by unfold lag; have hh := window_pos a; positivity
  induction m with
  | zero =>
    rw [decode,scan_formula,zero_power,show pressurePoly 0 = (fun _ => 0) from rfl,
      test_constant]
    ring
  | succ m ih =>
    rw [decode,ih,scan_update,mul_div_cancel_left₀ _ (by positivity)]
    ring

theorem decode_depends {U V : ℕ → ℝ} (m : ℕ) (he : ∀ k ≤ m, U k = V k) :
    decode a t U m = decode a t V m := by
  induction m with
  | zero => rw [decode,decode,he _ le_rfl]
  | succ m ih => rw [decode,decode,he _ le_rfl,he _ (Nat.le_succ m),ih
      (fun k hk => he k (hk.trans (Nat.le_succ m)))]

end Kasumi.Buried
#print axioms Kasumi.Buried.increments
#print axioms Kasumi.Buried.zero_power
#print axioms Kasumi.Buried.scan_formula
#print axioms Kasumi.Buried.scan_update
#print axioms Kasumi.Buried.decoded
#print axioms Kasumi.Buried.decode_depends
