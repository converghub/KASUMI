import BuriedKernel

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {n : ℕ} {S T : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (t : ℝ)

def Matches (n : ℕ) (S T : Train a) :=
  ∀ k ≤ n, powers S.points k = powers T.points k

variable (hm : Matches n S T)
include hm

theorem match_length : S.points.length = T.points.length := by
  have h := hm 0 (Nat.zero_le _)
  rw [zero_power,zero_power] at h
  exact_mod_cast h

theorem match_scan (j : ℕ) (hj : j ≤ n) :
    scan D b y α S t j = scan D b y α T t j := by
  induction j with
  | zero =>
    rw [scan_formula,scan_formula,match_length hm,show pressurePoly 0 = (fun _ => 0) by rfl,
      test_constant,test_constant,match_length hm]
  | succ k ih =>
    have hl := scan_update D b y α S t k
    have hr := scan_update D b y α T t k
    have hk := Nat.le_of_succ_le hj
    rw [hm _ hj,hm _ hk,ih hk] at hl
    linarith only [hl,hr]

omit hm in
theorem scaling (T : Train a) (m : ℕ) :
    read D b y α T t (pressureGauge i (·^m)) = j i^m*scan D b y α T t m := by
  rw [moment,scan_formula]
  ring

theorem match_affine (hn : 1 ≤ n) (F : ∀ p, Admits a p → ℝ) (c v : ℝ)
    (he : ∀ p (h : Admits a p), F p h = c*p+v) :
    measured S F = measured T F := by
  have hp := hm 1 hn
  rw [transform S F _ he,transform T F _ he,test_add,test_add,test_constant,test_constant,
    test_scale,test_scale,match_length hm]
  simp only [powers,pow_one] at hp
  rw [hp]

end Kasumi.Buried
#print axioms Kasumi.Buried.match_length
#print axioms Kasumi.Buried.match_scan
#print axioms Kasumi.Buried.scaling
#print axioms Kasumi.Buried.match_affine
