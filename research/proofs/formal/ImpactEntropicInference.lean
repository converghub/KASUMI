import ImpactEntropicProbe
import ImpactEntropicExtreme

/-! Give an estimator the shot, receiver, solid, controls, masked
capture, all six tested production functionals, all four nonshock
heating functionals and the chosen incident test. Equal data force
equal estimates, including for nonlinear estimators. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo

structure Datum where
  shot : Shot
  setup : Setup
  liquid : Fluid
  solid : Solid.Material
  depth : ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  capture : Capture
  production : (Bool → Scalar) → Fin 6 → ℝ
  otherHeat : (Bool → Scalar) → (i : Fin 5) → i ≠ 0 → ℝ
  test : Bool → Scalar

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {d : Setup} {δ N K : ℝ}

def data (o : Shot) (d : Setup) (u : Window S) : Datum :=
  ⟨o,d,S.liquid,S.solid,S.depth,S.f,S.g,record d u,Solution.production d u,
    fun ψ i _ => Solution.heating d u ψ i,early u⟩

def covers (K y H : ℝ) := y ≤ K*H ∧ H ≤ K*y

def good (Q : Datum → ℝ) (K : ℝ) (o : Shot) (d : Setup) (u : Window S) :=
  covers K (Q (data o d u)) (Solution.heating d u (early u) 0)

theorem data_equal (q : Aligned d o a b u v) (h : Hidden d u v)
    (hr : record d u = record d v) : data o d u = data o d v := by
  have e : (fun ψ (i : Fin 5) (_ : i ≠ 0) => Solution.heating d u ψ i) =
      (fun ψ (i : Fin 5) (_ : i ≠ 0) => Solution.heating d v ψ i) := by
    funext ψ i hi
    exact h.four ψ i hi
  rw [data,data,q.liquid,q.solid,q.depth,q.signal,q.rest,hr,h.all_entries,e,early_same q.shared]

theorem no_common_estimate (q : Aligned d o a b u v) (h : Hidden d u v)
    (hr : record d u = record d v) (hk : 1 ≤ K) (hs : Split o a b δ N (K^2)) :
    ∀ Q : Datum → ℝ, ¬ (good Q K o d u ∧ good Q K o d v) := by
  intro Q hc
  have he := hc.1.1
  have hf := hc.2.2
  rw [data_equal q h hr] at he
  rw [←early_same q.shared] at hf
  exact (not_le.mpr (early_ratio q hs.heat).2) (by
    rw [sq,mul_assoc]
    exact hf.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans hk)))

theorem exposed_signal (q : Aligned d o a b u v) (hs : Split o a b δ N (K^2)) :
    (∀ j, ContDiff ℝ 1 (early u j)) ∧ Joined (early u) ∧ OuterZero u (early u) ∧
    OuterZero v (early u) ∧ (∀ j z, 0 ≤ early u j z) ∧
    0 < Solution.heating d u (early u) 0 ∧
    K^2 * Solution.heating d u (early u) 0 < Solution.heating d v (early u) 0 :=
  ⟨early_smooth u,early_joined u,early_zero u,(q.shared.test _).mp (early_zero u),
    early_nonneg u,early_ratio q hs.heat⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.data_equal
#print axioms Kasumi.Impact.Entropic.no_common_estimate
#print axioms Kasumi.Impact.Entropic.exposed_signal
