import BuriedFVTuning

/-! Reference-free support bound. Noise is assumed bounded at the level of measured integrals. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

variable {τ r u v eu ev : ℝ}
theorem multiplier_pos (a : Range) (hτ : 0 ≤ τ) (ht : 0 ≤ t) : 0 ≤ factor a τ t :=
  div_nonneg (by positivity) (add_nonneg (window_pos a).le (by positivity))

theorem no_uncertainty (c : Components) (r : ℝ) {F N : ℝ} (hf : 0 < F) (hn : 0 < N) :
    (∀ u v e, signedError F N c r u v e = 0) ↔
      c.shock=c.compression ∧ c.compression=c.space ∧ c.space=c.time := by
  constructor
  · intro he
    have hu : probeCoeff c = 0 :=
      (mul_eq_zero.mp (by simpa [signedError] using he 1 0 0 :
        F*probeCoeff c=0)).resolve_left hf.ne'
    have hv : baseCoeff c = 0 :=
      (mul_eq_zero.mp (by simpa [signedError,meanCoeff,hu] using he 0 1 0 :
        F*baseCoeff c=0)).resolve_left hf.ne'
    have hq : solverCoeff c = 0 :=
      (mul_eq_zero.mp (by simpa [signedError] using he 0 0 1 :
        N*solverCoeff c=0)).resolve_left hn.ne'
    exact ⟨sub_eq_zero.mp hu,sub_eq_zero.mp hv,sub_eq_zero.mp hq⟩
  rintro ⟨hu,hv,hq⟩ u v e
  simp [signedError,probeCoeff,meanCoeff,baseCoeff,solverCoeff,hu,hv,hq]

variable (n : ℕ) (w : Schedule a H) (hτ : 0 ≤ τ)
include w hτ
theorem joint_bound (c : Components)
    (hu : |sample D b y α T τ r-u| ≤ eu) (hv : |meanExcess D b y α T τ-v| ≤ ev) :
    |functional c (exactTerms D α L hL b y T H) -
      functional c (estimator n a T.points.length H τ r u v)| ≤
        worstError (factor a τ H.sum) T.points.length c r eu ev (spreadE n a H) := by
  rw [recover_all D α L hL b y T w hτ r,estimator,linear_error]
  exact worst_bound c (multiplier_pos a hτ (allowed_time w).1)
    (Nat.cast_nonneg _) hu hv (center_bound w n)

theorem tuned_bound (c : Components) {e : ℝ} (he : 0 ≤ e) (hv : |meanExcess D b y α T τ-v| ≤ ev)
    (hu : |sample D b y α T τ (tune c a.hi e ev)-u| ≤ e*penalty a.hi (tune c a.hi e ev)) :
    |functional c (exactTerms D α L hL b y T H) -
      functional c (estimator n a T.points.length H τ (tune c a.hi e ev) u v)| ≤
        factor a τ H.sum*bestCost c a.hi e ev +
        T.points.length*|solverCoeff c| *spreadE n a H := by
  have hf := multiplier_pos a hτ (allowed_time w).1
  apply (joint_bound D α L hL b y T n w hτ c hu hv).trans
  exact (tuned_radius c (a.strong.le.trans a.valid) he
    ((abs_nonneg _).trans hv) 0 hf _ _).1.le

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.multiplier_pos
#print axioms Kasumi.BuriedFV.no_uncertainty
#print axioms Kasumi.BuriedFV.joint_bound
#print axioms Kasumi.BuriedFV.tuned_bound
