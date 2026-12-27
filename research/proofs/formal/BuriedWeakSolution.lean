import BuriedWeakBalanceSum

/-! Simultaneous weak equations, entropy inequality and genuine one-sided limits. The marked upstream laboratory Mach may be any nonnegative real number. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

structure WeakSolution : Prop where
  balance : ∀ (t₀ t₁ : ℝ), t₀ ≤ t₁ → Icc t₀ t₁ ⊆ times a →
    ∀ i m φ B, tested P T ξ i m φ B t₀ t₁ + stock P T ξ i m φ B t₀ +
        pulses P i m φ B T ξ t₀ t₁ =
      stock P T ξ i m φ B t₁ + throughEnds P i m φ B T ξ t₀ t₁ +
        sides P T ξ i m φ B t₀ t₁
  euler : ∀ (t₀ t₁ : ℝ), t₀ ≤ t₁ → Icc t₀ t₁ ⊆ times a →
    ∀ B ψ, (∀ i j, ZeroTrace P T ξ (ψ i j) B t₀ t₁) → system P T ξ B ψ t₀ t₁ = 0
  entropy : ∀ (t₀ t₁ : ℝ), t₀ ≤ t₁ → Icc t₀ t₁ ⊆ times a →
    ∀ i φ B, ZeroTrace P T ξ φ B t₀ t₁ → PositiveOn P T ξ φ B t₀ t₁ →
      transported4 P T ξ i .entropy φ B t₀ t₁ ≤ 0
  interfaces : ∀ k r t u, r^2=1 → t ∈ times a → Interfaces P T ξ k r t u

def Vortical :=
  ∀ k r t u, r^2=1 → t ∈ times a → ∀ i, Amplified P T ξ k r t u i

theorem weak_solution (hc : Continuous P.b) : WeakSolution P T ξ where
  balance _ _ ht hj i m φ B := weak_balance T ξ i m φ B hc ht hj
  euler _ _ ht hj B ψ := system_interior T ξ B ψ hc ht hj
  entropy _ _ ht hj i _ _ hz hp := interior_entropy i ht hj hp hc hz
  interfaces k r t u hr ht := physical_interfaces P T ξ k r t u hc hr ht

theorem vortical_solution (hc : ContDiff ℝ 1 P.b) (ha : P.α ≠ 0) :
    WeakSolution P T ξ ∧ Vortical P T ξ :=
  ⟨weak_solution P T ξ hc.continuous,
    fun k r t u hr ht i => vortex_shock P T ξ k r t u hc ha hr ht i⟩

theorem all_lab_mach (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α β : ℝ) (ha : α ≠ 0)
    (k : Index T) (r : ℝ) (hr : r^2=1) (ht : t ∈ times a) (u : Cross)
    {M : ℝ} (hm : 0 ≤ M) :
    let Q := marked T k r t L hL α β M u.2
    WeakSolution Q T ξ ∧ Vortical Q T ξ ∧ TracedShock Q T ξ k r t u ∧
      ∀ i, FrontHeat.mach (g L hL i) (incoming Q T k r t u i) = M ∧
        normalMach (g L hL i) (normalIn Q.D r (T.points.get k)) (incoming Q T k r t u i) =
          Real.sqrt ((3*T.points.get k+1)/4) := by
  let Q := marked T k r t L hL α β M u.2
  have hc : ContDiff ℝ 1 Q.b := marked_C1 ..
  have hv := vortical_solution Q T ξ hc ha
  exact ⟨hv.1,hv.2,physical_shock Q T ξ k r t u hc.continuous hr ht,
    fun i => ⟨lab_Mach T k r t L hL α β M _ hm _ i,relative_Mach Q T k r t u hr i⟩⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.weak_solution
#print axioms Kasumi.BuriedWeak.vortical_solution
#print axioms Kasumi.BuriedWeak.all_lab_mach
