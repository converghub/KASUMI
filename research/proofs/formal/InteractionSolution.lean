import InteractionVorticity
import InteractionEntropy
import InteractionMix
import InteractionMachSharp

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open Filter Topology
open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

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
  ∀ (k : Index T) (r t : ℝ) (u : Cross), r^2=1 → t ∈ times a →
    let h := ok T k
    let p := T.points.get k
    let x := r*core a p t
    let F := approach (geometry P) (site ξ k.val) r (BuriedWeak.shock a p) t u
    let W := physical P.D P.B u.2 (inlet h P.α r)
    let Q := physical P.D P.B u.2 (middle h P.α r)
    TracedShock P T ξ k r t u ∧
    Sector P.D P.B u.2 P.α r P.L P.hL h t ∧
    ∀ i, Tendsto (curlAt (eventState P T ξ) i) (F 1) (𝓝 (ShearLift.curl W t x i)) ∧
      Tendsto (curlAt (eventState P T ξ) i) (F (-1)) (𝓝 (ShearLift.curl Q t x i)) ∧
      0 < spin P.D P.B u.2 (inlet h P.α r) t x i ∧
      spin P.D P.B u.2 (inlet h P.α r) t x i < spin P.D P.B u.2 (middle h P.α r) t x i

theorem weak_solution : WeakSolution P T ξ where
  balance _ _ ht hj i m φ B := weak_balance P T ξ i m φ B ht hj
  euler _ _ ht hj B ψ := system_interior P T ξ B ψ ht hj
  entropy _ _ ht hj i _ _ hz hp := interior_entropy i ht hj hp hz
  interfaces k r t u hr ht := physical_interfaces P T ξ k r t u hr ht

theorem vortical_solution (ha : P.α ≠ 0) :
    WeakSolution P T ξ ∧ Vortical P T ξ := by
  refine ⟨weak_solution ..,?_⟩
  intro k r t u hr ht
  have hs := sector (ok T k) ht P.D P.B u.2 P.α r hr P.L P.hL ha
  exact ⟨physical_shock P T ξ k r t u hr ht,hs,fun i =>
    ⟨fore_side P T ξ k r t u i hr ht,rear_side P T ξ k r t u i hr ht,hs.spin_rise i⟩⟩

theorem at_front (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α : ℝ) (ha : α ≠ 0)
    (k : Index T) (r : ℝ) (hr : r^2=1) (ht : t ∈ times a) (i : I)
    {M : ℝ} (hm : 0 ≤ M) :
    ∃ Q : FlowData, ∃ z : ℝ, Q.α=α ∧ Q.L=L ∧ Q.D=r ∧ WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
      TracedShock Q T ξ k r t (0,z) ∧
      speedMach (before (t:=t) (ok T k) Q.D Q.B z Q.α r i) = M ∧
      ∀ j, frontMach r Q.D (T.points.get k) (before (t:=t) (ok T k) Q.D Q.B z Q.α r j) =
        Real.sqrt ((3*T.points.get k+1)/4) := by
  obtain ⟨B,z,hz⟩ := any_phase (ok T k) α r t i hm
  let Q : FlowData := ⟨r,B,α,L,hL⟩
  obtain ⟨hw,hv⟩ := vortical_solution Q T ξ ha
  refine ⟨Q,z,rfl,rfl,rfl,hw,hv,physical_shock Q T ξ k r t (0,z) hr ht,hz,?_⟩
  intro j
  rw [frontMach,normal_mach (ok T k) _ _ _ _ _ hr]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.weak_solution
#print axioms Kasumi.Interaction.vortical_solution
#print axioms Kasumi.Interaction.at_front
