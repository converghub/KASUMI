import InteractionResult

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

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {U M r : ℝ}

/-- Choose the front-relative incident Mach and one phase's laboratory
Mach independently, then certify every compatible observation of that train. -/
theorem independent_mach_certificate (hU : 1 < U) (hm : 0 ≤ M) (hr : r^2=1)
    (t : Instant (machRange hU)) (i : I) (ξ : ℝ) (N : ℕ) (hN : 0 < N)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (α : ℝ) (ha : α ≠ 0)
    (W : Aperture (machRange hU) Ω) :
    let T := repeatFront hU N
    T.points.length=N ∧
    ∃ Q : FlowData, ∃ z : ℝ, Q.α=α ∧ Q.L=L ∧ Q.D=r ∧ WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
      (∀ k : Index T, TracedShock Q T ξ k r t (0,z) ∧
        speedMach (before (t:=t) (ok T k) Q.D Q.B z Q.α r i) = M ∧
        ∀ j, frontMach r Q.D (T.points.get k) (before (t:=t) (ok T k) Q.D Q.B z Q.α r j) = U) ∧
      ∀ (Φ : Advance) (H : List ℝ), Schedule (machRange hU) 0 H →
        Fan.positive (resultT (machRange hU) Q.α Φ H) →
        ∀ (s : Instant (machRange hU)) (ε η : ℝ) (v : Channels), 0 ≤ ε → 0 ≤ η →
          canRead W s Q T ξ ε η v →
          Certificate Q ξ z Φ T H (scannedEstimate W s Q Φ H N ε η v) (scannedRadius W s H N ε η v) ∧
          scannedRadius W s H N ε η v ≤ threshold W H N ε η := by
  obtain ⟨hn,Q,z,hq,hqL,hqD,hw,hv,hf⟩ := all_mach hU ξ N L hL α ha r hr t.property i hm
  refine ⟨hn,Q,z,hq,hqL,hqD,hw,hv,hf,?_⟩
  intro Φ H hs hp s ε η v he hh hm
  have hqα : Q.α ≠ 0 := by rwa [hq]
  obtain ⟨_,_,_,hc,h₁,h₂,_⟩ := three_phase_result W s Q ξ z Φ (repeatFront hU N) hs hqα hp
    hn he hh hm hN
  exact ⟨hc,h₁.trans h₂⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.independent_mach_certificate
