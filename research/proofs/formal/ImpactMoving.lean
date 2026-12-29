import ImpactMovingFlux
import ImpactMovingRecover

/-! Galilean covariance for a spatial atlas of multiphase fields. A
common translation can prescribe one laboratory velocity while retaining
the original normal Mach, caloric readings and sharp thermal budget.
The probes and control walls move with the frame. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Control

variable {I : Type} [Fintype I] {p : Flow.Mesh I} {J : Flow.Loads I} {A : Set X}

theorem covariance (c : Vec) (hp : Spatial p) (hc : Flow.SmoothFlux p)
    (h : Flow.CoupledLaw p J A) (hm : Flow.MeasurableHeat p J) :
    let q := mesh c p
    let K := loads c J
    let U := pull c ⁻¹' A
    Spatial q ∧ Flow.SmoothFlux q ∧ Flow.CoupledLaw q K U ∧ Flow.Distribution q K U ∧
    Flow.MeasurableHeat q K ∧
    (∀ φ, Flow.observed q (φ ∘ pull c) = Flow.observed p φ ∧
      Flow.work q K (φ ∘ pull c) = Flow.work p J φ ∧
      Flow.heats q K (φ ∘ pull c) = Flow.heats p J φ ∧
      Flow.budget q K (φ ∘ pull c) = Flow.budget p J φ) ∧
    (∀ ws, SpatialWalls ws → ∀ a b, ledger q K (walls c ws) a b = ledger p J ws a b) ∧
    (∀ M, Resolved.RegularField M q U ↔ Resolved.RegularField M p A) :=
  ⟨spatial_mesh c hp,smooth_mesh c hc,coupled c hp h,distribution c hp hc h,
    measurable_heat c hp hm,fun φ => ⟨observed_mesh c hp φ,work_mesh c hp J φ,
      heats_mesh c hp J φ,budget_mesh c hp hc J φ⟩,
    fun _ hs => ledger_mesh c hp hs J,fun _ => regular_field_iff c hp⟩

omit [Fintype I] in
theorem select_image (c : Vec) (hp : Spatial p) (x : X) :
    select (mesh c p) (pull (-c) x) = state c (select p x) := by
  rw [select_mesh c hp,pull_neg]

omit [Fintype I] in
theorem phase_image (c : Vec) (hp : Spatial p) (x : X) (i : I) :
    (select (mesh c p) (pull (-c) x)).phase i = body c ((select p x).phase i) := by
  rw [select_image c hp]
  rfl

theorem prescribed_mesh (hp : Spatial p) (hc : Flow.SmoothFlux p)
    (h : Flow.CoupledLaw p J A) (hm : Flow.MeasurableHeat p J)
    {i : I} {x : X} (hx : x ∈ A)
    {g : StiffPhase.EOS} {a : NormalTrace.State Axis} {n d : Vec}
    (ht : Interface.Gas g ((select p x).phase i) x a n)
    (hd : dot d d = 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : Vec, let y := pull (-c) x
      let q := mesh c p
      let K := loads c J
      let U := pull c ⁻¹' A
      let b := (select q y).phase i
      y ∈ U ∧ b.v y = (M * Real.sqrt (g.γ * a.p / a.ρ)) • d ∧
      laboratoryMach g b y = M ∧
      (∀ D, normalMach g b y n (D + dot n c) = normalMach g ((select p x).phase i) x n D) ∧
      (∀ j, grad ((select q y).phase j) y = grad ((select p x).phase j) x) ∧
      Flow.SmoothFlux q ∧ Flow.CoupledLaw q K U ∧ Flow.Distribution q K U ∧
      Flow.MeasurableHeat q K ∧
      (∀ φ, Flow.observed q (φ ∘ pull c) = Flow.observed p φ ∧
        Flow.work q K (φ ∘ pull c) = Flow.work p J φ ∧
        Flow.heats q K (φ ∘ pull c) = Flow.heats p J φ ∧
        Flow.budget q K (φ ∘ pull c) = Flow.budget p J φ) ∧
      ∀ ws, SpatialWalls ws → ∀ a b, ledger q K (walls c ws) a b = ledger p J ws a b := by
  let c := (M * Real.sqrt (g.γ * a.p / a.ρ)) • d - ((select p x).phase i).v x
  obtain ⟨hv,hmach⟩ := prescribed_vector ht hd hM
  obtain ⟨_,hs,hl,hw,hreg,hr,hb,_⟩ := covariance c hp hc h hm
  refine ⟨c,?_,?_,?_,?_,?_,hs,hl,hw,hreg,hr,hb⟩
  · rwa [Set.mem_preimage,pull_neg]
  · rw [phase_image c hp]
    exact hv
  · rw [phase_image c hp]
    exact hmach
  · intro D
    rw [phase_image c hp,normal_mach,pull_neg]
  intro j
  rw [phase_image c hp,grad_body,pull_neg]

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.covariance
#print axioms Kasumi.Impact.Atlas.Boost.select_image
#print axioms Kasumi.Impact.Atlas.Boost.phase_image
#print axioms Kasumi.Impact.Atlas.Boost.prescribed_mesh
