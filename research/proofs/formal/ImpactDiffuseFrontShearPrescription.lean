import ImpactDiffuseFrontShearThroughput

/-!
Independent inverse specification of both incoming vorticity and signed through-flux. The two
time integration constants are the shear strain and transverse velocity at a single crossing
time. Uniqueness is restricted to this wave family.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (Ω Γ : ℝ → ℝ) (b K V : ℝ)

def Targets :=
  (∀ x, OnPlane D x → curl (body D P false) x 1 = Ω (x 0) ∧
    throughput D P false x = Γ (x 0)) ∧
  ∀ x, OnPlane D x → x 0 = b →
    (body D P false).F x 2 0 = K ∧ (body D P false).v x 2 = V

def primitive (hΓ : Continuous Γ) : Signal :=
  ⟨integralSignal Γ b V,integral_regular b V hΓ⟩

theorem velocity_primitive (hΓ : Continuous Γ) (hd : ∀ t, deriv (frontVelocity D P) t = Γ t)
    (hv : frontVelocity D P b = V) :
    frontVelocity D P = (primitive Γ b V hΓ).value := by
  have hf := (frontVelocity_smooth D P).differentiable le_rfl
  have hg := (integral_regular b V hΓ).differentiable le_rfl
  have he (s : ℝ) : deriv (fun u => frontVelocity D P u - integralSignal Γ b V u) s = 0 := by
    rw [((hf s).hasDerivAt.sub (integral_rate b V hΓ s)).deriv,hd,sub_self]
  funext t
  have h := is_const_of_deriv_eq_zero (hf.sub hg) he t b
  change frontVelocity D P t - integralSignal Γ b V t =
    frontVelocity D P b - integralSignal Γ b V b at h
  rw [hv,show integralSignal Γ b V b = V by simp [integralSignal],sub_self] at h
  exact sub_eq_zero.mp h

theorem targets_iff (hΓ : Continuous Γ) :
    Targets D P Ω Γ b K V ↔ Prescribed D P (primitive Γ b V hΓ) Ω b K := by
  constructor
  · intro ht
    have hg (u : ℝ) : incident D P u = Ω u ∧ deriv (frontVelocity D P) u = Γ u := by
      let z : X := ![u,D.speed*u,0,0]
      have hz : OnPlane D z := rfl
      have h := ht.1 z hz
      rw [upstream D P z hz,passage_law D P false z hz] at h
      exact h
    let z : X := ![b,D.speed*b,0,0]
    have h := ht.2 z rfl rfl
    have he := trace_values D P false z rfl
    exact ⟨funext fun u => (hg u).1,
      velocity_primitive D P Γ b V hΓ (fun u => (hg u).2) (he.2.symm.trans h.2),
      he.1.symm.trans h.1⟩
  intro h
  constructor
  · intro z hz
    rw [upstream D P _ hz,passage_law D P _ _ hz,h.1,h.2.1]
    exact ⟨rfl,(integral_rate b V hΓ _).deriv⟩
  intro z hz hb
  have he := trace_values D P false z hz
  rw [hb,h.2.2,h.2.1] at he
  exact ⟨he.1,he.2.trans (by simp [primitive,integralSignal])⟩

theorem inverse_flux (hΩ : Continuous Ω) (hΓ : Continuous Γ) :
    ∃! Q, Targets D Q Ω Γ b K V := by
  simp only [targets_iff D _ Ω Γ b K V hΓ]
  exact inverse D _ hΩ _ _

theorem outgoing_targets (ht : Targets D P Ω Γ b K V) (x : X) (hx : OnPlane D x) :
    curl (body D P true) x 1 = D.r*Ω (x 0) ∧ throughput D P true x = Γ (x 0) := by
  obtain ⟨hc,hf⟩ := ht.1 x hx
  rw [upstream D P _ hx] at hc
  rw [passage_law D P _ _ hx] at hf
  rw [downstream D P _ hx,hc,passage_law D P _ _ hx,hf]
  exact ⟨rfl,rfl⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.velocity_primitive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.targets_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.inverse_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.outgoing_targets
