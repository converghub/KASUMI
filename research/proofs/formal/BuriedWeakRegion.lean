import BuriedWeakStrong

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
variable (D : ℝ) (b : ℝ → ℝ) (z : ℝ)
  (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)

theorem coupled (hw : Ready a w) : Solves (times a) (flow D b z L hL i m w) := by
  obtain ⟨R,hR⟩ := state_jet hw D b z i
  have hd : ∀ t x, 0 < R.rho.val t x := by
    intro t x
    rw [(hR t x).1]
    exact (value D b z w t x i).density
  let U := streamJet (EulerRay.time V) (g L hL i) R hd m
  let F := streamJet (ray D) (g L hL i) R hd m
  have hU : U.val=(flow D b z L hL i m w).U := funext fun _ => funext fun _ =>
    stream_val _ _ hR hd m
  have hF : F.val=(flow D b z L hL i m w).F := funext fun _ => funext fun _ =>
    stream_val _ _ hR hd m
  refine ⟨U,F,hU,hF,?_⟩
  intro t ht x
  have hu := along_t U ht x
  have hf := along_x F ht x
  rw [hU] at hu
  rw [hF] at hf
  have he := hw.solves t ht x
  rw [hu.unique (t_flux D b z L hL i m he), hf.unique (x_flux D b z L hL i m he)]
  exact strong_form D b z L hL i m he

variable (c r : ℝ) (φ : Test) {t₀ t₁ : ℝ}

theorem region (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
    (l u : Wall) (hw : Ready a w) :
    strip D c r φ t₀ t₁ l u (flow D b z L hL i m w) =
      surface D c r φ t₀ t₁ u (flow D b z L hL i m w) -
      surface D c r φ t₀ t₁ l (flow D b z L hL i m w) :=
  weak_strip _ _ _ _ hr ht hj l u (coupled D b z L hL i m hw)

theorem laboratory :
    (flow D b z L hL i m w).F t x + D*(flow D b z L hL i m w).U t x =
      stream (ray 0) (g L hL i) (value D b z w t x i) m := lab_flux ..

theorem laboratory_integrand :
    integrand D c r φ (flow D b z L hL i m w) t x =
      stream (EulerRay.time V) (g L hL i) (value D b z w t (r*x) i) m*φ.dt t (lab D c r t x) +
      stream (ray 0) (g L hL i) (value D b z w t (r*x) i) m*φ.dx t (lab D c r t x) +
      source (g L hL) (value D b z w t (r*x)) (w.ux t (r*x)) i m*φ.val t (lab D c r t x) := by
  rw [integrand,laboratory]
  rfl

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.coupled
#print axioms Kasumi.BuriedWeak.region
#print axioms Kasumi.BuriedWeak.laboratory
#print axioms Kasumi.BuriedWeak.laboratory_integrand
