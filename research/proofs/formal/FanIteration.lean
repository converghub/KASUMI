import FanScalar

/-! The scalar factors solve the relational recurrence of entire conservative cells, for an arbitrary finite number of iterations as well as the nonlinear implicit equation. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ} {m : Option ℕ}

def stage (a : Range) (t δ c d : ℝ) (m : Option ℕ) :=
  profile (c*attenuation (meanScale t δ) m) (d*attenuation (gapScale a t δ) m)
def repeated (t δ : ℝ) (q : Cell) : ℕ → Cell → Prop
  | 0,r => r=pull t (t+δ) q
  | n+1,r => ∃ e, repeated t δ q n e ∧ ALEStep D B z L hL t δ q r e
def transition (t δ : ℝ) (q r : Cell) : Option ℕ → Prop
  | none => Back D B z L hL t δ q r
  | some n => repeated D B z L hL t δ q n r

theorem stage_law {m e : Option ℕ}
    (hx : attenuation (meanScale t δ) m = 1-meanScale t δ*attenuation (meanScale t δ) e)
    (hy : attenuation (gapScale a t δ) m = 1-gapScale a t δ*attenuation (gapScale a t δ) e) :
    thermalStep a t δ (profile c d) (stage a t δ c d m) (stage a t δ c d e) := by
  intro i
  rw [stage,stage,cooling_profile,hx,hy,profile,profile]
  unfold meanScale gapScale
  ring

theorem exact_resolvent (hx : 0 ≤ x) :
    attenuation x none=1-x*attenuation x none := by
  rw [attenuation]
  field_simp

variable (h : Stencil a t δ) (hp : admissibleProfile c d) {r : Cell}
include h hp
theorem stage_positive (m : Option ℕ) : positive (stage a t δ c d m) :=
  profile_positive (updated_profile h m hp)

theorem implicit_iff :
    Back D B z L hL t δ (row a D B z t (profile c d)) r ↔
      r=row a D B z (t+δ) (stage a t δ c d none) := by
  obtain ⟨hx,hxy,_⟩ := scale_bounds h
  have hv := stage_positive h hp none
  have he := (update_iff D B z L hL h.time h.step (profile_positive hp) hv hv).mpr
    (stage_law (exact_resolvent hx) (exact_resolvent (hx.trans hxy)))
  exact ⟨fun hr => backward_unique D B z L hL h.time h.step (profile_positive hp) hr he,
    fun hr => hr.symm ▸ he⟩

theorem repeated_iff (n : ℕ) :
    repeated D B z L hL t δ (row a D B z t (profile c d)) n r ↔
      r=row a D B z (t+δ) (stage a t δ c d (some n)) := by
  induction n generalizing r with
  | zero =>
    rw [repeated,pull_row _ _ _ _ _ _ h.time]
    simp [stage,attenuation,iterate]
  | succ n ih =>
    rw [repeated]
    simp only [ih,exists_eq_left]
    have he := (update_iff D B z L hL h.time h.step (profile_positive hp)
      (stage_positive h hp (some (n+1))) (stage_positive h hp (some n))).mpr
      (stage_law (by rw [attenuation,iterate,attenuation]) (by rw [attenuation,iterate,attenuation]))
    exact ⟨fun hr => update_unique D B z L hL h.time h.step hr he,
      fun hr => hr.symm ▸ he⟩

theorem transition_iff (m : Option ℕ) :
    transition D B z L hL t δ (row a D B z t (profile c d)) r m ↔
      r=row a D B z (t+δ) (stage a t δ c d m) := by
  cases m with
  | none => exact implicit_iff D B z L hL h hp
  | some n => exact repeated_iff D B z L hL h hp n

end Kasumi.Fan
#print axioms Kasumi.Fan.stage_law
#print axioms Kasumi.Fan.exact_resolvent
#print axioms Kasumi.Fan.stage_positive
#print axioms Kasumi.Fan.implicit_iff
#print axioms Kasumi.Fan.repeated_iff
#print axioms Kasumi.Fan.transition_iff
