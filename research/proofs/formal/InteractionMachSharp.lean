import InteractionAttain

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


/-! A prescribed velocity of one phase is compatible with every strength.
    Requiring all three phases to be slow has a positive sharp threshold. -/
open Real
variable (h : Admits a p) (D B z α r : ℝ) (hr : r^2=1) (ht : t ∈ times a)

def envelope (a : Range) (p t r : ℝ) := factorIn p*(commonY a p t r)^2

include h hr ht in
theorem envelope_pos : 0 < envelope a p t r := mul_pos (in_pos h) (amplitude h r hr ht)

theorem max_floor (t : ℝ) :
    envelope a p t r ≤ max (labSq h D B z α r t 0) (labSq h D B z α r t 2) := by
  let h₀ := labSq h D B z α r t 0
  let h₂ := labSq h D B z α r t 2
  unfold envelope
  linarith only [curvature h D B z α r t,sq_nonnegative h D B z α r t 1,
    le_max_left h₀ h₂,le_max_right h₀ h₂]

theorem fixed_max_floor (t : ℝ) :
    envelope a p t r + factorIn p*(D-r)^2 ≤
      max (labSq h D B z α r t 0) (labSq h D B z α r t 2) := by
  let h₀ := labSq h D B z α r t 0
  let h₂ := labSq h D B z α r t 2
  unfold envelope
  linarith only [curvature h D B z α r t,center_floor h D B z α r t,
    mul_nonneg (in_pos h).le (sq_nonneg B),le_max_left h₀ h₂,le_max_right h₀ h₂]

theorem max_attain (t : ℝ) (i : I) :
    labSq h D 0 (probe h α r t 0) α r t i ≤ envelope a p t r + factorIn p*(D-r)^2 := by
  rw [lab_formula,probe_value]
  fin_cases i <;> simp [s,envelope] <;>
    linarith only [mul_nonneg (in_pos h).le (sq_nonneg (commonY a p t r))]

theorem uniform_criterion (t H : ℝ) :
    (∃ B z, ∀ i, labSq h D B z α r t i ≤ H) ↔ envelope a p t r + factorIn p*(D-r)^2 ≤ H := by
  constructor
  · rintro ⟨B,z,hz⟩
    exact (fixed_max_floor h D B z α r t).trans (max_le (hz 0) (hz 2))
  intro h₀
  exact ⟨0,probe h α r t 0,fun i => (max_attain h D α r t i).trans h₀⟩

include hr ht in
theorem unequal_triple (M : ℝ) :
    ¬ ∀ i, speedMach (before (t:=t) h D B z α r i) = M := by
  intro he
  have e := curvature h D B z α r t
  simp only [labSq,he] at e
  have hp := envelope_pos h r hr ht
  unfold envelope at hp
  linarith only [e,hp]

include hr in
theorem recovered_drift (t : ℝ) (i : I) :
    r*(postSq h D B z α r t i/factorOut p - labSq h D B z α r t i/factorIn p+1)/2 = D := by
  rw [drift_formula h D B z α r hr i t]
  linear_combination D*hr

end Kasumi.Interaction
#print axioms Kasumi.Interaction.envelope_pos
#print axioms Kasumi.Interaction.max_floor
#print axioms Kasumi.Interaction.fixed_max_floor
#print axioms Kasumi.Interaction.max_attain
#print axioms Kasumi.Interaction.uniform_criterion
#print axioms Kasumi.Interaction.unequal_triple
#print axioms Kasumi.Interaction.recovered_drift
