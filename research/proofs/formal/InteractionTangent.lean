import InteractionGridImage
import FanFilter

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

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {l h q r : ℝ} {k m N : ℕ}

def tangentRate (q : ℝ) := 1-16/(q+3)^2

theorem tangent_lower (hp : Admits a p) (hq : Admits a q) :
    tangentRate q*p+(rate q-tangentRate q*q) ≤ rate p := by
  have hp' := Buried.positive hp
  have hq' := Buried.positive hq
  have he : rate p - (tangentRate q*p+(rate q-tangentRate q*q)) =
      16*(p-q)^2/((p+3)*(q+3)^2) := by
    rw [tangentRate,Buried.rate_form hp,Buried.rate_form hq]
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ 16*(p-q)^2/((p+3)*(q+3)^2)))

theorem average_lower (T : Buried.Train a) (hn : 0 < T.points.length) :
    T.points.length*rate (Fan.average T) ≤ Buried.testSum T.points rate := by
  let q := Fan.average T
  let z := tangentRate q
  have he := compare_sums T (fun p => z*p+(rate q-z*q)) rate
    (fun _ hp => tangent_lower hp (admissible_mean T hn))
  rw [sum_affine _ _ z (rate q-z*q) (fun _ => rfl),←scaled_mean T hn] at he
  change T.points.length*rate q ≤ _
  change z*(T.points.length*q)+T.points.length*(rate q-z*q) ≤ _ at he
  linarith only [he]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.tangent_lower
#print axioms Kasumi.Interaction.average_lower
