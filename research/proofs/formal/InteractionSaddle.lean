import InteractionConditional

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
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω) (s : Instant a) (N : ℕ) (ε η : ℝ) (v : Channels)
open BuriedFV (copies copied_sum lower_admits upper_admits)

def uniformObservation (p : ℝ) :=
  mass (response W s) • homogeneous a N s p

theorem uniform_image (h : Admits a p) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    inImage W s N ε η (uniformObservation W s N p) := by
  have he' := noiseless_image W s N ε η _ (copies N h) he hh
  rwa [expected,copied_sum,copied_sum] at he'

theorem uniform_view (h : Admits a p) :
    let C := view W s N ε η (uniformObservation W s N p)
    C.center = homogeneous a N s p ∧ C.remaining = (ε+η)/mass (response W s) := by
  have hx := contains_train s _ (copies N h)
  rw [expected,copied_sum,copied_sum] at hx
  have hm : homogeneous a N s p ∈ Icc (lowPair a N s) (highPair a N s) := hx
  simp only [view,uniformObservation,recover_pair,clamp_same hm,gap₁,sub_self,abs_zero,
    add_zero,sub_zero,and_self]

theorem uniform_cost (h : Admits a p) :
    let C := view W s N ε η (uniformObservation W s N p)
    leftCost C = min ((ε+η)/mass (response W s)) (4*lag a s*N*(p-a.lo)) ∧
    rightCost C = min ((ε+η)/mass (response W s)) (4*lag a s*N*(a.hi-p)) := by
  let C := view W s N ε η (uniformObservation W s N p)
  have h₁ : together (homogeneous a N s p) - together C.low = 4*lag a s*N*(p-a.lo) := by
    change together _ - together (lowPair a N s) = _
    simp only [together,lowPair,homogeneous,partner]
    ring
  have h₂ : together C.high - together (homogeneous a N s p) = 4*lag a s*N*(a.hi-p) := by
    change together (highPair a N s) - together _ = _
    simp only [together,highPair,homogeneous,partner]
    ring
  obtain ⟨hc,hr⟩ := uniform_view W s N ε η h
  change leftCost C = _ ∧ rightCost C = _
  rw [leftCost,rightCost,hc,hr,h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem worst_data {H : List ℝ} (hs : Schedule a 0 H) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    ∃ v, inImage W s N ε η v ∧ localRadius W s N ε η v H = threshold W H N ε η := by
  let p := (a.lo+a.hi)/2
  have h : Admits a p := by unfold p;constructor <;> linarith only [a.valid]
  refine ⟨uniformObservation W s N p,uniform_image W s N ε η h he hh,?_⟩
  obtain ⟨hl,hu⟩ := uniform_cost W s N ε η h
  have h₁ : 4*lag a s*N*(p-a.lo)=priorRange a N s := by unfold p priorRange;ring
  have h₂ : 4*lag a s*N*(a.hi-p)=priorRange a N s := by unfold p priorRange;ring
  rw [localRadius,threshold_eq W s hs,risk,halfWidth,hl,hu,h₁,h₂]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.uniform_image
#print axioms Kasumi.Interaction.uniform_view
#print axioms Kasumi.Interaction.uniform_cost
#print axioms Kasumi.Interaction.worst_data
