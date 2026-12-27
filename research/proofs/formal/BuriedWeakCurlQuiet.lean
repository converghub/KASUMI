import BuriedWeakCurl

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

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def modelCurl (m z : ℝ) : V → ℝ := ![-deriv P.b z,0,m]
def spinAt (F : Field4) (i : I) (e : Event) := ∑ k, (curlAt F i e k)^2

variable {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (U A m : ℝ) (i : I)

theorem normal_shear (e : Event) :
    slopeAt (lifted P c (quiet hρ hp U A m)) e i 0 1 = m := by
  have h := ((((((hasDerivAt_id' e.1.2).sub_const (c+P.D*e.1.1)).sub_const
    (U*e.1.1)).const_mul m).const_add A).const_add (P.b e.2.2)).add_const (s i*0)
  rw [mul_one] at h
  exact h.deriv

theorem transverse_shear (e : Event) (hb : DifferentiableAt ℝ P.b e.2.2) :
    slopeAt (lifted P c (quiet hρ hp U A m)) e i 2 1 = deriv P.b e.2.2 :=
  ((hb.hasDerivAt.add_const (A+m*((e.1.2-(c+P.D*e.1.1))-U*e.1.1))).add_const (s i*0)).deriv

theorem branch_curl (e : Event) (hb : DifferentiableAt ℝ P.b e.2.2) :
    curlAt (lifted P c (quiet hρ hp U A m)) i e = modelCurl P m e.2.2 := by
  let F := lifted P c (quiet hρ hp U A m)
  have h₁ : slopeAt F e i 1 2 = 0 := (hasDerivAt_const (coord e 1) (0:ℝ)).deriv
  have h₂ : slopeAt F e i 0 2 = 0 := (hasDerivAt_const (coord e 0) (0:ℝ)).deriv
  have h₃ : slopeAt F e i 2 0 = 0 := (hasDerivAt_const (coord e 2) (P.D+U)).deriv
  have h₄ : slopeAt F e i 1 0 = 0 := (hasDerivAt_const (coord e 1) (P.D+U)).deriv
  unfold F at h₁ h₂ h₃ h₄
  simp only [curlAt,h₁,h₂,h₃,h₄,normal_shear,transverse_shear P c hρ hp U A m i e hb,
    zero_sub,sub_zero,neg_zero,modelCurl]

theorem curl_continuous (hc : ContDiff ℝ 1 P.b) : Continuous (modelCurl P m) := by
  apply continuous_pi
  intro k
  fin_cases k
  · exact (hc.continuous_deriv le_rfl).neg
  · exact continuous_const
  exact continuous_const

theorem quiet_limit {σ : ℝ} (hc : ContDiff ℝ 1 P.b)
    (h : Presents P T ξ k r d t u σ (quiet hρ hp U A m)) :
    Tendsto (curlAt (eventState P T ξ) i) (approach P (site ξ k.val) r d t u σ)
      (𝓝 (modelCurl P m u.2)) := by
  have hs : Continuous (fun e : Event => modelCurl P m e.2.2) :=
    (curl_continuous P m hc).comp continuous_snd.snd
  have ht := hs.tendsto (onSheet P (site ξ k.val) r d t u)
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [event_curl P T ξ k r d t u h i] with e he
  rw [he]
  exact (branch_curl P _ _ _ _ _ _ i e (hc.differentiable le_rfl _)).symm

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.normal_shear
#print axioms Kasumi.BuriedWeak.transverse_shear
#print axioms Kasumi.BuriedWeak.branch_curl
#print axioms Kasumi.BuriedWeak.curl_continuous
#print axioms Kasumi.BuriedWeak.quiet_limit
