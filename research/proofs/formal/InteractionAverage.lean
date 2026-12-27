import InteractionTrain
import InteractionBlocks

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

variable (P : FlowData) (hw : ContinuousLayer w) (i : I) (m : Kind)
    (φ : Test4) (B : Rect) (t₀ t₁ : ℝ) (c r : ℝ) (l u : Wall)

include hw

theorem average_section (t : ℝ) :
    BuriedWeak.across B (fun yz => sectionAt P.D c r (restrict φ yz) l u
      (current P.D P.B yz.2 P.L P.hL i m w) t) =
    block P.D (inventory P i m φ B) t c r l u w := by
  have he := across_oriented B
    (f:=fun yz x => (current P.D P.B yz.2 P.L P.hL i m w).U t (r*x) *
      (restrict φ yz).val t (lab P.D c r t x))
    (slice_inventory P c r hw i m φ t) (l.pos t) (u.pos t)
  exact he

theorem average_moving :
    BuriedWeak.across B (fun yz => twoD l u t₀ t₁
      (integrand P.D c r (restrict φ yz) (current P.D P.B yz.2 P.L P.hL i m w))) =
      ∫ t in t₀..t₁, block P.D (net P i m φ B) t c r l u w := by
  rw [across_strip B l u t₀ t₁ (f:=fun yz =>
    integrand P.D c r (restrict φ yz) (current P.D P.B yz.2 P.L P.hL i m w))
    (slice_integrand P c r hw i m φ)]
  unfold block twoD
  simp only [net_eq P hw]
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro x _
  exact across_eq B fun yz => (normal_slice P i m φ c r yz).symm

theorem average_window :
    integrateBlock B (slice P i m φ t₀ t₁) c r l u w =
    onWindow P.D (net P i m φ B) (inventory P i m φ B) t₀ t₁ c r l u w := by
  have h₁ := section_continuous P c r hw i m φ l u t₀
  have h₂ := section_continuous P c r hw i m φ l u t₁
  have h₃ := twoD_cont l u (f:=fun yz : Cross =>
    integrand P.D c r (restrict φ yz) (current P.D P.B yz.2 P.L P.hL i m w))
    (slice_integrand P c r hw i m φ) t₀ t₁
  unfold integrateBlock slice strip onWindow
  rw [across_sub B (h₃.add h₁) h₂,across_add B h₃ h₁,
    average_section P hw,average_section P hw,average_moving P hw]

omit hw
variable (T : Buried.Train a) (ξ : ℝ)

theorem volume_continuous :
    Continuous fun u : Cross => trainVolume P u.2 i m (restrict φ u) T ξ t₀ t₁ :=
  continuousTrain P T ξ (slice P i m φ t₀ t₁) (slice_continuous P i m φ t₀ t₁)

theorem average_volume :
    BuriedWeak.across B (fun u => trainVolume P u.2 i m (restrict φ u) T ξ t₀ t₁) =
    foldTrain P T ξ (onWindow P.D (net P i m φ B) (inventory P i m φ B) t₀ t₁) := by
  simp only [← slice_train P T ξ i m φ t₀ t₁]
  rw [averageTrain P T ξ B _ (slice_continuous P i m φ t₀ t₁)]
  exact fold_congr P T ξ fun c r l b _ hw => average_window P hw i m φ B t₀ t₁ c r l b

end Kasumi.Interaction
#print axioms Kasumi.Interaction.average_section
#print axioms Kasumi.Interaction.average_moving
#print axioms Kasumi.Interaction.average_window
#print axioms Kasumi.Interaction.volume_continuous
#print axioms Kasumi.Interaction.average_volume
