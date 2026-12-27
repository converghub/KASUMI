import BuriedWeakBlocks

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

variable {P : Setup} (hc : Continuous P.b) (hw : Global w) (i : I) (m : Kind)
    (φ : Test4) (B : Rect) (t₀ t₁ : ℝ) (c r : ℝ) (l u : Wall)

include hc hw

theorem average_section (t : ℝ) :
    BuriedWeak.across B (fun yz => sectionAt P.D c r (restrict φ yz) l u
      (flow P.D P.b yz.2 P.L P.hL i m w) t) =
    block P.D (inventory P i m φ B) t c r l u w := by
  have he := across_oriented B
    (f:=fun yz x => (flow P.D P.b yz.2 P.L P.hL i m w).U t (r*x) *
      (restrict φ yz).val t (lab P.D c r t x))
    (slice_inventory c r hc hw i m φ t) (l.pos t) (u.pos t)
  exact he

theorem average_moving :
    BuriedWeak.across B (fun yz => twoD l u t₀ t₁
      (integrand P.D c r (restrict φ yz) (flow P.D P.b yz.2 P.L P.hL i m w))) =
      ∫ t in t₀..t₁, block P.D (net P i m φ B) t c r l u w := by
  rw [across_strip B l u t₀ t₁ (f:=fun yz =>
    integrand P.D c r (restrict φ yz) (flow P.D P.b yz.2 P.L P.hL i m w))
    (slice_integrand c r hc hw i m φ)]
  unfold block twoD
  simp only [net_eq hc hw]
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro x _
  exact across_eq B fun yz => (normal_slice P i m φ c r yz).symm

theorem average_window :
    integrateBlock B (slice P i m φ t₀ t₁) c r l u w =
    onWindow P.D (net P i m φ B) (inventory P i m φ B) t₀ t₁ c r l u w := by
  have h₁ := section_continuous c r hc hw i m φ l u t₀
  have h₂ := section_continuous c r hc hw i m φ l u t₁
  have h₃ := twoD_cont l u (f:=fun yz : Cross =>
    integrand P.D c r (restrict φ yz) (flow P.D P.b yz.2 P.L P.hL i m w))
    (slice_integrand c r hc hw i m φ) t₀ t₁
  unfold integrateBlock slice strip onWindow
  rw [across_sub B (h₃.add h₁) h₂,across_add B h₃ h₁,
    average_section hc hw,average_section hc hw,average_moving hc hw]

omit hw
variable (T : Train a) (ξ : ℝ)

theorem volume_continuous :
    Continuous fun u : Cross => trainVolume P u.2 i m (restrict φ u) T ξ t₀ t₁ :=
  continuousTrain P T ξ (slice P i m φ t₀ t₁) (slice_continuous hc i m φ t₀ t₁)

theorem average_volume :
    BuriedWeak.across B (fun u => trainVolume P u.2 i m (restrict φ u) T ξ t₀ t₁) =
    foldTrain P T ξ (onWindow P.D (net P i m φ B) (inventory P i m φ B) t₀ t₁) := by
  simp only [← slice_train P T ξ i m φ t₀ t₁]
  rw [averageTrain P T ξ B _ (slice_continuous hc i m φ t₀ t₁)]
  exact fold_congr P T ξ fun c r l b _ hw => average_window hc hw i m φ B t₀ t₁ c r l b

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.average_section
#print axioms Kasumi.BuriedWeak.average_moving
#print axioms Kasumi.BuriedWeak.average_window
#print axioms Kasumi.BuriedWeak.volume_continuous
#print axioms Kasumi.BuriedWeak.average_volume
