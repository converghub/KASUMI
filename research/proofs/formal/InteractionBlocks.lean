import InteractionFold
import BuriedWeakBlocks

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

variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (h : Admits a p) (c r : ℝ)

def block (D : ℝ) (f : Kernel) (t : ℝ) : Block :=
  fun c r l u w => ∫ x in l.pos t..u.pos t, f t (lab D c r t x) w (r*x)

def onWindow (D : ℝ) (f s : Kernel) (t₀ t₁ : ℝ) : Block :=
  fun c r l u w =>
    (∫ t in t₀..t₁, block D f t c r l u w) +
    block D s t₀ c r l u w - block D s t₁ c r l u w

theorem fold_congr {S S' : Block}
    (he : ∀ c r l b, ∀ {w : Fan.Field}, ContinuousLayer w → S c r l b w=S' c r l b w) :
    foldTrain P T ξ S = foldTrain P T ξ S' := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [foldPair,foldHalf,he _ _ _ _ (rear_cont _ _ _),
    he _ _ _ _ (fore_cont _ _ _),he _ _ _ _ (mid_cont _ _ _ _),
    he _ _ _ _ (far_cont _)]

variable (hw : ContinuousLayer w) (i : I) (m : Kind)
    (φ : Test4) (t₀ t₁ : ℝ) (l u : Wall)
include hw

theorem slice_integrand :
    Continuous fun q : (Cross × ℝ) × ℝ =>
      integrand P.D c r (restrict φ q.1.1)
        (current P.D P.B q.1.1.2 P.L P.hL i m w) q.1.2 q.2 :=
  by
    have ht : Continuous (fun q : (Cross × ℝ) × ℝ => q.1.2) := continuous_fst.snd
    have hx : Continuous (fun q : (Cross × ℝ) × ℝ => r*q.2) :=
      continuous_const.mul continuous_snd
    have hl : Continuous (fun q : (Cross × ℝ) × ℝ => lab P.D c r q.1.2 q.2) :=
      (continuous_const.add (continuous_const.mul ht)).add hx
    simpa only [normal_slice] using normal_cont P hw ht hl hx continuous_fst.fst i m φ

theorem slice_inventory (t : ℝ) :
    Continuous fun q : Cross × ℝ =>
      (current P.D P.B q.1.2 P.L P.hL i m w).U t (r*q.2) *
      (restrict φ q.1).val t (lab P.D c r t q.2) :=
  density_cont P hw continuous_const (continuous_const.add (continuous_const.mul continuous_snd))
    (continuous_const.mul continuous_snd) continuous_fst i m φ

theorem section_continuous (t : ℝ) :
    Continuous fun yz : Cross => sectionAt P.D c r (restrict φ yz) l u
      (current P.D P.B yz.2 P.L P.hL i m w) t :=
  parameter (f:=fun yz x => (current P.D P.B yz.2 P.L P.hL i m w).U t (r*x) *
    (restrict φ yz).val t (lab P.D c r t x))
    (slice_inventory P c r hw i m φ t) _ _

omit hw in
theorem slice_continuous : foldContinuous (slice P i m φ t₀ t₁) := by
  intro c r l u w hw
  have ht := twoD_cont l u (f:=fun yz : Cross =>
    integrand P.D c r (restrict φ yz) (current P.D P.B yz.2 P.L P.hL i m w))
    (slice_integrand P c r hw i m φ) t₀ t₁
  exact (ht.add (section_continuous P c r hw i m φ l u t₀)).sub
    (section_continuous P c r hw i m φ l u t₁)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.fold_congr
#print axioms Kasumi.Interaction.slice_integrand
#print axioms Kasumi.Interaction.slice_inventory
#print axioms Kasumi.Interaction.section_continuous
#print axioms Kasumi.Interaction.slice_continuous
