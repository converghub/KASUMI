import InteractionAxes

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

abbrev Kernel := ℝ → ℝ → Fan.Field → ℝ → ℝ

def SmoothKernel (f : Kernel) : Prop :=
  ∀ {w : Fan.Field}, ContinuousLayer w →
    Continuous fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 w q.2

variable (P : FlowData) (hw : ContinuousLayer w)
    {Ω : Type*} [TopologicalSpace Ω] {t X x : Ω → ℝ} {u : Ω → Cross}
    (ht : Continuous t) (hX : Continuous X) (hx : Continuous x) (hu : Continuous u)
    (i : I) (m : Kind) (φ : Test4) (B : Rect)

include hw ht hX hx hu
theorem density_cont :
    Continuous fun q => density4 P i m φ (t q) (X q) w (x q) (u q) :=
  (flux_cont P hw ht hx hu.snd (EulerRay.time V) i m).mul
    ((test_cont φ).comp ((ht.prodMk hX).prodMk hu))

theorem normal_cont :
    Continuous fun q => normal4 P i m φ (t q) (X q) w (x q) (u q) := by
  have h := (ht.prodMk hX).prodMk hu
  exact (((flux_cont P hw ht hx hu.snd (EulerRay.time V) i m).mul
    ((derivative_cont φ τ).comp h)).add ((flux_cont P hw ht hx hu.snd (ray 0) i m).mul
    ((derivative_cont φ ex).comp h))).add (((rhs_cont P hw ht hx hu.snd i m).sub
      (z_rate_cont P hw ht hx hu.snd i m)).mul
    ((test_cont φ).comp h))

theorem interior_cont :
    Continuous fun q => interior4 P i m φ (t q) (X q) w (x q) (u q) := by
  have h := (ht.prodMk hX).prodMk hu
  have h₀ := (((flux_cont P hw ht hx hu.snd (EulerRay.time V) i m).mul
    ((derivative_cont φ τ).comp h)).add ((flux_cont P hw ht hx hu.snd (ray 0) i m).mul
    ((derivative_cont φ ex).comp h))).add ((rhs_cont P hw ht hx hu.snd i m).mul
    ((test_cont φ).comp h))
  exact (h₀.add
    ((flux_cont P hw ht hx hu.snd yAxis i m).mul ((derivative_cont φ ey).comp h))).add
    ((flux_cont P hw ht hx hu.snd zAxis i m).mul ((derivative_cont φ ez).comp h))

omit ht hX hx hu
variable (t X x : ℝ)
theorem net_eq :
    net P i m φ B t X w x = BuriedWeak.across B (normal4 P i m φ t X w x) := by
  have hf : Continuous (normal4 P i m φ t X w x) :=
    normal_cont P hw continuous_const continuous_const continuous_const continuous_id i m φ
  have hY : Continuous (flux P i m yAxis t w x) :=
    flux_cont P hw continuous_const continuous_const continuous_id _ i m
  have hZ : Continuous (flux P i m zAxis t w x) :=
    flux_cont P hw continuous_const continuous_const continuous_id _ i m
  have hZ' : Continuous (fun z => zRate P.D P.B z P.L P.hL i m w t x) :=
    z_rate_cont P hw continuous_const continuous_const continuous_id i m
  have hz (z : ℝ) : HasDerivAt (flux P i m zAxis t w x)
      (zRate P.D P.B z P.L P.hL i m w t x) z := z_flux P.D P.B z P.L P.hL i m
  have he := transverse_balance B φ t X hf hY hZ hZ' hz
  apply sub_eq_of_eq_add
  exact (across_eq B (lateral_identity P i m φ t X x w)).trans he

omit hw
theorem inventory_regular : SmoothKernel (inventory P i m φ B) := by
  intro w hw
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => density4 P i m φ q.1.1 q.1.2 w q.2)
    (density_cont P hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd i m φ)

theorem production_regular : SmoothKernel (production P i m φ B) := by
  intro w hw
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => interior4 P i m φ q.1.1 q.1.2 w q.2)
    (interior_cont P hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd i m φ)

theorem net_regular : SmoothKernel (net P i m φ B) := by
  intro w hw
  simp only [net_eq P hw]
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => normal4 P i m φ q.1.1 q.1.2 w q.2)
    (normal_cont P hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd i m φ)

theorem faces_regular : SmoothKernel (faces4 P i m φ B) := by
  intro w hw
  have h := (production_regular P i m φ B hw).sub (net_regular P i m φ B hw)
  simp only [net,sub_sub_cancel] at h
  exact h

end Kasumi.Interaction
#print axioms Kasumi.Interaction.density_cont
#print axioms Kasumi.Interaction.normal_cont
#print axioms Kasumi.Interaction.interior_cont
#print axioms Kasumi.Interaction.net_eq
#print axioms Kasumi.Interaction.inventory_regular
#print axioms Kasumi.Interaction.production_regular
#print axioms Kasumi.Interaction.net_regular
#print axioms Kasumi.Interaction.faces_regular
