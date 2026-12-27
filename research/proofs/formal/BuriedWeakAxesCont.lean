import BuriedWeakAxes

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

abbrev Kernel := ℝ → ℝ → Buried.Field → ℝ → ℝ

def SmoothKernel (f : Kernel) : Prop :=
  ∀ {w : Buried.Field}, Global w →
    Continuous fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 w q.2

variable {P : Setup} (hc : Continuous P.b) (hw : Global w)
    {Ω : Type*} [TopologicalSpace Ω] {t X x : Ω → ℝ} {u : Ω → Cross}
    (ht : Continuous t) (hX : Continuous X) (hx : Continuous x) (hu : Continuous u)
    (i : I) (m : Kind) (φ : Test4) (B : Rect)

include hc hw ht hX hx hu
theorem density_cont :
    Continuous fun q => density4 P i m φ (t q) (X q) w (x q) (u q) :=
  (flux_cont hc hw ht hx hu.snd (EulerRay.time V) i m).mul
    ((test_cont φ).comp ((ht.prodMk hX).prodMk hu))

theorem normal_cont :
    Continuous fun q => normal4 P i m φ (t q) (X q) w (x q) (u q) := by
  have h := (ht.prodMk hX).prodMk hu
  exact (((flux_cont hc hw ht hx hu.snd (EulerRay.time V) i m).mul
    ((derivative_cont φ τ).comp h)).add ((flux_cont hc hw ht hx hu.snd (ray 0) i m).mul
    ((derivative_cont φ ex).comp h))).add ((source_cont hc hw ht hx hu.snd i m).mul
    ((test_cont φ).comp h))

theorem interior_cont :
    Continuous fun q => interior4 P i m φ (t q) (X q) w (x q) (u q) := by
  have h := (ht.prodMk hX).prodMk hu
  exact ((normal_cont hc hw ht hX hx hu i m φ).add
    ((flux_cont hc hw ht hx hu.snd yAxis i m).mul ((derivative_cont φ ey).comp h))).add
    ((flux_cont hc hw ht hx hu.snd zAxis i m).mul ((derivative_cont φ ez).comp h))

omit ht hX hx hu
variable (t X x : ℝ)
theorem net_eq :
    net P i m φ B t X w x = BuriedWeak.across B (normal4 P i m φ t X w x) := by
  have hf : Continuous (normal4 P i m φ t X w x) :=
    normal_cont hc hw continuous_const continuous_const continuous_const continuous_id i m φ
  have hY : Continuous (flux P i m yAxis t w x) :=
    flux_cont hc hw continuous_const continuous_const continuous_id _ i m
  unfold net production interior4 faces4
  simp only [flux_z,
    lateral_balance B φ t X _ _ _ hf hY,add_sub_cancel_right]

omit hw
theorem inventory_regular : SmoothKernel (inventory P i m φ B) := by
  intro w hw
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => density4 P i m φ q.1.1 q.1.2 w q.2)
    (density_cont hc hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd i m φ)

theorem production_regular : SmoothKernel (production P i m φ B) := by
  intro w hw
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => interior4 P i m φ q.1.1 q.1.2 w q.2)
    (interior_cont hc hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd i m φ)

theorem net_regular : SmoothKernel (net P i m φ B) := by
  intro w hw
  simp only [net_eq hc hw]
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => normal4 P i m φ q.1.1 q.1.2 w q.2)
    (normal_cont hc hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd i m φ)

theorem faces_regular : SmoothKernel (faces4 P i m φ B) := by
  intro w hw
  have h := (production_regular hc i m φ B hw).sub (net_regular hc i m φ B hw)
  simp only [net,sub_sub_cancel] at h
  exact h

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.density_cont
#print axioms Kasumi.BuriedWeak.normal_cont
#print axioms Kasumi.BuriedWeak.interior_cont
#print axioms Kasumi.BuriedWeak.net_eq
#print axioms Kasumi.BuriedWeak.inventory_regular
#print axioms Kasumi.BuriedWeak.production_regular
#print axioms Kasumi.BuriedWeak.net_regular
#print axioms Kasumi.BuriedWeak.faces_regular
