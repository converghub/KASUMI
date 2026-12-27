import InteractionBlocks
import BuriedWeakAdjacent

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
variable (P : FlowData) (h : Admits a p) (c r : ℝ)

def active (t x : ℝ) : Fan.Field :=
  if x ≤ outer t then
    if x ≤ meet a p t then
      if x ≤ core a p t then rear h P.α r else fore h P.α r
    else mid a p P.α r
  else outerLayer r

theorem global_active : ContinuousLayer (active P h r t x) := by
  unfold active
  split_ifs
  · exact rear_cont ..
  · exact fore_cont ..
  · exact mid_cont ..
  exact far_cont ..

def readAt (D c r t : ℝ) (f : Kernel) (x : ℝ) (w : Fan.Field) :=
  f t (lab D c r t x) w (r*x)

variable {f : Kernel} (hf : SmoothKernel f)
include hf

theorem chart_continuous (hw : ContinuousLayer w) :
    Continuous fun q : ℝ × ℝ => readAt P.D c r q.1 f q.2 w :=
  (hf hw).comp ((continuous_fst.prodMk
    ((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd))).prodMk (continuous_const.mul continuous_snd))

theorem block_continuous (l u : Wall) (hw : ContinuousLayer w) :
    Continuous fun t => block P.D f t c r l u w :=
  varying (f:=fun t x => readAt P.D c r t f x w) (wall_cont l) (wall_cont u)
    (chart_continuous P c r hf hw)

theorem branch_integral (t : ℝ) (l u : Wall) (hw : ContinuousLayer w) :
    IntegralAt (fun x => readAt P.D c r t f x w) (l.pos t) (u.pos t)
      (block P.D f t c r l u w) :=
  ⟨((chart_continuous P c r hf hw).comp
    ((continuous_const (y:=t)).prodMk continuous_id)).intervalIntegrable _ _,rfl⟩

theorem radial_integral (ht : t ∈ times a) :
    IntegralAt (fun x => readAt P.D c r t f x (active P h r t x)) 0 2
      (foldHalf P h c r (block P.D f t)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered h ht
  have b₁ := branch_integral P c r hf t (BuriedWeak.fixed 0) (BuriedWeak.shock a p) (rear_cont h P.α r)
  have b₂ := branch_integral P c r hf t (BuriedWeak.shock a p) (contact a p) (fore_cont h P.α r)
  have b₃ := branch_integral P c r hf t (contact a p) movingEdge (mid_cont a p P.α r)
  have b₄ := branch_integral P c r hf t movingEdge (BuriedWeak.fixed 2) (far_cont r)
  let F := readAt P.D c r t f
  have g₁ := bridge F h₁.le h₂.le b₁ b₂
  have g₂ := bridge F (h₁.trans h₂).le h₃.le g₁ b₃
  exact bridge F ((h₁.trans h₂).trans h₃).le h₄.le g₂ b₄

end Kasumi.Interaction
#print axioms Kasumi.Interaction.global_active
#print axioms Kasumi.Interaction.chart_continuous
#print axioms Kasumi.Interaction.block_continuous
#print axioms Kasumi.Interaction.branch_integral
#print axioms Kasumi.Interaction.radial_integral
