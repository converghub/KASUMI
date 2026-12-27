import BuriedWeakAdjacent

/-! Uniform integrability on moving branches and actual selection among the four fields, including endpoint conventions. -/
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

open MeasureTheory
variable (P : Setup) (h : Admits a p) (c r : ℝ)

def active (t x : ℝ) : Buried.Field :=
  if x ≤ outer t then
    if x ≤ meet a p t then
      if x ≤ core a p t then middle h P.α else inlet h P.α r
    else buffer a P.α r
  else ambient r

theorem global_active : Global (active P h r t x) := by
  unfold active
  split_ifs
  · exact global_middle ..
  · exact global_inlet ..
  · exact global_buffer ..
  exact global_ambient ..

def readAt (D c r t : ℝ) (f : Kernel) (x : ℝ) (w : Buried.Field) :=
  f t (lab D c r t x) w (r*x)

variable {f : Kernel} (hf : SmoothKernel f)
include hf

theorem chart_continuous (hw : Global w) :
    Continuous fun q : ℝ × ℝ => readAt P.D c r q.1 f q.2 w :=
  (hf hw).comp ((continuous_fst.prodMk
    ((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd))).prodMk (continuous_const.mul continuous_snd))

theorem block_continuous (l u : Wall) (hw : Global w) :
    Continuous fun t => block P.D f t c r l u w :=
  varying (f:=fun t x => readAt P.D c r t f x w) (wall_cont l) (wall_cont u)
    (chart_continuous P c r hf hw)

theorem branch_integral (t : ℝ) (l u : Wall) (hw : Global w) :
    IntegralAt (fun x => readAt P.D c r t f x w) (l.pos t) (u.pos t)
      (block P.D f t c r l u w) :=
  ⟨((chart_continuous P c r hf hw).comp
    ((continuous_const (y:=t)).prodMk continuous_id)).intervalIntegrable _ _,rfl⟩

theorem radial_integral (ht : t ∈ times a) :
    IntegralAt (fun x => readAt P.D c r t f x (active P h r t x)) 0 2
      (foldHalf P h c r (block P.D f t)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered h ht
  have b₁ := branch_integral P c r hf t (fixed 0) (shock a p) (global_middle h P.α)
  have b₂ := branch_integral P c r hf t (shock a p) (contact a p) (global_inlet h P.α r)
  have b₃ := branch_integral P c r hf t (contact a p) movingEdge (global_buffer a P.α r)
  have b₄ := branch_integral P c r hf t movingEdge (fixed 2) (global_ambient r)
  let F := readAt P.D c r t f
  have g₁ := bridge F h₁.le h₂.le b₁ b₂
  have g₂ := bridge F (h₁.trans h₂).le h₃.le g₁ b₃
  exact bridge F ((h₁.trans h₂).trans h₃).le h₄.le g₂ b₄

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.global_active
#print axioms Kasumi.BuriedWeak.chart_continuous
#print axioms Kasumi.BuriedWeak.block_continuous
#print axioms Kasumi.BuriedWeak.branch_integral
#print axioms Kasumi.BuriedWeak.radial_integral
