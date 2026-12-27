import InteractionDeadband
import InteractionSection
import InteractionPositive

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
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (r t : ℝ) (u : Cross) (ha : P.α ≠ 0) (ht : t ∈ times a)

open scoped Classical
def flag (a : Range) (v : Channels) : ℝ := if Separated a v then 0 else 1
def rawLine (X : ℝ) := rawSensor P T ξ ((t,X),u)
def lineMeasure := volume.restrict (Icc (ξ+P.D*t) (finish T ξ+P.D*t))

include ha ht

theorem no_fault (hr : r^2=1) :
    IntegralAt (fun x => flag a (rawSensor P T ξ (point P (site ξ k.val) r t u x))) 0 2 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Buried.partition (ok T k) ht
  let F := fun x => flag a (rawSensor P T ξ (point P (site ξ k.val) r t u x))
  have hv := ok T k
  have hu : upstream (T.points.get k) ≤ guard a := by
    linarith only [Buried.compression (strong hv),Buried.spare hv,guard_pos a]
  have g₁ := open_plateau (c:=0) (f:=F) h₁.le
    (fun x hx => if_pos (core_margin P T ξ k r t u hr ha ht hx))
  have g₂ := open_plateau (c:=0) (f:=F) h₂.le (by
    intro x hx
    rw [show F x = _ from congrArg (flag a) (fore_value P T ξ k r t u hr ha ht hx)]
    exact if_pos (show Separated a (upstream (T.points.get k),0) from
      ⟨⟨(rho_pre (strong hv)).le,hu⟩,Or.inl rfl⟩))
  have g₃ := open_plateau (c:=0) (f:=F) h₃.le (by
    intro x hx
    rw [show F x = _ from congrArg (flag a) (mid_value P T ξ k r t u hr ha ht hx)]
    exact if_pos (show Separated a (guard a,0) from ⟨⟨(guard_pos a).le,le_rfl⟩,Or.inl rfl⟩))
  have g₄ := open_plateau (c:=0) (f:=F) h₄.le (by
    intro x hx
    rw [show F x = _ from congrArg (flag a) (far_value P T ξ k r t u hr ht hx)]
    exact if_pos (show Separated a 0 from ⟨⟨le_rfl,(guard_pos a).le⟩,Or.inl rfl⟩))
  simpa only [mul_zero,add_zero] using adjacent (adjacent (adjacent g₁ g₂) g₃) g₄

theorem no_fault_tile :
    IntegralAt (fun X => flag a (rawLine P T ξ t u X))
      (boundary ξ P.D t k.val) (boundary ξ P.D t (k.val+1)) 0 := by
  let c := site ξ k.val
  let F := fun X => flag a (rawLine P T ξ t u X)
  have hl : IntegralAt F (c+P.D*t-2) (c+P.D*t) 0 := by
    apply integral_congr_on (by linarith)
      (reflected (no_fault P T ξ k (-1) t u ha ht (by norm_num)) (c+P.D*t))
    intro X _
    simp only [F,rawLine,point,onSheet,geometry,BuriedWeak.fixed,lab,c,neg_one_mul,neg_sub,add_sub_cancel]
  have hr : IntegralAt F (c+P.D*t) (c+P.D*t+2) 0 := by
    apply integral_congr_on (by linarith)
      (shifted (no_fault P T ξ k 1 t u ha ht (by norm_num)) (c+P.D*t))
    intro X _
    simp only [F,rawLine,point,onSheet,geometry,BuriedWeak.fixed,lab,c,one_mul,add_sub_cancel]
  rw [←edge_left,←edge_right]
  simpa only [add_zero] using adjacent hl hr

theorem separated_ae :
    ∀ᵐ X ∂lineMeasure P T ξ t, Separated a (rawLine P T ξ t u X) := by
  let F := fun X => flag a (rawLine P T ξ t u X)
  have he : IntegralAt F (ξ+P.D*t) (finish T ξ+P.D*t) 0 := by
    simpa only [Finset.sum_const_zero] using
      concatenate ξ P.D t _ F (fun _ : Index T => 0) (fun k => no_fault_tile P T ξ k t u ha ht)
  have hz := he.result
  rw [intervalIntegral.integral_of_le (width_nonnegative P T ξ t)] at hz
  have hF : 0 ≤ F := by
    intro X
    simp only [Pi.zero_apply,F,flag]
    split <;> norm_num
  have hc := (integral_eq_zero_iff_of_nonneg hF he.finite.1).mp hz
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hc
  filter_upwards [hc] with X hx
  by_contra hn
  simp [F,flag,hn] at hx

end Kasumi.Interaction
#print axioms Kasumi.Interaction.no_fault
#print axioms Kasumi.Interaction.no_fault_tile
#print axioms Kasumi.Interaction.separated_ae
