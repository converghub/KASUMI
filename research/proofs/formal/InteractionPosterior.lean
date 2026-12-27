import InteractionClipping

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

/-! One observation lives in an L1 ball intersected with a known ordered
box. The same interval controls movement in either coordinate and their sum. -/
structure DataBall where
  low : Channels
  high : Channels
  center : Channels
  inside : center ∈ Icc low high
  remaining : ℝ

variable (C : DataBall)
def leftCost := min C.remaining (together C.center-together C.low)
def rightCost := min C.remaining (together C.high-together C.center)
def adjust := (rightCost C-leftCost C)/2
def halfWidth := (rightCost C+leftCost C)/2
def feasible (x : Channels) := x ∈ Icc C.low C.high ∧ gap₁ C.center x ≤ C.remaining

theorem left_nonneg (h : 0 ≤ C.remaining) : 0 ≤ leftCost C :=
  le_min h (sub_nonneg.mpr (together_le C.inside.1))
theorem right_nonneg (h : 0 ≤ C.remaining) : 0 ≤ rightCost C :=
  le_min h (sub_nonneg.mpr (together_le C.inside.2))

theorem adjust_bound (h : 0 ≤ C.remaining) : |adjust C| ≤ halfWidth C := by
  rw [abs_le,adjust,halfWidth]
  constructor <;> linarith only [left_nonneg C h,right_nonneg C h]

theorem spread_cap : halfWidth C ≤ min C.remaining ((together C.high-together C.low)/2) := by
  rw [halfWidth,leftCost,rightCost]
  apply le_min
  · linarith only [min_le_left C.remaining (together C.center-together C.low),
      min_le_left C.remaining (together C.high-together C.center)]
  linarith only [min_le_right C.remaining (together C.center-together C.low),
      min_le_right C.remaining (together C.high-together C.center)]

theorem interval_radius {d : ℝ} (hd : |d| ≤ C.remaining)
    (hl : together C.low-together C.center ≤ d)
    (hu : d ≤ together C.high-together C.center) : |d-adjust C| ≤ halfWidth C := by
  have h₁ : -d ≤ leftCost C := le_min (by linarith only [(abs_le.mp hd).1])
    (by linarith only [hl])
  have h₂ : d ≤ rightCost C := le_min (abs_le.mp hd).2 hu
  rw [abs_le,adjust,halfWidth]
  constructor <;> linarith only [h₁,h₂]

structure WithinBall (x : Channels) : Prop where
  first : |x.1-C.center.1-adjust C| ≤ halfWidth C
  second : |x.2-C.center.2-adjust C| ≤ halfWidth C
  sum : |together x-together C.center-adjust C| ≤ halfWidth C
  offset : |adjust C| ≤ halfWidth C

theorem in_interval {x : Channels} (hx : feasible C x) : WithinBall C x := by
  have he := (gap_symm x C.center).trans_le hx.2
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hx.1
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩⟩ := C.inside
  refine ⟨interval_radius C ?_ ?_ ?_,interval_radius C ?_ ?_ ?_,
    interval_radius C ((together_gap _ _).trans he) ?_ ?_,adjust_bound C
      ((gap_nonneg _ _).trans he)⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans he
  · unfold together;linarith only [h₁,a₂]
  · unfold together;linarith only [h₃,a₄]
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans he
  · unfold together;linarith only [h₂,a₁]
  · unfold together;linarith only [h₄,a₃]
  · exact sub_le_sub (together_le hx.1.1) le_rfl
  exact sub_le_sub (together_le hx.1.2) le_rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.left_nonneg
#print axioms Kasumi.Interaction.right_nonneg
#print axioms Kasumi.Interaction.adjust_bound
#print axioms Kasumi.Interaction.spread_cap
#print axioms Kasumi.Interaction.interval_radius
#print axioms Kasumi.Interaction.in_interval
