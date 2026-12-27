import InteractionCorners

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

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}
variable {c : Channels} {e z : ℝ}

def brackets (S : Set Channels) (v : Channels) (f : Channels → ℝ) :=
  ∃ x ∈ S, ∃ y ∈ S, f v ∈ Icc (f x) (f y)

theorem row_window (hn : 0 < N) (hv : v ∈ supported s N c e) :
    ∃ k m : ℕ, ∃ j : Bool, ∃ d z : ℝ,
      activeWindow s N k m c e j ∧ branchOK s N k m c e d ∧
      d ∈ Icc (endChoice s N k m c e j false) (endChoice s N k m c e j true) ∧
      z ∈ Icc (axisLow s N c e d) (axisHigh s k m c e d) ∧ rowPair s d z = v := by
  have hh := row_inverse s v
  have hr := (row_supported s (c:=c) (e:=e) (d:=excessOf s v) (z:=v.1) hn).mp (hh.symm ▸ hv)
  obtain ⟨k,m,h,hz⟩ := hr
  obtain ⟨h₁,h₂,j,hd⟩ := (branch_windows s).mp h
  exact ⟨k,m,j,_,_,⟨h₁,h₂,hd.1.trans hd.2⟩,h,hd,hz,hh⟩

theorem bracketed (hn : 0 < N) (hv : v ∈ supported s N c e) :
    brackets (corners s N c e) v Prod.fst ∧ brackets (corners s N c e) v Prod.snd ∧
      brackets (corners s N c e) v together := by
  obtain ⟨k,m,j,d,z,hb,hr,⟨hl,hu⟩,⟨hz,hw⟩,rfl⟩ := row_window s hn hv
  obtain ⟨l₁,l₂⟩ := axis_increasing s (end_branch s hb false).1 hr.1 hl c e
  obtain ⟨u₁,u₂⟩ := axis_increasing s hr.1 (end_branch s hb true).1 hu c e
  have h₁ := window_point s hb false false
  have h₂ := window_point s hb true true
  refine ⟨⟨_,h₁,_,h₂,l₁.1.trans hz,hw.trans u₂.1⟩,
    ⟨_,window_point s hb false true,_,window_point s hb true false,?_,?_⟩,
    ⟨_,h₁,_,h₂,?_,?_⟩⟩
  · exact l₂.2.trans (sub_le_sub le_rfl hw)
  · exact (sub_le_sub le_rfl hz).trans u₁.2
  · simp only [pointChoice,row_total]
    exact mul_le_mul_of_nonneg_left hl (scale_positive s).le
  simp only [pointChoice,row_total]
  exact mul_le_mul_of_nonneg_left hu (scale_positive s).le

theorem corners_decide (hn : 0 < N) :
    (supported s N c e).Nonempty ↔ (corners s N c e).Nonempty := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,hw,_⟩ := (bracketed s hn hv).1
    exact ⟨w,hw⟩
  exact fun h => h.mono (valid_corners s N c e)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.row_window
#print axioms Kasumi.Interaction.bracketed
#print axioms Kasumi.Interaction.corners_decide
