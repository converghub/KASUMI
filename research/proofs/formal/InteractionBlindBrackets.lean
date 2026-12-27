import InteractionBlindCorners
import InteractionBlindWidths
import InteractionFiniteHull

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

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}
variable (hc : 0 < G.c.2+G.e)
include hc
theorem blind_window (hn : 0 < N) (hv : v ∈ blindSet G s N) :
    ∃ k m : ℕ, ∃ j : Fin 3, ∃ d z : ℝ,
      activeBlind G s N k m j ∧ blindBranch G s N k m d ∧
      d ∈ Icc (blindEnd G s N k m j false) (blindEnd G s N k m j true) ∧
      z ∈ Icc (measuredLow G s N d) (measuredHigh G s k m d) ∧ rowPair s d z = v := by
  have hh := row_inverse s v
  have hr := (blind_row G s (d:=excessOf s v) (z:=v.1) hn).mp (hh.symm ▸ hv)
  obtain ⟨k,m,h,hz⟩ := hr
  obtain ⟨h₁,h₂,j,hd⟩ := (blind_windows_iff G s hc).mp h
  exact ⟨k,m,j,_,_,⟨h₁,h₂,hd.1.trans hd.2⟩,h,hd,hz,hh⟩

theorem blind_brackets (hn : 0 < N) (hv : v ∈ blindSet G s N) :
    brackets (blindCorners G s N) v Prod.fst ∧ brackets (blindCorners G s N) v Prod.snd ∧
      brackets (blindCorners G s N) v together := by
  obtain ⟨k,m,j,d,z,hb,hr,⟨hl,hu⟩,⟨hz,hw⟩,rfl⟩ := blind_window G s hc hn hv
  obtain ⟨l₁,l₂⟩ := measured_increasing G s (blind_end G s hc hb false).1 hr.1 hl
  obtain ⟨u₁,u₂⟩ := measured_increasing G s hr.1 (blind_end G s hc hb true).1 hu
  have h₁ := blind_point G s hb false false
  have h₂ := blind_point G s hb true true
  refine ⟨⟨_,h₁,_,h₂,l₁.1.trans hz,hw.trans u₂.1⟩,
    ⟨_,blind_point G s hb false true,_,blind_point G s hb true false,?_,?_⟩,
    ⟨_,h₁,_,h₂,?_,?_⟩⟩
  · exact l₂.2.trans (sub_le_sub le_rfl hw)
  · exact (sub_le_sub le_rfl hz).trans u₁.2
  · simp only [blindPoint,row_total]
    exact mul_le_mul_of_nonneg_left hl (scale_positive s).le
  simp only [blindPoint,row_total]
  exact mul_le_mul_of_nonneg_left hu (scale_positive s).le

theorem blindCorners_decide (hn : 0 < N) :
    (blindSet G s N).Nonempty ↔ (blindCorners G s N).Nonempty := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,hw,_⟩ := (blind_brackets G s hc hn hv).1
    exact ⟨w,hw⟩
  exact fun h => h.mono (valid_blindCorners G s hc N)


theorem blind_extrema (hn : 0 < N) (h : (blindSet G s N).Nonempty) :
    SameLimits (blindCorners G s N) (blindSet G s N) Prod.fst ∧
    SameLimits (blindCorners G s N) (blindSet G s N) Prod.snd ∧
    SameLimits (blindCorners G s N) (blindSet G s N) together := by
  have hv := valid_blindCorners G s hc N
  have he := blind_widths G s h
  exact ⟨exact_extrema he.first hv (fun _ hx => (blind_brackets G s hc hn hx).1),
    exact_extrema he.second hv (fun _ hx => (blind_brackets G s hc hn hx).2.1),
    exact_extrema he.sum hv (fun _ hx => (blind_brackets G s hc hn hx).2.2)⟩

theorem blind_radius (hn : 0 < N) (h : (blindSet G s N).Nonempty) :
    halfRange (blindCorners G s N) = halfRange (blindSet G s N) := by
  have he := (blind_extrema G s hc hn h).2.2
  rw [halfRange,halfRange,rangeSize,rangeSize,he.high,he.low]

theorem blind_report (hn : 0 < N) (h : (blindSet G s N).Nonempty)
    (P : FlowData) (Φ : Advance) (H : List ℝ) :
    hullReport P Φ s H N (blindCorners G s N) = hullReport P Φ s H N (blindSet G s N) := by
  obtain ⟨h₁,h₂,h₃⟩ := blind_extrema G s hc hn h
  simp only [hullReport,misalignment,midChannels,midValue,h₁.low,h₁.high,h₂.low,h₂.high,
    h₃.low,h₃.high]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.blind_window
#print axioms Kasumi.Interaction.blind_brackets
#print axioms Kasumi.Interaction.blindCorners_decide
#print axioms Kasumi.Interaction.blind_extrema
#print axioms Kasumi.Interaction.blind_radius
#print axioms Kasumi.Interaction.blind_report
