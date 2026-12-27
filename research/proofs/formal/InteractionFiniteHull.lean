import InteractionBrackets
import InteractionHullDecision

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
variable {S T : Set Channels} {f : Channels → ℝ}

structure SameLimits (S T : Set Channels) (f : Channels → ℝ) : Prop where
  low : minValue S f = minValue T f
  high : maxValue S f = maxValue T f

theorem exact_extrema (ht : Extremes T f) (hs : S ⊆ T) (hb : ∀ v ∈ T, brackets S v f) :
    SameLimits S T f := by
  obtain ⟨x,hx,ex⟩ := ht.low
  obtain ⟨y,hy,ey⟩ := ht.high
  obtain ⟨u,hu,_,_,hl,_⟩ := hb x hx
  obtain ⟨_,_,w,hw,_,hh⟩ := hb y hy
  have h₁ : f u=minValue T f := le_antisymm (hl.trans_eq ex) (ht.between u (hs hu)).1
  have h₂ : f w=maxValue T f := le_antisymm (ht.between w (hs hw)).2 (ey.symm.trans_le hh)
  have hm : IsLeast (f '' S) (minValue T f) := by
    refine ⟨⟨u,hu,h₁⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (ht.between v (hs hv)).1
  have hM : IsGreatest (f '' S) (maxValue T f) := by
    refine ⟨⟨w,hw,h₂⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (ht.between v (hs hv)).2
  exact ⟨hm.csInf_eq,hM.csSup_eq⟩

theorem finite_extrema (hn : 0 < N) (h : (supported s N c e).Nonempty) :
    SameLimits (corners s N c e) (supported s N c e) Prod.fst ∧
    SameLimits (corners s N c e) (supported s N c e) Prod.snd ∧
    SameLimits (corners s N c e) (supported s N c e) together := by
  have hv := valid_corners s N c e
  have he := directional_widths s h
  exact ⟨exact_extrema he.first hv (fun _ hx => (bracketed s hn hx).1),
    exact_extrema he.second hv (fun _ hx => (bracketed s hn hx).2.1),
    exact_extrema he.sum hv (fun _ hx => (bracketed s hn hx).2.2)⟩

theorem finite_radius (hn : 0 < N) (h : (supported s N c e).Nonempty) :
    halfRange (corners s N c e) = halfRange (supported s N c e) := by
  have he := (finite_extrema s hn h).2.2
  rw [halfRange,halfRange,rangeSize,rangeSize,he.high,he.low]

theorem finite_report (hn : 0 < N) (h : (supported s N c e).Nonempty)
    (P : FlowData) (Φ : Advance) (H : List ℝ) :
    hullReport P Φ s H N (corners s N c e) = hullReport P Φ s H N (supported s N c e) := by
  obtain ⟨h₁,h₂,h₃⟩ := finite_extrema s hn h
  simp only [hullReport,misalignment,midChannels,midValue,h₁.low,h₁.high,h₂.low,h₂.high,
    h₃.low,h₃.high]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.exact_extrema
#print axioms Kasumi.Interaction.finite_extrema
#print axioms Kasumi.Interaction.finite_radius
#print axioms Kasumi.Interaction.finite_report
