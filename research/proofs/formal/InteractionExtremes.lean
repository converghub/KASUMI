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

variable {S : Set Channels} {f : Channels → ℝ}

def minValue (S : Set Channels) (f : Channels → ℝ) := sInf (f '' S)
def maxValue (S : Set Channels) (f : Channels → ℝ) := sSup (f '' S)
def midValue (S : Set Channels) (f : Channels → ℝ) := (minValue S f + maxValue S f)/2
def rangeSize (S : Set Channels) (f : Channels → ℝ) := maxValue S f-minValue S f
def halfRange (S : Set Channels) := rangeSize S together / 2

structure Extremes (S : Set Channels) (f : Channels → ℝ) : Prop where
  low : ∃ x ∈ S, f x = minValue S f
  high : ∃ x ∈ S, f x = maxValue S f
  between : ∀ x ∈ S, f x ∈ Icc (minValue S f) (maxValue S f)

theorem extrema (hc : IsCompact S) (hs : S.Nonempty) (hf : Continuous f) : Extremes S f := by
  obtain ⟨x,hx,hl⟩ := hc.exists_isMinOn hs hf.continuousOn
  obtain ⟨y,hy,hu⟩ := hc.exists_isMaxOn hs hf.continuousOn
  have hm : IsLeast (f '' S) (f x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hl hz
  have hM : IsGreatest (f '' S) (f y) := by
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hu hz
  refine ⟨⟨x,hx,hm.csInf_eq.symm⟩,⟨y,hy,hM.csSup_eq.symm⟩,?_⟩
  intro z hz
  rw [minValue,maxValue,hm.csInf_eq,hM.csSup_eq]
  exact ⟨hl hz,hu hz⟩

theorem maximum_change (hf : Extremes S f) {v w : Channels} (hv : v ∈ S) (hw : w ∈ S) :
    f w-f v ≤ rangeSize S f :=
  sub_le_sub (hf.between w hw).2 (hf.between v hv).1

theorem mid_change (hf : Extremes S f) {v : Channels} (hv : v ∈ S) :
    |f v - midValue S f| ≤ rangeSize S f / 2 := by
  obtain ⟨hl,hu⟩ := hf.between v hv
  rw [abs_le,midValue,rangeSize]
  constructor <;> linarith only [hl,hu]

theorem total_continuous : Continuous together := continuous_fst.add continuous_snd

end Kasumi.Interaction
#print axioms Kasumi.Interaction.extrema
#print axioms Kasumi.Interaction.maximum_change
#print axioms Kasumi.Interaction.mid_change
#print axioms Kasumi.Interaction.total_continuous
