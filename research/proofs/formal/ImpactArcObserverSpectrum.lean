import ImpactArcObserverAttain

/-! Every proper omission opens the interval. This remains true with all original germs retained, while the four settings alone preserve the exact interval. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {p : Plane} {F G : Plane → ℝ} {A V : Set Plane} {a u P T : ℝ}

variable (H : Ready F p A V a)

def radius (a : ℝ) := (2/5) * a^2

theorem range_value (b : Sample) (ha : 0 < a) :
    value b a '' Ioo (30 - 4/5) 30 = Ioo (b.u - radius a) (b.u + radius a) := by
  have hs : StrictMono (value b a) := increasing_value b ha
  have hl : value b a (30 - 4/5) = b.u - radius a := by unfold value mid radius; ring
  have hr : value b a 30 = b.u + radius a := by unfold value mid radius; ring
  rw [←hl,←hr]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hs hx.1,hs hx.2⟩
  intro hz
  let x := mid + (z - b.u) / a^2
  have he : value b a x = z := by
    rw [value,show x = _ from rfl,add_sub_cancel_left,
      mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'),add_sub_cancel]
  rw [←he] at hz
  exact ⟨x,⟨hs.lt_iff_lt.mp hz.1,hs.lt_iff_lt.mp hz.2⟩,he⟩

variable (I : Installed F p A a G) {B : Set Plane}
include H I

theorem full_interval (hb : B ⊆ A ∪ targets p a) (ht : targets p a ⊆ B) :
    Spectrum p G B = Ioo (F p - radius a) (F p + radius a) := by
  have hr := range_value (germAt F p) H.scale
  change _ = Ioo (F p - radius a) (F p + radius a) at hr
  rw [←hr]
  refine Set.Subset.antisymm (fun _ hu => force H I (shrink_spectrum ht hu)) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact shrink_spectrum hb (attain H I (Subset.rfl) (H.sweep u hu)
    fun i _ _ => Four.interior_tests hu i)

theorem omission (hb : B ⊆ A ∪ targets p a) {i : Four.Site}
    (hi : i ∈ Four.probes) (hm : probeAt p a i ∉ B) :
    value (germAt F p) a (Four.trial i).U ∈
      Spectrum p G B \ Spectrum p G (targets p a) := by
  constructor
  · have hsub : B ⊆ A ∪ (B ∩ targets p a) := by
      intro y hy
      exact (hb hy).imp_right fun h => ⟨hy,h⟩
    refine shrink_spectrum hsub (attain H I inter_subset_right (H.tests i) ?_)
    intro j _ hj
    exact Four.trial_tests hi j (by rintro rfl; exact hm hj.1)
  intro h
  obtain ⟨x,hx,he⟩ := force H I h
  have heq := (increasing_value _ H.scale).injective he
  rw [heq] at hx
  exact (Four.trial_separates hi).2 (by rw [Four.exact_values]; exact hx)

theorem essential (hb : B ⊆ A ∪ targets p a) :
    Spectrum p G B = Spectrum p G (A ∪ targets p a) ↔ targets p a ⊆ B := by
  constructor
  · intro he
    rintro _ ⟨i,hi,rfl⟩
    by_contra hm
    obtain ⟨h₁,h₂⟩ := omission H I hb hi hm
    exact h₂ (shrink_spectrum subset_union_right (he ▸ h₁))
  intro ht
  exact (full_interval H I hb ht).trans
    (full_interval H I Subset.rfl subset_union_right).symm

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.range_value
#print axioms Kasumi.Impact.Atlas.ArcObserver.full_interval
#print axioms Kasumi.Impact.Atlas.ArcObserver.omission
#print axioms Kasumi.Impact.Atlas.ArcObserver.essential
