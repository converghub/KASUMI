import ImpactFourData

/-! D gives the lower supporting plane. The three displacements to A,B,C sum
to zero, giving a strict upper bound independent of the unknown slope. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Four
open Filter Set Site
open scoped Topology

def values (S : Set Plane) : Set ℝ :=
  {u | ∃ F, Good cone F ∧ Fits S F ∧ F p = u}

def localValues (S : Set Plane) : Set ℝ :=
  {u | ∃ F, Stable F ∧ Fits S F ∧ F p = u}

def Tests (i : Site) (u P T : ℝ) :=
  (data i).U + g i (p - x i) < u ∧ u + slope P T (x i - p) < (data i).U

variable {S W : Set Plane} {F : Plane → ℝ} {u P T : ℝ}

theorem fits_subset (hs : S ⊆ W) (hf : Fits W F) : Fits S F :=
  fun y hy => hf y (hs hy)

theorem values_subset (hs : S ⊆ W) : values W ⊆ values S := by
  rintro v ⟨f,hf,he,rfl⟩
  exact ⟨f,hf,fits_subset hs he,rfl⟩

theorem tests_iff (i : Site) :
    Tests i u P T ↔
    tangent F0 (x i) p < u ∧ u + slope P T (x i - p) < F0 (x i) := by
  rw [tangent, (reference_data i).1, (reference_data i).2, Tests]

theorem prescribe_on (hs : S ⊆ measured) (hg : slope P T ∈ cone)
    (ht : ∀ i, x i ∈ S → Tests i u P T) :
    ∃ F, Good cone F ∧ Fits S F ∧ F p = u ∧ fderiv ℝ F p = slope P T := by
  let I := {i : Site // x i ∈ S}
  let X : I → Plane := fun i => x i.val
  let f : I → Plane → ℝ := fun _ => F0
  have h₀ : ∀ i, Germ cone (f i) (X i) := fun _ => Eventually.of_forall reference_good
  have h₁ : Separated X f := fun i j hij =>
    separated i.val j.val (fun he => hij (Subtype.ext he))
  have h₂ : Slices X f p u (slope P T) := fun i => (tests_iff i.val).mp (ht _ i.property)
  obtain ⟨G,hG,he,hu,hg'⟩ := add_jet cone_open cone_convex h₀ h₁ hg h₂
  refine ⟨G,hG,?_,hu,hg'⟩
  intro y hy
  obtain ⟨i,rfl⟩ := hs hy
  exact he ⟨i,hy⟩

theorem observed_tests (hF : Stable F) (he : Fits S F) (i : Site) (hi : x i ∈ S) :
    Tests i (F p) (pval F p) (tval F p) := by
  have hg : fderiv ℝ F p = slope (pval F p) (tval F p) := slope_full _
  apply (tests_iff i).mpr
  rw [←hg, ←tangent_congr (he _ hi), ←(he _ hi).eq_of_nhds]
  exact ⟨strict_support positive_convex hF (site_positive i) p_positive (away i),
    strict_support positive_convex hF p_positive (site_positive i) (away i).symm⟩

theorem local_eq_global (hs : S ⊆ measured) : localValues S = values S := by
  ext v
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    have hg : fderiv ℝ F p = slope (pval F p) (tval F p) := slope_full _
    have hm := (hF _ p_positive).gradient
    rw [hg] at hm
    obtain ⟨G,hG,hg',hu,_⟩ := prescribe_on hs hm (observed_tests hF he)
    exact ⟨G,hG,hg',hu⟩
  · rintro ⟨F,hF,he,rfl⟩
    exact ⟨F,fun y _ => hF y,he,rfl⟩

theorem forced (ht : ∀ i ∈ probes, Tests i u P T) : u ∈ Ioo (30 - 4/5) 30 := by
  have hD := (ht D (by simp [probes])).1
  have hA := (ht A (by simp [probes])).2
  have hB := (ht B (by simp [probes])).2
  have hC := (ht C (by simp [probes])).2
  norm_num [g, x, data, p, slope_apply, PiLp.sub_apply, fst, snd] at hD hA hB hC
  exact ⟨by linarith only [hD], by linarith only [hA,hB,hC]⟩

theorem extra_subset : extra ⊆ measured := image_subset_range _ _

theorem probe_bound (hF : Stable F) (he : Fits extra F) :
    F p ∈ Ioo (30 - 4/5) 30 :=
  forced (fun i hi => observed_tests hF he i ⟨i,hi,rfl⟩)

theorem value_bound (hF : Stable F) (he : Fits measured F) :
    F p ∈ Ioo (30 - 4/5) 30 :=
  probe_bound hF (fits_subset extra_subset he)

theorem interior_tests (hu : u ∈ Ioo (30 - 4/5) 30) (i : Site) : Tests i u 10 2 := by
  obtain ⟨hl,hr⟩ := hu
  cases i <;> norm_num [Tests, g, x, data, p, slope_apply, PiLp.sub_apply, fst, snd] <;>
    constructor <;> linarith

theorem interior_jet (hu : u ∈ Ioo (30 - 4/5) 30) :
    ∃ F, Good cone F ∧ Fits measured F ∧ F p = u ∧ fderiv ℝ F p = slope 10 2 :=
  prescribe_on Subset.rfl (by rw [slope_mem]; norm_num) (fun i _ => interior_tests hu i)

theorem exact_values : values measured = Ioo (30 - 4/5) 30 := by
  ext u
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    exact value_bound (fun y _ => hF y) he
  · intro hu
    obtain ⟨F,hF,he,hu',_⟩ := interior_jet hu
    exact ⟨F,hF,he,hu'⟩

theorem stable_values : localValues measured = Ioo (30 - 4/5) 30 :=
  (local_eq_global Subset.rfl).trans exact_values

theorem sufficient : values extra = values measured := by
  apply Subset.antisymm _ (values_subset extra_subset)
  rw [exact_values]
  rintro v ⟨F,hF,he,rfl⟩
  exact probe_bound (fun y _ => hF y) he

end Kasumi.Impact.Envelope.Four
#print axioms Kasumi.Impact.Envelope.Four.fits_subset
#print axioms Kasumi.Impact.Envelope.Four.values_subset
#print axioms Kasumi.Impact.Envelope.Four.tests_iff
#print axioms Kasumi.Impact.Envelope.Four.prescribe_on
#print axioms Kasumi.Impact.Envelope.Four.observed_tests
#print axioms Kasumi.Impact.Envelope.Four.local_eq_global
#print axioms Kasumi.Impact.Envelope.Four.forced
#print axioms Kasumi.Impact.Envelope.Four.extra_subset
#print axioms Kasumi.Impact.Envelope.Four.probe_bound
#print axioms Kasumi.Impact.Envelope.Four.value_bound
#print axioms Kasumi.Impact.Envelope.Four.interior_tests
#print axioms Kasumi.Impact.Envelope.Four.interior_jet
#print axioms Kasumi.Impact.Envelope.Four.exact_values
#print axioms Kasumi.Impact.Envelope.Four.stable_values
#print axioms Kasumi.Impact.Envelope.Four.sufficient
