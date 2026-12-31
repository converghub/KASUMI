import ImpactEnvelopeHeat
import ImpactEnvelopeReading

/-! Six compatible observations with a fixed shock and four additional probes.
Choose the law defining all six germs once, before any observations are removed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Four
open Filter Set
open scoped Topology

inductive Site where
  | L | R | A | B | C | D
  deriving Fintype, DecidableEq

open Site

def data : Site → Reading
  | L => ⟨5, 0, 7, 4, 2⟩
  | R => ⟨2, 3, 43, 20, 10⟩
  | A => ⟨1, -1, 38, 11, 1⟩
  | B => ⟨3, 0, 20, 9, 2⟩
  | C => ⟨2, 1, 32, 15, 5⟩
  | D => ⟨4, 2, 16, 93/10, 27/10⟩

def x (i : Site) := pair (data i).τ (data i).s
def g (i : Site) := slope (data i).P (data i).T
def p := pair 2 0
def probes : Set Site := {A, B, C, D}
def extra : Set Plane := x '' probes
def measured : Set Plane := range x
def anchored (S : Set Plane) : Set Plane := insert (x L) (insert (x R) S)

theorem site_positive (i : Site) : x i ∈ positive := by
  cases i <;> norm_num [positive, x, data, fst]

theorem p_positive : p ∈ positive := by norm_num [positive, p, fst]

theorem away (i : Site) : x i ≠ p := by
  intro he
  have h₀ := congrArg (fun y : Plane => y 0) he
  have h₁ := congrArg (fun y : Plane => y 1) he
  cases i <;> norm_num [x, data, p, fst, snd] at h₀ h₁

theorem p_unmeasured : p ∉ measured := fun ⟨i,hi⟩ => away i hi

theorem measured_finite : measured.Finite := finite_range x

theorem measured_compact : IsCompact measured := measured_finite.isCompact

theorem measured_positive : measured ⊆ positive := by
  rintro y ⟨i,rfl⟩
  exact site_positive i

theorem g_mem (i : Site) : g i ∈ cone := by
  rw [g, slope_mem]
  cases i <;> norm_num [data]

theorem gap (i j : Site) (h : i ≠ j) :
    (data i).U + g i (x j - x i) < (data j).U := by
  cases i <;> cases j <;> first
    | exact (h rfl).elim
    | norm_num [g, x, data, slope_apply, PiLp.sub_apply, fst, snd]

def Records (F : Plane → ℝ) :=
  ∀ i, F (x i) = (data i).U ∧ fderiv ℝ F (x i) = g i

theorem reference_exists : ∃ F, Good cone F ∧ Records F := by
  choose f hf hu hg using fun i => jet cone_open (x i) (data i).U (g_mem i)
  have hs : Separated x f := by
    intro i j hij
    rw [tangent, hu, hg, hu]
    exact gap i j hij
  letI : Nonempty Site := ⟨L⟩
  obtain ⟨F,hF,he⟩ := interpolate cone_open cone_convex
    (fun i => Eventually.of_forall (hf i)) hs
  exact ⟨F,hF,fun i => ⟨(he i).eq_of_nhds.trans (hu i),(he i).fderiv_eq.trans (hg i)⟩⟩

def F0 := reference_exists.choose

theorem reference_good : Good cone F0 := reference_exists.choose_spec.1

theorem reference_data : Records F0 := reference_exists.choose_spec.2

theorem separated : Separated x (fun _ => F0) := by
  intro i j hij
  change tangent F0 (x i) (x j) < F0 (x j)
  rw [tangent, (reference_data i).1, (reference_data i).2, (reference_data j).1]
  exact gap i j hij

theorem x_injective : Function.Injective x := distinct separated

theorem extra_card : extra.ncard = 4 := by
  rw [extra, ncard_image_of_injective _ x_injective]
  rw [probes, ncard_insert_of_not_mem (by simp), ncard_insert_of_not_mem (by simp),
    ncard_pair (by decide)]

theorem measured_card : measured.ncard = 6 := by
  rw [measured, ← image_univ, ncard_image_of_injective _ x_injective, ncard_univ,
    Nat.card_eq_fintype_card]
  decide

theorem anchored_subset {S : Set Plane} (h : S ⊆ measured) : anchored S ⊆ measured :=
  insert_subset ⟨L,rfl⟩ (insert_subset ⟨R,rfl⟩ h)

theorem anchored_extra : anchored extra = measured := by
  apply Subset.antisymm (anchored_subset (image_subset_range _ _))
  rintro y ⟨i,rfl⟩
  cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  all_goals exact Or.inr (Or.inr ⟨_,by simp [probes],rfl⟩)

def ends : Ends where
  L := x L
  R := x R
  up := F0
  down := F0
  density := site_positive R
  compression := by norm_num [x, data, fst]
  entropy := by norm_num [x, data, snd]
  left := Eventually.of_forall reference_good
  right := Eventually.of_forall reference_good
  forward := separated L R (by decide)
  backward := separated R L (by decide)

theorem corner_eq : corner ends = p := rfl

def Fits (S : Set Plane) (F : Plane → ℝ) := ∀ y ∈ S, F =ᶠ[𝓝 y] F0

theorem fits_anchored (S : Set Plane) (F : Plane → ℝ) :
    Fits (anchored S) F ↔ Matches ends F ∧ Fits S F := by
  constructor
  · intro h
    exact ⟨⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl))⟩,
      fun y hy => h y (Or.inr (Or.inr hy))⟩
  · rintro ⟨⟨hl,hr⟩,hs⟩ y (rfl|rfl|hy)
    · exact hl
    · exact hr
    · exact hs y hy

end Kasumi.Impact.Envelope.Four
#print axioms Kasumi.Impact.Envelope.Four.site_positive
#print axioms Kasumi.Impact.Envelope.Four.p_positive
#print axioms Kasumi.Impact.Envelope.Four.away
#print axioms Kasumi.Impact.Envelope.Four.p_unmeasured
#print axioms Kasumi.Impact.Envelope.Four.measured_finite
#print axioms Kasumi.Impact.Envelope.Four.measured_compact
#print axioms Kasumi.Impact.Envelope.Four.measured_positive
#print axioms Kasumi.Impact.Envelope.Four.g_mem
#print axioms Kasumi.Impact.Envelope.Four.gap
#print axioms Kasumi.Impact.Envelope.Four.reference_exists
#print axioms Kasumi.Impact.Envelope.Four.reference_good
#print axioms Kasumi.Impact.Envelope.Four.reference_data
#print axioms Kasumi.Impact.Envelope.Four.separated
#print axioms Kasumi.Impact.Envelope.Four.x_injective
#print axioms Kasumi.Impact.Envelope.Four.extra_card
#print axioms Kasumi.Impact.Envelope.Four.measured_card
#print axioms Kasumi.Impact.Envelope.Four.anchored_subset
#print axioms Kasumi.Impact.Envelope.Four.anchored_extra
#print axioms Kasumi.Impact.Envelope.Four.corner_eq
#print axioms Kasumi.Impact.Envelope.Four.fits_anchored
