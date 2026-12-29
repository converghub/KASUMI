import ImpactEnvelopeWindow

/-! Eight compatible readings. The two triangles have opposite displacements
from the unobserved corner, with three active inequalities on each side. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Six
open Set

inductive Site where
  | L | R | A₁ | A₂ | A₃ | B₁ | B₂ | B₃
  deriving Fintype, DecidableEq

open Site

def probe (a b h : ℝ) : Reading :=
  ⟨4+2*a, 2*b, 500-40*a+4*b+(a^2+b^2)/2+h, 20-a, 2+b⟩

def lowerProbe (a b : ℝ) := probe a b (a^2+b^2)
def upperProbe (a b : ℝ) := probe (-a) (-b) 1

def data : Site → Reading
  | L => ⟨24,0,232,10,2⟩
  | R => ⟨4,8,532,20,6⟩
  | A₁ => lowerProbe (6/5) 0
  | A₂ => lowerProbe (-3/5) 1
  | A₃ => lowerProbe (-3/5) (-1)
  | B₁ => upperProbe (6/5) 0
  | B₂ => upperProbe (-3/5) 1
  | B₃ => upperProbe (-3/5) (-1)

def x (i : Site) := site (data i)
def p := pair 4 0
def probes : Set Site := {A₁,A₂,A₃,B₁,B₂,B₃}
def extra : Set Plane := x '' probes
def measured : Set Plane := range x
def anchored (S : Set Plane) : Set Plane := insert (x L) (insert (x R) S)
def without (i : Site) := measured \ {x i}

set_option maxHeartbeats 3000000 in
theorem compatible : FitsTable 1 data := by
  constructor
  · intro i
    cases i <;> norm_num [data,lowerProbe,upperProbe,probe]
  · intro i j hij
    cases i <;> cases j <;> first
      | exact (hij rfl).elim
      | norm_num [supportPlane,penalty,data,lowerProbe,upperProbe,probe]

theorem site_positive (i : Site) : x i ∈ positive := (compatible.1 i).1

theorem p_positive : p ∈ positive := by norm_num [positive,p,fst]

theorem p_unmeasured : p ∉ measured := by
  rintro ⟨i,he⟩
  have h₀ := congrArg (fun y : Plane => y 0) he
  have h₁ := congrArg (fun y : Plane => y 1) he
  cases i <;> norm_num [x,site,data,lowerProbe,upperProbe,probe,p,fst,snd] at h₀ h₁

theorem x_injective : Function.Injective x := by
  intro i j he
  by_contra hn
  have h₀ := congrArg (fun y : Plane => y 0) he
  have h₁ := congrArg (fun y : Plane => y 1) he
  simp only [x,site,fst,snd] at h₀ h₁
  have ha := compatible.2 i j hn
  have hb := compatible.2 j i (Ne.symm hn)
  simp only [supportPlane,h₀,h₁,sub_self,mul_zero,add_zero,sub_zero] at ha hb
  have hp (a b c d : ℝ) : 0 ≤ penalty 1 a b c d := by unfold penalty; positivity
  exact (lt_asymm (lt_of_le_of_lt (le_add_of_nonneg_right (hp _ _ _ _)) ha)
    (lt_of_le_of_lt (le_add_of_nonneg_right (hp _ _ _ _)) hb))

theorem measured_finite : measured.Finite := finite_range x

theorem measured_compact : IsCompact measured := measured_finite.isCompact

theorem measured_positive : measured ⊆ positive := by
  rintro y ⟨i,rfl⟩
  exact site_positive i

theorem extra_subset : extra ⊆ measured := image_subset_range _ _

theorem extra_card : extra.ncard = 6 := by
  rw [extra,ncard_image_of_injective _ x_injective,probes,
    ncard_insert_of_not_mem (by simp),ncard_insert_of_not_mem (by simp),
    ncard_insert_of_not_mem (by simp),ncard_insert_of_not_mem (by simp),
    ncard_pair (by decide)]

theorem measured_card : measured.ncard = 8 := by
  rw [measured,←image_univ,ncard_image_of_injective _ x_injective,ncard_univ,
    Nat.card_eq_fintype_card]
  decide

variable {i : Site} {S : Set Plane}

theorem anchored_subset (hs : S ⊆ measured) : anchored S ⊆ measured :=
  insert_subset ⟨L,rfl⟩ (insert_subset ⟨R,rfl⟩ hs)

theorem subset_anchored : S ⊆ anchored S := fun _ hy => Or.inr (Or.inr hy)

theorem anchored_extra : anchored extra = measured := by
  apply Subset.antisymm (anchored_subset extra_subset)
  rintro y ⟨i,rfl⟩
  cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  all_goals exact Or.inr (Or.inr ⟨_,by simp [probes],rfl⟩)

theorem endpoints_kept (hi : i ∈ probes) : x L ∈ without i ∧ x R ∈ without i := by
  have hl : L ≠ i := by rintro rfl; simp [probes] at hi
  have hr : R ≠ i := by rintro rfl; simp [probes] at hi
  exact ⟨⟨⟨L,rfl⟩,x_injective.ne hl⟩,⟨⟨R,rfl⟩,x_injective.ne hr⟩⟩

theorem missing (hs : S ⊆ measured) (hn : ¬ extra ⊆ S) :
    ∃ i ∈ probes, anchored S ⊆ without i := by
  obtain ⟨y,⟨i,hi,rfl⟩,hy⟩ := Set.not_subset.mp hn
  obtain ⟨hl,hr⟩ := endpoints_kept hi
  refine ⟨i,hi,insert_subset hl (insert_subset hr ?_)⟩
  intro z hz
  refine ⟨hs hz,?_⟩
  rintro (rfl : z = x i)
  exact hy hz

theorem complete_iff (hs : S ⊆ measured) :
    anchored S = measured ↔ extra ⊆ S := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,_,hsub⟩ := missing hs hn
    rw [h] at hsub
    exact (hsub (show x i ∈ measured from ⟨i,rfl⟩)).2 rfl
  · intro h
    apply Subset.antisymm (anchored_subset hs)
    rw [← anchored_extra]
    exact insert_subset_insert (insert_subset_insert h)

theorem too_few (hs : S ⊆ measured) (hk : S.ncard ≤ 5) : ¬ extra ⊆ S := by
  intro hx
  have h := (ncard_le_ncard hx (measured_finite.subset hs)).trans hk
  rw [extra_card] at h
  exact (by decide : ¬ (6 : ℕ) ≤ 5) h

end Kasumi.Impact.Envelope.Six
#print axioms Kasumi.Impact.Envelope.Six.compatible
#print axioms Kasumi.Impact.Envelope.Six.site_positive
#print axioms Kasumi.Impact.Envelope.Six.p_positive
#print axioms Kasumi.Impact.Envelope.Six.p_unmeasured
#print axioms Kasumi.Impact.Envelope.Six.x_injective
#print axioms Kasumi.Impact.Envelope.Six.measured_finite
#print axioms Kasumi.Impact.Envelope.Six.measured_compact
#print axioms Kasumi.Impact.Envelope.Six.measured_positive
#print axioms Kasumi.Impact.Envelope.Six.extra_subset
#print axioms Kasumi.Impact.Envelope.Six.extra_card
#print axioms Kasumi.Impact.Envelope.Six.measured_card
#print axioms Kasumi.Impact.Envelope.Six.anchored_subset
#print axioms Kasumi.Impact.Envelope.Six.subset_anchored
#print axioms Kasumi.Impact.Envelope.Six.anchored_extra
#print axioms Kasumi.Impact.Envelope.Six.endpoints_kept
#print axioms Kasumi.Impact.Envelope.Six.missing
#print axioms Kasumi.Impact.Envelope.Six.complete_iff
#print axioms Kasumi.Impact.Envelope.Six.too_few
