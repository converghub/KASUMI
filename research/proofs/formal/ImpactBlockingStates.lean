import ImpactBlockingStrip

/-! The physical domain of strict jets is open and convex. A single measured
row bounds the energy, even if the two reported prices have unbounded noise. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}

def states (t τ σ p q : ℝ) (A : ι → Reading) : Set State :=
  {x | ∀ i, 0 < eval (sensor t τ σ p q A i) x.1 x.2}

def reportSet (U : Set State) (N : Set Quote) : Set State :=
  U + ((fun r => ((0,r) : State)) '' N)

theorem in_states : (u,r) ∈ states t τ σ p q A ↔ ∀ i, (u,r) ∈ slice t τ σ p q 0 A i := by
  constructor
  · intro h i
    rcases i with i|b
    · exact ⟨h (.inl (i,false)),h (.inl (i,true))⟩
    exact h (.inr b)
  rintro h (⟨i,_|_⟩|b)
  · exact (h (.inl i)).1
  · exact (h (.inl i)).2
  exact h (.inr b)

theorem states_open [Finite ι] : IsOpen (states t τ σ p q A) := by
  simp only [states,setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  simp only [eval,normSq]
  fun_prop

theorem states_convex (ht : 0 ≤ t) : Convex ℝ (states t τ σ p q A) := by
  have he : states t τ σ p q A = ⋂ i, slice t τ σ p q 0 A i := by
    ext ⟨x,s⟩
    rw [in_states,mem_iInter]
  rw [he]
  exact convex_iInter (convex_slice ht τ σ p q 0 A)

theorem states_nonempty (ht : 0 < t) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Possible t τ σ p q A) : (states t τ σ p q A).Nonempty := by
  obtain ⟨u,s,h⟩ := enters ht hn h
  exact ⟨(u,s),h⟩

theorem one_bound (ht : 0 < t) (i : ι) (h : (u,r) ∈ states t τ σ p q A) :
    -Quadratic.cost (Quadratic.lower t τ σ (A i)) 0 ≤ u ∧
    u ≤ Quadratic.cost (Quadratic.upper t τ σ (A i)) 0 := by
  have h1 := cost_bound (z := Quadratic.lower t τ σ (A i)) (v := 0) ht
    (show 0 ≤ eval _ u r from (h (.inl (i,false))).le)
  have h2 := cost_bound (z := Quadratic.upper t τ σ (A i)) (v := 0) ht
    (show 0 ≤ eval _ u r from (h (.inl (i,true))).le)
  have h3 := mul_nonneg (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 4)) (Quadratic.norm_nonneg r)
  change 1*(0-u)+t/4*normSq r ≤ _ at h1
  change -1*(0-u)+t/4*normSq r ≤ _ at h2
  constructor <;> linarith

variable {U : Set State}

theorem in_report : (u,r) ∈ reportSet U N ↔ ∃ s, (u,s) ∈ U ∧ ∃ z ∈ N, s+z = r := by
  constructor
  · rintro ⟨⟨v,s⟩,hv,_,⟨z,hz,rfl⟩,he⟩
    have h1 : v + 0 = u := congrArg Prod.fst he
    rw [add_zero] at h1
    exact ⟨s,h1 ▸ hv,z,hz,congrArg Prod.snd he⟩
  rintro ⟨s,hs,z,hz,rfl⟩
  exact Set.mem_add.mpr ⟨_,hs,_,mem_image_of_mem _ hz,by simp⟩

theorem report_nonempty (hu : U.Nonempty) (hn : N.Nonempty) : (reportSet U N).Nonempty :=
  hu.add (hn.image _)

theorem report_convex (hu : Convex ℝ U) (hn : Convex ℝ N) : Convex ℝ (reportSet U N) :=
  hu.add (hn.linear_image (LinearMap.inr ℝ ℝ Quote))

theorem report_open (hu : IsOpen U) : IsOpen (reportSet U N) := hu.add_right

theorem report_bounded [Nonempty ι] (ht : 0 < t) :
    BddAbove (chords (reportSet (states t τ σ p q A) N)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨Quadratic.cost (Quadratic.upper t τ σ (A i)) 0 + Quadratic.cost (Quadratic.lower t τ σ (A i)) 0,?_⟩
  intro d hd
  obtain ⟨u,r,hu,hv⟩ := chord_iff.mp hd
  obtain ⟨s,h1,_⟩ := in_report.mp hu
  obtain ⟨z,h2,_⟩ := in_report.mp hv
  linarith only [(one_bound ht i h1).1,(one_bound ht i h2).2]

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.in_states
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.states_open
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.states_convex
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.states_nonempty
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.one_bound
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.in_report
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.report_nonempty
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.report_convex
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.report_open
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.report_bounded
