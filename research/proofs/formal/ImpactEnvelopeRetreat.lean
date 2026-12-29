import ImpactEnvelopeUnion
import ImpactHessianGap

/-! Subtracting a prescribed curvature in dual coordinates. A strict gap separates the shifted sites. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set (Dual E)} {f g : E → ℝ} {p q : E} {S : Set E} {t : ℝ}


def Gap (t : ℝ) (f : E → ℝ) (p q : E) :=
  tangent f p q + t/2 * ‖fderiv ℝ f q - fderiv ℝ f p‖^2 < f q

def TightData (t : ℝ) (K : Set (Dual E)) (f : E → ℝ) (S : Set E) :=
  (∀ p ∈ S, ∀ᶠ y in 𝓝 p, TightAt t K f y) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Gap t f p q

theorem shifted_gap (h : Gap t f p q) :
    proxLift (-t) f p + fderiv ℝ f p (proxShift (-t) f q - proxShift (-t) f p) <
      proxLift (-t) f q := by
  have e : proxShift (-t) f q - proxShift (-t) f p =
      q - p - t • vector (fderiv ℝ f q - fderiv ℝ f p) := by
    simp only [proxShift,proxGrad,vector_sub,neg_smul,smul_sub]
    abel
  rw [e,proxLift,proxLift,map_sub,map_smul,smul_eq_mul,proxGrad,proxGrad]
  rw [Gap,tangent,←norm_vector] at h
  rw [vector_sub,norm_sub_sq_real,inner_vector] at h
  rw [vector_sub,map_sub,map_sub,vector_self,norm_vector,norm_vector]
  rw [norm_vector,norm_vector,map_sub] at h
  linarith

theorem shifted_injective (h : TightData t K f S) :
    Set.InjOn (proxShift (-t) f) S := by
  intro x hx y hy he
  by_contra hn
  have a := shifted_gap (h.2 _ hx _ hy hn)
  have b := shifted_gap (h.2 _ hy _ hx (Ne.symm hn))
  rw [he,sub_self,map_zero,add_zero] at a b
  exact (not_lt.mpr a.le) b

theorem injective_near_compact {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {s : Set A} {m : A → B} (hs : IsCompact s)
    (hc : ∀ p ∈ s, ContinuousAt m p) (hi : Set.InjOn m s)
    (hl : ∀ p ∈ s, ∃ r : B → A, ∀ᶠ x in 𝓝 p, r (m x) = x) :
    ∃ V : Set A, IsOpen V ∧ s ⊆ V ∧ Set.InjOn m V := by
  let W := {z : A × A | m z.1 = m z.2 → z.1 = z.2}
  have ht : s ×ˢ s ⊆ interior W := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a ∈ s at ha
    change b ∈ s at hb
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ z in 𝓝 (a,b), z ∈ W
    by_cases he : a = b
    · subst b
      obtain ⟨r,hr⟩ := hl a ha
      filter_upwards [hr.prod_nhds hr] with z hz e
      exact hz.1.symm.trans ((congrArg r e).trans hz.2)
    have h : m a ≠ m b := fun e => he (hi ha hb e)
    have h₁ : ContinuousAt (fun z : A × A => m z.1) (a,b) :=
      (hc a ha).comp continuousAt_fst
    have h₂ : ContinuousAt (fun z : A × A => m z.2) (a,b) :=
      (hc b hb).comp continuousAt_snd
    have hcl : IsClosed {z : B × B | z.1 = z.2} :=
      isClosed_eq continuous_fst continuous_snd
    have ev : ∀ᶠ z in 𝓝 (a,b), m z.1 ≠ m z.2 :=
      (h₁.prodMk_nhds h₂).eventually (hcl.isOpen_compl.mem_nhds
        (show (m a,m b) ∈ {z : B × B | z.1 = z.2}ᶜ from h))
    exact ev.mono fun _ hn e => (hn e).elim
  obtain ⟨u,v,hu,hv,hU,hV,hW⟩ :=
    generalized_tube_lemma hs hs isOpen_interior ht
  refine ⟨u ∩ v,hu.inter hv,subset_inter hU hV,?_⟩
  intro x hx y hy
  exact (show (x,y) ∈ W from interior_subset (hW ⟨hx.1,hy.2⟩))

theorem retreat_neighborhood (hc : IsCompact S) (h : TightData t K f S) :
    ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧ Set.InjOn (proxShift (-t) f) V := by
  refine injective_near_compact hc
    (fun p hp => (prox_smooth_shift (h.1 p hp).self_of_nhds.1.smooth _).continuousAt)
    (shifted_injective h) ?_
  intro p hp
  have H := (h.1 p hp).self_of_nhds
  obtain ⟨A,hA⟩ := prox_strict_equiv H.1.smooth (prox_backward_regular H)
  exact ⟨_,hA.eventually_left_inverse⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.shifted_gap
#print axioms Kasumi.Impact.Envelope.shifted_injective
#print axioms Kasumi.Impact.Envelope.injective_near_compact
#print axioms Kasumi.Impact.Envelope.retreat_neighborhood
