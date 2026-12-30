import ImpactBlockingSlices

/-! A floor-induced failure needs at most three readings. If each floor alone
is consistent, at most two readings suffice for the joint contradiction. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {I : Finset ι} {B : Finset Bool} {d p' q' : ℝ}

theorem needs_site (h : ¬ Meets t τ σ p q d A I B) : I.Nonempty := by
  by_contra h0
  apply h
  refine ⟨(0,(p+1,q+1)),fun i hi => (h0 ⟨i,hi⟩).elim,fun b _ => axis_iff.mpr ?_ b⟩
  exact ⟨by simp,by simp⟩

theorem needs_floor [Finite ι] [Nonempty ι] (h : ¬ Meets t τ σ p q d A I B)
    (h0 : Strict (width t τ σ p' q' A) d) : B.Nonempty := by
  obtain ⟨x,hx⟩ := lifted.mpr h0
  by_contra he
  exact h ⟨x,fun i _ => hx (.inl i),fun b hb => (he ⟨b,hb⟩).elim⟩

theorem needs_both [Finite ι] [Nonempty ι] (h : ¬ Meets t τ σ p q d A I B)
    (hp : Strict (width t τ σ p q' A) d) (hq : Strict (width t τ σ p' q A) d) :
    2 ≤ B.card := by
  obtain ⟨x,hx⟩ := lifted.mpr hp
  obtain ⟨y,hy⟩ := lifted.mpr hq
  have h1 : false ∈ B := by
    by_contra he
    refine h ⟨y,fun i _ => hy (.inl i),?_⟩
    rintro (_|_) hb
    · exact (he hb).elim
    exact hy (.inr true)
  have h2 : true ∈ B := by
    by_contra he
    refine h ⟨x,fun i _ => hx (.inl i),?_⟩
    rintro (_|_) hb
    · exact hx (.inr false)
    exact (he hb).elim
  have hs : ({true,false} : Finset Bool) ⊆ B := by
    intro b _
    cases b
    · exact h1
    exact h2
  exact (show 2 = ({true,false} : Finset Bool).card by decide).trans_le
    (Finset.card_le_card hs)

variable [Finite ι] [Nonempty ι]

theorem helly (ht : 0 ≤ t) (h : ¬ Strict (width t τ σ p q A) d) :
    ∃ (I : Finset ι) (B : Finset Bool), I.Nonempty ∧ I.card+B.card ≤ 4 ∧ ¬ Meets t τ σ p q d A I B := by
  letI := Fintype.ofFinite ι
  let F := slice t τ σ p q d A
  by_contra! hf
  apply h
  apply lifted.mp
  obtain ⟨x,hx⟩ := Convex.helly_theorem' (s := Finset.univ) (F := F)
    (fun i _ => convex_slice ht τ σ p q d A i) (fun s _ hs => by
      rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self] at hs
      have hc : s.toLeft.card+s.toRight.card ≤ 4 := Finset.card_toLeft_add_card_toRight.trans_le hs
      have hm : Meets t τ σ p q d A s.toLeft s.toRight := by
        by_contra hn
        exact hn (hf _ _ (needs_site hn) hc)
      obtain ⟨z,hz,he⟩ := hm
      refine ⟨z,mem_iInter₂.mpr ?_⟩
      rintro (i|b) hm
      · exact hz i (Finset.mem_toLeft.mpr hm)
      exact he b (Finset.mem_toRight.mpr hm))
  exact ⟨x,fun i => mem_iInter₂.mp hx i (Finset.mem_univ i)⟩

theorem floor_core (ht : 0 ≤ t) (h : ¬ Strict (width t τ σ p q A) d)
    (h0 : Strict (width t τ σ p' q' A) d) :
    ∃ (I : Finset ι) (B : Finset Bool), I.Nonempty ∧ I.card ≤ 3 ∧ ¬ Meets t τ σ p q d A I B := by
  obtain ⟨I,B,he,hc,hn⟩ := helly ht h
  have hb := Finset.card_pos.mpr (needs_floor hn h0)
  exact ⟨I,B,he,by omega,hn⟩

theorem joint_core (ht : 0 ≤ t) (h : ¬ Strict (width t τ σ p q A) d)
    (hp : Strict (width t τ σ p q' A) d) (hq : Strict (width t τ σ p' q A) d) :
    ∃ (I : Finset ι) (B : Finset Bool), I.Nonempty ∧ I.card ≤ 2 ∧ ¬ Meets t τ σ p q d A I B := by
  obtain ⟨I,B,he,hc,hn⟩ := helly ht h
  have hb := needs_both hn hp hq
  exact ⟨I,B,he,by omega,hn⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.needs_site
#print axioms Kasumi.Impact.Envelope.Blocking.needs_floor
#print axioms Kasumi.Impact.Envelope.Blocking.needs_both
#print axioms Kasumi.Impact.Envelope.Blocking.helly
#print axioms Kasumi.Impact.Envelope.Blocking.floor_core
#print axioms Kasumi.Impact.Envelope.Blocking.joint_core
