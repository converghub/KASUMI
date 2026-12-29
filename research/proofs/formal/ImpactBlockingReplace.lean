import ImpactBlockingPacket

/-! An exchange inserts any violating site and discards one of the old four.
Helly's theorem ensures that a deletion preserving the new optimum exists.
The new site necessarily remains and the signed width decreases strictly. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.FourSite
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {b c : Packet ι} {i : ι}

def Replace (t τ σ p q : ℝ) (A : ι → Reading) (b : Packet ι) (i : ι) (c : Packet ι) :=
  Breaks t τ σ p q A b i ∧ Certified t τ σ p q A c ∧
  Feasible (width t τ σ p q (A ∘ join b i)) c.u c.r ∧
  ∃ j : Fin 5, c.f = join b i ∘ j.succAbove

theorem fresh (ht : 0 < t) (h : Certified t τ σ p q A b)
    (hi : Breaks t τ σ p q A b i) : i ∉ range b.f := by
  obtain ⟨a,c,hm⟩ := minima t τ σ (A ∘ b.f) b.r
  rintro ⟨k,rfl⟩
  rcases (breaks_iff ht h hm).mp hi with hl|hh
  · exact not_lt.mpr (hm.left k) hl
  exact not_lt.mpr (hm.right k) hh

theorem scan (ht : 0 < t) (h : Certified t τ σ p q A b) :
    Solved t τ σ p q A b ↔ ∀ i, ¬ Breaks t τ σ p q A b i := by
  refine ⟨fun hf i hi => hi (subfeasible (join b i) hf),?_⟩
  intro he
  obtain ⟨a,c,hm⟩ := minima t τ σ (A ∘ b.f) b.r
  have hf (i : ι) := not_or.mp (mt (breaks_iff ht h hm).mpr (he i))
  have hm' : Minima t τ σ A b.r (b.f a) (b.f c) :=
    ⟨fun i => not_lt.mp (hf i).1,fun i => not_lt.mp (hf i).2⟩
  exact (closed_width hm').mpr ((closed_width hm).mp (Stationary.feasible h))

theorem replace_in (hk : Input K t τ σ p q A) (ht : 0 < t) (hi : Breaks t τ σ p q A b i) :
    ∃ c, Replace t τ σ p q A b i c ∧ InField K c := by
  let f := join b i
  have hk' := subinput f hk
  obtain ⟨u,r,w,h,hu,hr,_⟩ := peak_over hk' ht
  obtain ⟨I,B,_,hc,hb⟩ := helly ht.le (mt (spectrum ht h u).mp (lt_irrefl u))
  have hd : ∃ j : Fin 5, j ∉ I := by
    by_contra! hx
    have he := Finset.card_le_card (show Finset.univ ⊆ I from fun j _ => hx j)
    simp only [Finset.card_univ,Fintype.card_fin] at he
    omega
  obtain ⟨j,hj⟩ := hd
  have hf (k : Fin 5) (hk : k ∈ I) : ∃ l, j.succAbove l = k :=
    Fin.exists_succAbove_eq (show k ≠ j by rintro rfl; contradiction)
  obtain ⟨v,hs,hv⟩ := saved_over hk' hf hb h.feasible hr
  exact ⟨⟨f ∘ j.succAbove,u,r,v⟩,⟨hi,hs,h.feasible,j,rfl⟩,hu,hr,hv⟩

theorem retained (he : Replace t τ σ p q A b i c) :
    Feasible (width t τ σ p q (A ∘ b.f)) c.u c.r := by
  have hf := subfeasible Fin.succ he.2.2.1
  rwa [Function.comp_assoc,old] at hf

theorem progress (ht : 0 < t) (h : Certified t τ σ p q A b)
    (he : Replace t τ σ p q A b i c) : c.u < b.u := by
  have hf := retained he
  refine (dominates ht h hf).lt_of_ne ?_
  intro hu
  rw [hu] at hf
  obtain ⟨_,_,hs⟩ := baseline t τ σ p q (A ∘ b.f)
  have hr := same_quote (by positivity : 0 < 2*t) (curvature t τ σ p q _)
    h (mass_neg h ht hs).ne hf
  have hh := he.2.2.1
  rw [hu,hr] at hh
  exact he.1 hh

theorem distinct (ht : 0 < t) (h : Certified t τ σ p q A b)
    (he : Replace t τ σ p q A b i c) (hf : Function.Injective b.f) :
    Function.Injective c.f := by
  obtain ⟨j,hj⟩ := he.2.2.2
  rw [hj]
  have hg : Function.Injective (join b i) :=
    Fin.cons_injective_iff.mpr ⟨fresh ht h he.1,hf⟩
  exact hg.comp Fin.succAbove_right_injective

end Kasumi.Impact.Envelope.Blocking.FourSite
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.fresh
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.scan
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.replace_in
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.retained
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.progress
#print axioms Kasumi.Impact.Envelope.Blocking.FourSite.distinct
