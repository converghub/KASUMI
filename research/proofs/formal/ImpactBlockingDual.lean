import ImpactBlockingPeak

/-! Exact theorem of alternatives for strict comparisons. A certificate needs at most
three measured pairs or coordinate bounds and holds on the whole price plane. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {w : Weights (Cut ι)}

def sumAt (Z : Cut ι → Row) (w : Weights (Cut ι)) (s : Quote) :=
  w.a*eval (Z w.i) 0 s + w.b*eval (Z w.j) 0 s + w.c*eval (Z w.k) 0 s

structure Refutes (Z : Cut ι → Row) (w : Weights (Cut ι)) : Prop where
  ha : 0 < w.a
  hb : 0 < w.b
  hc : 0 < w.c
  negative : ∀ s, sumAt Z w s ≤ 0

theorem contradicts {Z : Cut ι → Row} (h : Refutes Z w) : ¬ Strict Z 0 := by
  rintro ⟨s,hs⟩
  exact (not_lt.mpr (h.negative s)) (add_pos
    (add_pos (mul_pos h.ha (hs w.i)) (mul_pos h.hb (hs w.j))) (mul_pos h.hc (hs w.k)))

theorem total_eq :
    total (width t τ σ p q A) w = -(2*t)*mass (width t τ σ p q A) w := by
  have h (i : Cut ι) : (width t τ σ p q A i).k = -(2*t)*(width t τ σ p q A i).d := by
    rw [← curvature_eq,abs_of_nonpos (not_lt.mp (upper_only i))]
    ring
  rw [total,h,h,h,mass]
  ring

theorem sum_identity (h : Stationary (width t τ σ p q A) u r w) (s : Quote) :
    sumAt (width t τ σ p q A) w s =
      -mass (width t τ σ p q A) w * (u - t*normSq (s-r)) := by
  rw [sumAt,aggregate h,total_eq]
  ring

variable [Finite ι] [Nonempty ι]

theorem negative_peak (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hu : u ≤ 0) : Refutes (width t τ σ p q A) w := by
  obtain ⟨_,_,hs⟩ := baseline t τ σ p q A
  refine ⟨h.ha,h.hb,h.hc,fun s => ?_⟩
  rw [sum_identity h]
  exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (mass_neg h ht hs).le)
    (sub_nonpos.mpr (hu.trans (mul_nonneg ht.le (Quadratic.norm_nonneg _))))

theorem alternative (ht : 0 < t) :
    (¬ ∃ v, Strict (sensor t τ σ p q A) v) ↔ ∃ w, Refutes (width t τ σ p q A) w := by
  constructor
  · intro hn
    obtain ⟨u,r,w,h⟩ := peak ht τ σ p q A
    exact ⟨w,negative_peak ht h (not_lt.mp (mt (decision ht h).mpr hn))⟩
  rintro ⟨w,hw⟩ he
  exact contradicts hw (reduce.mp he)

theorem realization (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    (∃ F, screened t (pair τ σ) p q F ∧ Reads A F) ↔
    ∃ v, Strict (sensor t τ σ p q A) v := by
  constructor
  · rintro ⟨F,hF,hr⟩
    exact ⟨_,sensor_enter ht hn hF hr⟩
  rintro ⟨v,hv⟩
  obtain ⟨F,hF,hr,_⟩ := (sensor_iff ht hp hq ha hn).mpr hv
  exact ⟨F,hF,hr⟩

theorem impossible (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    (¬ ∃ F, screened t (pair τ σ) p q F ∧ Reads A F) ↔
    ∃ w, Refutes (width t τ σ p q A) w := by
  rw [realization ht hp hq ha hn,alternative ht]

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.contradicts
#print axioms Kasumi.Impact.Envelope.Blocking.total_eq
#print axioms Kasumi.Impact.Envelope.Blocking.sum_identity
#print axioms Kasumi.Impact.Envelope.Blocking.negative_peak
#print axioms Kasumi.Impact.Envelope.Blocking.alternative
#print axioms Kasumi.Impact.Envelope.Blocking.realization
#print axioms Kasumi.Impact.Envelope.Blocking.impossible
